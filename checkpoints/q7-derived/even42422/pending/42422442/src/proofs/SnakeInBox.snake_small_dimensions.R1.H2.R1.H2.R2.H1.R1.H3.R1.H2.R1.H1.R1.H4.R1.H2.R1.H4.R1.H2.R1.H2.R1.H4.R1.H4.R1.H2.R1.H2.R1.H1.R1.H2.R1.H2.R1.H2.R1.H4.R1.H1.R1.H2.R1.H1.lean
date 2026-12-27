import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s43259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852597305) (lf 8781587024572645507120) (lf 57349)) (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 7896125292435443646508) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426780905495) (lf 882783596853706760) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9740205143287027277828) (lf 3244303) (lf 1153056757825585222) (lf 9740205143287027277828)) (node (lf 127555161342116) (lf 7379508356586416799760) (lf 127555161342116) (lf 127555161342116)) (node (lf 1153027620231151800) (lf 1135019264605536332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6375989279) (lf 1098987168514752520) (lf 6375989279) (lf 6375989279))) (node (node (lf 3288473615) (lf 3211591) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 864774696573861912) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047028745) (lf 738675560972320788) (lf 7047028745) (lf 7047028745)) (node (lf 7449927751) (lf 9076590795872761413646) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546408279848181766) (lf 918813493921341456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 138550679928886) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465358) (lf 936849887965347896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 8707655926492527198244) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1597575) (lf 141304224653533) (lf 7674737348549831868472) (lf 1597575)) (node (lf 319523) (lf 112163272900684) (lf 319523) (lf 319523)) (node (lf 1564827) (lf 7896071250339426730030) (lf 1564827) (lf 1564827)) (node (lf 5839167513) (lf 882787994900283400) (lf 5839167513) (lf 5839167513))) (node (node (lf 9887652990688889487364) (lf 3309861) (lf 9076897092324469669996) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 918813494055895056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 85222217662472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589668572) (lf 140753326931976) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 114910844559501) (lf 3178841) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719377) (lf 94568603549726) (lf 3288719377) (lf 3288719377)) (node (lf 1053954476615417994) (lf 828747553654112278) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 860263) (lf 1153051256509267982) (lf 860263) (lf 860263))) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508519) (lf 117661435084876) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 1044943975603830854) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 8707800041680603316260) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630814725) (lf 135255903944894) (lf 8707755023276515573828) (lf 4630814725)) (node (lf 99517413499013) (lf 7822104113566684741648) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 7822284277342989189172) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 936839987327189000) (lf 761931) (lf 761931))) (node (node (lf 1171471) (lf 3522863) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 117657945423896) (lf 97318390243469) (lf 97318390243469)) (node (lf 56630151028807) (lf 698140415009931276) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892547) (lf 7305703363693911605260) (lf 1892547) (lf 1892547))) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 1044925283906158628) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 9003074038853966594068) (lf 1941613) (lf 1941613))) (node (node (lf 1677893641) (lf 13691543628) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418983) (lf 6715398556030482104350) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 1099005862830047336) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 7674737338654227218470) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 9076861041537218084932) (lf 2617434119)) (node (lf 15503646887) (lf 6420178585559972954128) (lf 15503646887) (lf 15503646887)) (node (lf 1564855) (lf 9298167919530025418806) (lf 1564855) (lf 1564855)) (node (lf 6510321741) (lf 1044936275599491080) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938911371) (lf 3506491) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 7379481339386699038744) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 698139315632504846) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 9076734909961325903884) (lf 7852564517) (lf 7852564517))) (node (node (lf 810731505810817156) (lf 3375485) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 138550143057966) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707800064226900869260) (lf 140748629696550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 8707908120375079010326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 3825655833) (lf 7084360466799689891884) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 1108019659154571380) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 7674728336952530599984) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 548869) (lf 1024123) (lf 8781695110963702595632) (lf 548869)) (node (lf 4362330129) (lf 918841538447507508) (lf 4362330129) (lf 4362330129)) (node (lf 1007677) (lf 8265105209906579554348) (lf 1007677) (lf 1007677)) (node (lf 135804116164759) (lf 1098956382188716040) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 2885804043) (lf 3162391) (lf 8781713142954398154832) (lf 2885804043)) (node (lf 1400875) (lf 9297969740255699828752) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 1135023662652096590) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1062963868517138440) (lf 1827031) (lf 1827031))) (node (node (lf 26939175837705) (lf 3342663) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 7822320290746845429784) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 882790749048438804) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 8707745986390446866446) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301511) (lf 954842291477438480) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859460757) (lf 116561118134336) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436465229) (lf 1071957876786708536) (lf 5436465229) (lf 5436465229)) (node (lf 7449944113) (lf 1153018272636338212) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1335443) (lf 1153060609204256956) (lf 8707800052675719594040) (lf 1335443)) (node (lf 1466531) (lf 123156241842254) (lf 1466531) (lf 1466531)) (node (lf 855787295240175770) (lf 7822338317239982850094) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 712729) (lf 1098960780235292680) (lf 712729) (lf 712729))) (node (node (lf 112709673787531) (lf 3227943) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350181) (lf 9298113855443775946768) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 101165472088072) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 6493893502061884063756) (lf 843877) (lf 843877))) (node (node (lf 936845489248256140) (lf 3359067) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11215908654132681342992) (lf 105563719991326) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 1044920335768289302) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 7674584206371291693076) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026202252887867526) (lf 11678277678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 15033172046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556881) (lf 1107994370387132486) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 1153035864822644772) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 141304224555201) (lf 1153030369411907652) (lf 11074183301)) (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 9298059832039456702516) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 882802288551657480) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3391797) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460010125) (lf 6641539518842936737816) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 828747552983023628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1153018271025725452) (lf 1925283) (lf 1925283))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 1107975678689460260) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 7231862349700968775702) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410057) (lf 639043) (lf 3825410057) (lf 3825410057)) (node (lf 135801968320663) (lf 9297969747952281223198) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933445) (lf 1071986464089030764) (lf 5704933445) (lf 5704933445)) (node (lf 139104664461525) (lf 9002947947960004640806) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208351879) (lf 3227913) (lf 8560226107782356140102) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 9297870661063897497616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 1008911876090347584) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 891820483057057800) (lf 8389369933) (lf 8389369933))) (node (node (lf 783705509597364358) (lf 3408193) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026049810471) (lf 9297942723055982067736) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047028807) (lf 792718756098211854) (lf 7047028807) (lf 7047028807)) (node (lf 15638241477) (lf 9076861010750892507148) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087049461892) (lf 3473789) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 12080234548) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232238784583) (lf 882802294390292528) (lf 52232238784583) (lf 52232238784583)) (node (lf 1135037413930401964) (lf 1153052356557783062) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2080563215) (lf 878296495940796446) (lf 2080563215) (lf 2080563215)) (node (lf 4362543129) (lf 8264952087519248678956) (lf 4362543129) (lf 4362543129)) (node (lf 990909030104334484) (lf 792710503452475400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 9002893910262034235440) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 14020088513050675347548) (lf 9076861030542101807152) (lf 1106053)) (node (lf 6509764625) (lf 1008911880586788928) (lf 6509764625) (lf 6509764625)) (node (lf 1007659) (lf 7822230230848925761582) (lf 1007659) (lf 1007659)) (node (lf 1108007568553951430) (lf 882786895388639240) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 11476787339) (lf 3440927) (lf 9076897076931306881104) (lf 11476787339)) (node (lf 7181033515) (lf 9297978747454954586128) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 90170356359204) (lf 1614019) (lf 1614019)) (node (lf 6510338129) (lf 140751447654408) (lf 6510338129) (lf 6510338129))) (node (node (lf 44533509398541) (lf 3490125) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781442908838841073806) (lf 7822338305145354944536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 127557309112518) (lf 1062934734143586324) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638257831) (lf 8707800029585975410702) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 13087473688) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 112163608428616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223439) (lf 936856485035114564) (lf 6510223439) (lf 6510223439)) (node (lf 7315529777) (lf 7674728330355460833316) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1409359877) (lf 17249001711) (lf 9076843020541638803512) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 5829855753602429288464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389140541) (lf 8265096203806836424750) (lf 8389140541) (lf 8389140541)) (node (lf 5704851481) (lf 891802890870751240) (lf 5704851481) (lf 5704851481))) (node (node (lf 112711552868493) (lf 3162411) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 95667712540696) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111747289221) (lf 127553751547912) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9002677717688710758412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1543675923) (lf 3539291) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 116558836432926) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162573) (lf 1107970730551590934) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 9002803822876323872788) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1677910037) (lf 12215148598) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 138552693194836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159329734800) (lf 1062963871671484496) (lf 123159329734800) (lf 123159329734800)) (node (lf 1108019665060905138) (lf 7231916401692590342182) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1105927) (lf 3195139) (lf 9002947964452679057476) (lf 1105927)) (node (lf 10847144912193109418018) (lf 105562780467216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309023) (lf 8265096207105371308084) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 1062946276330831880) (lf 1827027) (lf 1827027))) (node (node (lf 43433863667727) (lf 3408183) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 711652309242986520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575462789314) (lf 1044920335097200652) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 9076680866765797359628) (lf 1876069) (lf 1876069))) (node (node (lf 10182981059645284720644) (lf 3391859) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16308953267) (lf 100067235512366) (lf 16308953267) (lf 16308953267)) (node (lf 130306960662733) (lf 882796796832153638) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 1153018271696814102) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 9298077834343338311710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852433477) (lf 1108015261108060268) (lf 7852433477) (lf 7852433477)) (node (lf 1135041812513980628) (lf 9003074048749571244070) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13356032135) (lf 3457291) (lf 9076734941847163109446) (lf 13356032135)) (node (lf 12416589991) (lf 7527046280379342618640) (lf 12416589991) (lf 12416589991)) (node (lf 106115691389105) (lf 9298167925027583557696) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 1071964470836232200) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 7822230218754297856024) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874309) (lf 936833944174329870) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 7674521152677973508110) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 684626312694005776) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 138550545711156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028197556295) (lf 1062946279485440048) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960495) (lf 6494001601647080685604) (lf 7449960495) (lf 7449960495))) (node (node (lf 52228882882575) (lf 878297596391964716) (lf 52228882882575) (lf 52228882882575)) (node (lf 101717107974297) (lf 7527136367765052981292) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653250196) (lf 1044912086343319560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1112522164304265398) (lf 8560181059691454447664) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1597573) (lf 114852565098911132447113276) (lf 7305793459875714990136) (lf 1597573)) (node (lf 1297089471254298640) (lf 109956397858883) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1548459) (lf 819750794927980590) (lf 1548459) (lf 1548459)) (node (lf 1108007568553853078) (lf 1062930883167813640) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1155085) (lf 3244321) (lf 9076897090125446414440) (lf 1155085)) (node (lf 15772000427) (lf 7822320286348798918672) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 130852286586990) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 140753058463752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5436219409) (lf 3457359) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 7896161310237346398232) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214667) (lf 747682760361295894) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 1153035863346249742) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145171) (lf 954852741401444376) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 1098986071620747332) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 7674737337554715590692) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 2483134469) (lf 17248936127) (lf 9076897063737167347768) (lf 2483134469)) (node (lf 11611185285) (lf 7084234350616960499728) (lf 11611185285) (lf 11611185285)) (node (lf 12953559221) (lf 9298167915131978907694) (lf 12953559221) (lf 12953559221)) (node (lf 598041) (lf 1107975676205760520) (lf 598041) (lf 598041))) (node (node (lf 7527046280383705464964) (lf 3359023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 109961363914776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 135250333057032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163))) (node (node (lf 14161191059) (lf 3195235) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 95669054717996) (lf 11879686289) (lf 11879686289)) (node (lf 100344237589254090412032012) (lf 828752501791981604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 7674737328758622568468) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910025) (lf 13087801408) (lf 1677910025) (lf 1677910025)) (node (lf 101717107859607) (lf 7379472335485979164702) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 1107999867945271376) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 7674674288259443916838) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 8781695121958818873412) (lf 4764803079)) (node (lf 12282355879) (lf 116557896908816) (lf 12282355879) (lf 12282355879)) (node (lf 12953575583) (lf 7896107283534492270646) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 140749299908616) (lf 1728667) (lf 1728667))) (node (node (lf 96216999387275) (lf 3359035) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 7527046284777389129752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 1107962482066153484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 9076689873965052117004) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579237) (lf 11677581358) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 1062940781927301158) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1153029266813255702) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12349284502) (lf 15033172003) (lf 12349284502) (lf 12349284502)) (node (lf 35737953558581) (lf 6641611587432091074604) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 140753327054956) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 9002839867066505691184) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 79791760533807327459983364) (lf 3195149) (lf 9076861042636729712710) (lf 79791760533807327459983364)) (node (lf 15637815461) (lf 7084333429808762830864) (lf 15637815461) (lf 15637815461)) (node (lf 141300197728433) (lf 8265096218100487585864) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510338127) (lf 936857579513495560) (lf 6510338127) (lf 6510338127))) (node (node (lf 44531361898509) (lf 3227973) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 8264961083723387158552) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259970569) (lf 1098963530759962638) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7231871352502177021966) (lf 1892455) (lf 1892455))) (node (node (lf 47832447049751) (lf 711647910458277904) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 12214452278) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028197523471) (lf 140749299908635) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 7231916400593078714404) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 855771350710796430) (lf 918841537910636588) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526453) (lf 8265042159511796252716) (lf 12953526453) (lf 12953526453)) (node (lf 7986667591) (lf 140746883694600) (lf 7986667591) (lf 7986667591)) (node (lf 974953) (lf 9076689893756261417008) (lf 974953) (lf 974953)))))) (node (node (node (node (node (lf 90117) (lf 958521) (lf 9076734929752535203888) (lf 90117)) (node (lf 2080579601) (lf 864786796906020910) (lf 2080579601) (lf 2080579601)) (node (lf 516157) (lf 8265060173910305767468) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 936826793187459080) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1138699) (lf 3424531) (lf 8707908152260916215888) (lf 1138699)) (node (lf 127555698213028) (lf 810727102998806544) (lf 127555698213028) (lf 127555698213028)) (node (lf 1153027620231151792) (lf 7896161338824648720460) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321431) (lf 1107994367903711240) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435957263) (lf 3227975) (lf 5435957263) (lf 5435957263)) (node (lf 131403384971431) (lf 7822284261949826400280) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614661) (lf 747682760227078164) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 7231952417295469838350) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421443301523) (lf 918813493921603600) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929432590) (lf 1044936279022436408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 8781442902787499622436) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1204363) (lf 141304224653501) (lf 9002902921859335503928) (lf 1204363)) (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 6510272585) (lf 1044917583901540360) (lf 6510272585) (lf 6510272585))) (node (node (lf 9887797105876965343236) (lf 3326245) (lf 1153055660864077932) (lf 9887797105876965343236)) (node (lf 1417261) (lf 9298077826646756917264) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 90170355646472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942032) (lf 1108019656671526920) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 96766755192972) (lf 3211609) (lf 96766755192972) (lf 96766755192972)) (node (lf 4362477613) (lf 95668115193886) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 882790749182656534) (lf 1679437) (lf 1679437)) (node (lf 860261) (lf 8707538824106122330132) (lf 860261) (lf 860261))) (node (node (lf 6715326495144419672198) (lf 11544059948) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223377) (lf 1062958374113345606) (lf 6510223377) (lf 6510223377)) (node (lf 111830139851395719213236274) (lf 8781587017975575740452) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000375941) (lf 17249050849) (lf 8781541999571487998020) (lf 10000375941)) (node (lf 125906229502117) (lf 7895891089861657165840) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 8265006135112823734324) (lf 16980091053) (lf 16980091053)) (node (lf 761883) (lf 1062940778772611080) (lf 761883) (lf 761883))) (node (node (lf 43431850270731) (lf 3244337) (lf 43431850270731) (lf 43431850270731)) (node (lf 130304007577765) (lf 123155503644696) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435608825863) (lf 738675560435449868) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892515) (lf 7674638245168773726220) (lf 1892515) (lf 1892515))) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 1062939682415673380) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501035) (lf 9076861015148939018260) (lf 8389501035) (lf 8389501035))) (node (node (lf 204821) (lf 13690830915) (lf 204821) (lf 204821)) (node (lf 135801968418967) (lf 7895990176750040891422) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309182611) (lf 1108013062084804712) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 8560181054193896308774) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 1153051260133146692) (lf 4764917767)) (node (lf 15503515783) (lf 6715326490739862650896) (lf 15503515783) (lf 15503515783)) (node (lf 12819226783) (lf 8265042170506912530496) (lf 12819226783) (lf 12819226783)) (node (lf 8389402717) (lf 1062950674377408520) (lf 8389402717) (lf 8389402717))) (node (node (lf 96217938911367) (lf 3522875) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 7527055291976643887128) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 698140415144149006) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1153035863212032012) (lf 6778560549) (lf 6778560549))) (node (node (lf 954846693886673028) (lf 3391869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 828759092217905179) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 1153049058022850582) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (node (lf 35737953542169) (lf 7527082324569524437036) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206549) (lf 140753864188020) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 8560172052492199690288) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 90119) (lf 1007731) (lf 9076843016143592292400) (lf 90119)) (node (lf 6509813777) (lf 918839888039215168) (lf 6509813777) (lf 6509813777)) (node (lf 516147) (lf 9298122878036193493036) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 1107963581577674760) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 80396297311661228071944203) (lf 3277079) (lf 9003074071839315427408) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 7527091316375616405520) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 1008923970718318670) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1071971067906097160) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361882121) (lf 3375437) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 8265042148516679974936) (lf 131403384938639) (lf 131403384938639)) (node (lf 114362699792580) (lf 891797948303196180) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040927463) (lf 9002893891570336563214) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985504407) (lf 963849490866397200) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523155985) (lf 1098979474550980664) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449747505) (lf 7674674287159932289060) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609204125884) (lf 9002947957855609290808) (lf 7158066364012550996100)) (node (lf 1351717) (lf 123158389325902) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 6510256201) (lf 140747554865160) (lf 6510256201) (lf 6510256201))) (node (node (lf 112711552835723) (lf 3260711) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 8265105194513416765456) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 107762541953032) (lf 117111478853765) (lf 117111478853765)) (node (lf 827459) (lf 6789041407241773760524) (lf 827459) (lf 827459))) (node (node (lf 114361021636750) (lf 3391835) (lf 114361021636750) (lf 114361021636750)) (node (lf 11879702701) (lf 109961766567966) (lf 11879702701) (lf 11879702701)) (node (lf 51132727140421) (lf 1062934734277804054) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108541542600) (lf 6789194534027151147028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551489900678) (lf 11677491246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 16912449614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085524113) (lf 140750777180230) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 8781713118765142343716) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221666949) (lf 141304157438144) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592303) (lf 9298077846437966217268) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 891809487940616200) (lf 1810643) (lf 1810643))) (node (node (lf 25840603750411) (lf 3424565) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 6715326495137909162008) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023060679) (lf 882790748511567884) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 7231952416195958210572) (lf 1990851) (lf 1990851))) (node (node (lf 46732801122309) (lf 3482023) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 140748495478820) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 7674584207470803320854) (lf 7315693613) (lf 7315693613))) (node (node (lf 204809) (lf 1597518) (lf 204809) (lf 204809)) (node (lf 7010591510958326464662) (lf 9297978755151535980574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933397) (lf 1071986461941547116) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461493) (lf 9076734924254977064998) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13355835527) (lf 3260681) (lf 8707800060372300988486) (lf 13355835527)) (node (lf 11879637157) (lf 6420241635954756255760) (lf 11879637157) (lf 11879637157)) (node (lf 4362575921) (lf 8265096213702441074752) (lf 4362575921) (lf 4362575921)) (node (lf 15101305045) (lf 936856480001851400) (lf 15101305045) (lf 15101305045))) (node (node (lf 783713206245908618) (lf 3440961) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34637770711055) (lf 6715425574329711493144) (lf 34637770711055) (lf 34637770711055)) (node (lf 4899528713) (lf 828747553117241358) (lf 4899528713) (lf 4899528713)) (node (lf 15638241445) (lf 1153051256375050252) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087250813060) (lf 3506557) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028331806791) (lf 891809493645049904) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413527748780) (lf 9076897045045469675542) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 4228112399) (lf 864780749256523806) (lf 4228112399) (lf 4228112399)) (node (lf 11511056563710617616408) (lf 9297969755648862617644) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1098999269653364884) (lf 828739301008310280) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 9076680886557006659632) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347516) (lf 1153051258790969392) (lf 1138821)) (node (lf 6510092313) (lf 1135012670153392192) (lf 6510092313) (lf 6510092313)) (node (lf 94905178124558540946620442) (lf 7896017207143898185774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999917328870719638) (lf 891794094777597960) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13624270987) (lf 3490079) (lf 8781713156148537688168) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 7379562399781945344016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 96767426125872) (lf 1630403) (lf 1630403)) (node (lf 794717) (lf 1062977062656868360) (lf 794717) (lf 794717))) (node (node (lf 3288473609) (lf 3359055) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651726) (lf 9298077831044803428376) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 127557309112516) (lf 1071941933398343700) (lf 127557309112516) (lf 127557309112516)) (node (lf 16577847527) (lf 8781587005880947834894) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 783709902542848024) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 13422411848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412305) (lf 1044942876092203076) (lf 53331750412305) (lf 53331750412305)) (node (lf 7047094321) (lf 8707745998485074772004) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2483101701) (lf 17249001695) (lf 9003074058645175894072) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 6346364587667236257808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 696345) (lf 936838887815544840) (lf 696345) (lf 696345))) (node (node (lf 112711552835717) (lf 3375405) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 129752774836232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 8707538819708075819020) (lf 1892581) (lf 1892581))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702673) (lf 117658348077086) (lf 11879702673) (lf 11879702673)) (node (lf 59929625468997) (lf 140747891458070) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 9076590799171296296980) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 12214362166) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 123159664394326) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329702032) (lf 1062963869524000848) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 7305703377987562766374) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 9076734940747651481668) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 109960827043856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 9298113875234985246772) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 1071953475719790600) (lf 1827019) (lf 1827019))) (node (node (lf 81604190059559036492267526) (lf 3424567) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 9297870665461944008728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963880284776317062) (lf 1062934733606715404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 1153029266142167052) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308920467) (lf 105564793733166) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 891803996086911014) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 7674674279463350894614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101165338640532) (lf 14362632278) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651826838) (lf 963857187447881758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704818709) (lf 1108015258960576620) (lf 5704818709) (lf 5704818709)) (node (lf 1135041812513980596) (lf 9076861025044543668262) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 891803995751956615) (lf 3490059) (lf 8707908146763358076998) (lf 891803995751956615)) (node (lf 15637815463) (lf 7822194185559232315408) (lf 15637815463) (lf 15637815463)) (node (lf 141300197744817) (lf 7822338331533634011208) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980353237) (lf 1098986069003108360) (lf 16980353237) (lf 16980353237))) (node (node (lf 9346855575561) (lf 3547567) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957880799342247591950) (lf 8264952076524132401176) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535120437257) (lf 1044920335231418382) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 6493992582353198022670) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447000599) (lf 10939924496) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 43435743043599) (lf 1071953478740197424) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 7674593222366639472676) (lf 7449927759) (lf 7449927759))) (node (node (lf 86441664369572064459407374) (lf 864785697394393132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1062926485121237000) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 8707755012281399296048) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1138823) (lf 141304224719085) (lf 7674728341350577111096) (lf 1138823)) (node (lf 10625756967207314849808) (lf 109964249645128) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 1071938082556772360) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217674763) (lf 3178789) (lf 1153055660595642472) (lf 42334217674763)) (node (lf 11745452171) (lf 7896107262643771342864) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 85221546491912) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 1071986461069115400) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 97316511015053) (lf 3490127) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189365777) (lf 8265096191712208519192) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772262603) (lf 792716001010737174) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 8781695092272004923406) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 10603487262) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 1107993270875504708) (lf 6510223437) (lf 6510223437)) (node (lf 1657385142991847472) (lf 8707755005684329529380) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 4630618117) (lf 140753999085790) (lf 1153055657374416952) (lf 4630618117)) (node (lf 15369347237) (lf 7379382255796850196496) (lf 15369347237) (lf 15369347237)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 12691792315561036808216) (lf 140748494503944) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 918828891648401546) (lf 3408175) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238059478307602444) (lf 112160387203096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 17181138952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 7674584201973245181964) (lf 1876131) (lf 1876131))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 98967589650476) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827885064449117683724) (lf 882795697320525860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 8707908119275567382548) (lf 16040943787) (lf 16040943787))) (node (node (lf 204823) (lf 13422362659) (lf 204823) (lf 204823)) (node (lf 135802102669479) (lf 7527046288075924013086) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 140751448268880) (lf 16309199059) (lf 16309199059)) (node (lf 8389566517) (lf 7305793449980110340134) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1153049061109858372) (lf 1543626759)) (node (lf 11745419399) (lf 117657408552976) (lf 11745419399) (lf 11745419399)) (node (lf 1581247) (lf 8265042165009354391606) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 882806686598234120) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365063) (lf 3391803) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 1107970729880502284) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1153030365653811212) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3539321) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864371) (lf 116559910174766) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306960629901) (lf 1071947981182058534) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 1153030366324899862) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12349284500) (lf 15033720928) (lf 12349284500) (lf 12349284500)) (node (lf 31339772813337) (lf 6715398563727063498796) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 1099009161364930670) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 9076626843361478115376) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 9740205138888510980100) (lf 3244301) (lf 1153051260267364422) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 7379481334988652527632) (lf 15637880997) (lf 15637880997)) (node (lf 141300197695665) (lf 9298113886230101524552) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338079) (lf 1044943972181000200) (lf 6510338079) (lf 6510338079))) (node (node (lf 1140973577) (lf 3293509) (lf 1140973577) (lf 1140973577)) (node (lf 97318524477583) (lf 9297978751853001097240) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047094345) (lf 1107970730014720014) (lf 7047094345) (lf 7047094345)) (node (lf 7449944167) (lf 7231916388498450808846) (lf 7449944167) (lf 7449944167))) (node (node (lf 84022336846697872777953286) (lf 774708755769425936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322573477) (lf 116560447045686) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644900102929465414) (lf 140749300785200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 7305703376888051138596) (lf 16040943791) (lf 16040943791))) (node (node (lf 999886538786652302) (lf 94568939372588) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288703129) (lf 9298059827641410191404) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839052823) (lf 738668406630367240) (lf 5839052823) (lf 5839052823)) (node (lf 7986815033) (lf 1153030368069730352) (lf 7986815033) (lf 7986815033)))))) (node (node (node (node (node (lf 155653) (lf 860217) (lf 1153035865627951152) (lf 155653)) (node (lf 4362330137) (lf 900827139535339566) (lf 4362330137) (lf 4362330137)) (node (lf 499755) (lf 9298077842039919706156) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 1044913185854963720) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1006739467) (lf 3522835) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 127555698294950) (lf 7822230214356251344912) (lf 127555698294950) (lf 127555698294950)) (node (lf 1153027620231119024) (lf 9298167931624653324364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843423) (lf 140750776483848) (lf 1843423) (lf 1843423))) (node (node (lf 44533509398543) (lf 3260743) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384971407) (lf 8265006119719660945432) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147973) (lf 792718756500865044) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 7674674275065304383502) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834835) (lf 79170072240144) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025301) (lf 112163071557696) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1062950677531951160) (lf 1712209) (lf 1712209)) (node (lf 7449976881) (lf 9002803831672416895012) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 1335435) (lf 139104664527037) (lf 9076689898154307928120) (lf 1335435)) (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 7896107279136445759534) (lf 1466523) (lf 1466523)) (node (lf 794711) (lf 1062931982679457800) (lf 794711) (lf 794711))) (node (node (lf 81000834017446539126980612) (lf 3162407) (lf 1153056760375722092) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 954842291477528592) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 91269867290632) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668560) (lf 140753863868424) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 114358941237388) (lf 3277145) (lf 114358941237388) (lf 114358941237388)) (node (lf 3288702993) (lf 98966650126366) (lf 3288702993) (lf 3288702993)) (node (lf 44535388921925) (lf 891797948437413910) (lf 44535388921925) (lf 44535388921925)) (node (lf 860233) (lf 1153003977911222292) (lf 860233) (lf 860233))) (node (node (lf 7895918115861830975622) (lf 11543273516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 138552156323916) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 1071965573368102982) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 9002947946860493013028) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074117765) (lf 17249050817) (lf 9002902928456405270596) (lf 11074117765)) (node (lf 125905692565637) (lf 9297843639466133225488) (lf 125905692565637) (lf 125905692565637)) (node (lf 1135012671898681516) (lf 9298023803242437673012) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778315) (lf 1098969576328445960) (lf 778315) (lf 778315))) (node (node (lf 25840603766799) (lf 3309873) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511117) (lf 138548666662936) (lf 103915728511117) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 747682759690207244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 8707655913298387664908) (lf 1990891) (lf 1990891))) (node (node (lf 46732801122323) (lf 3375473) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 11543363628) (lf 3557187603) (lf 3557187603)) (node (lf 114912724082829) (lf 1071946881670430756) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 1153055654958497812) (lf 7315742765) (lf 7315742765))) (node (node (lf 31337759285257) (lf 13691805772) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 8264925058224903012382) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929188018558074372242) (lf 140753058881640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 9076689888258703278118) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4765048839) (lf 3178761) (lf 1153052359644790852) (lf 4765048839)) (node (lf 100617059360903) (lf 7526983229984559317008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 918839882334961728) (lf 1564847) (lf 1564847)) (node (lf 6241820749) (lf 1098979471933243400) (lf 6241820749) (lf 6241820749))) (node (node (lf 6420178585566483398790) (lf 3350935) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 783709903281045528) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 738675560569667598) (lf 5436416071) (lf 5436416071)) (node (lf 15906709733) (lf 9076842996352382992396) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087250813074) (lf 3416479) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 109963242962996) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 828759098861748272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 9076861016248450646038) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 7822230229749414133804) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 140753998405750) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 8707746005082144538672) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 155659) (lf 1007723) (lf 8781713125362212110384) (lf 155659)) (node (lf 6510092319) (lf 918839882200670272) (lf 6510092319) (lf 6510092319)) (node (lf 516139) (lf 9298167914032467279916) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 675621309442588680) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 9597722763) (lf 3359007) (lf 9076861048134287851600) (lf 9597722763)) (node (lf 7181017131) (lf 819734302253563920) (lf 7181017131) (lf 7181017131)) (node (lf 614467) (lf 1135030259721961550) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 1098992666072973320) (lf 1826975) (lf 1826975))) (node (node (lf 3288473613) (lf 3391821) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 9298059816646293913624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747652) (lf 936833944576983060) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577798375) (lf 1153029266276384782) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 10939990040) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 140749837656120) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315726417) (lf 8707691955289546227748) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1089541) (lf 1153060608667254972) (lf 9076734934150581715000) (lf 1089541)) (node (lf 29140078338053) (lf 1008922875703066708) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575925) (lf 963865983540903982) (lf 4362575925) (lf 4362575925)) (node (lf 794709) (lf 792723697592205320) (lf 794709) (lf 794709))) (node (node (lf 95117487743109) (lf 3309863) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 86871619387416) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907571875973) (lf 108862053597192) (lf 125907571875973) (lf 125907571875973)) (node (lf 827427) (lf 7674485122781442850828) (lf 827427) (lf 827427))) (node (node (lf 114361021636748) (lf 3473755) (lf 114361021636748) (lf 114361021636748)) (node (lf 106114751783085) (lf 112160789856286) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 7305703368091958116372) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551422750854) (lf 13087653934) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 117661971955796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 1044949473161969744) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 9003074047650059616292) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 8707800059272789360708) (lf 13221798021)) (node (lf 56628540203047) (lf 98965710602256) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592287) (lf 1008905279020580916) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 936845484885409800) (lf 1810635) (lf 1810635))) (node (node (lf 43432789794827) (lf 3473717) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884109) (lf 7379409281792660979736) (lf 130304812884109) (lf 130304812884109)) (node (lf 118210990497927) (lf 891797947766325260) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 7674674273965792755724) (lf 1990819) (lf 1990819))) (node (node (lf 10182836929063844724740) (lf 3506545) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16308936883) (lf 138550008840236) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 792724804284579878) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1153011674626949142) (lf 8389501005) (lf 8389501005))) (node (node (lf 466969) (lf 14228414548) (lf 466969) (lf 466969)) (node (lf 9076653869361651925158) (lf 8265006123018195828766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 1099008061853302892) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 8707908129171172032550) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208417415) (lf 3293449) (lf 8781587036667273412678) (lf 11208417415)) (node (lf 12416508069) (lf 6715389541134645952528) (lf 12416508069) (lf 12416508069)) (node (lf 4362543153) (lf 9298113881832055013440) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 1044942872669356040) (lf 15101305037) (lf 15101305037))) (node (node (lf 783713206245908614) (lf 3473729) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 882790748645785614) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 9076897039547911536652) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 117659824472116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 936845489918836784) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1153055655092715542) (lf 1957999) (lf 1957999))) (node (node (lf 6375596047) (lf 89620801503262) (lf 6375596047) (lf 6375596047)) (node (lf 106115288719541) (lf 7084369473998944649260) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 891789696731021320) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1153029268558086192) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 14020088513050675216444) (lf 9076897059339120836656) (lf 1204357)) (node (lf 6510092305) (lf 918844280247222339) (lf 6510092305) (lf 6510092305)) (node (lf 1564861) (lf 8264952088618760306734) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951382) (lf 936830091722391560) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 13624500363) (lf 3522847) (lf 9003074085033454960744) (lf 13624500363)) (node (lf 11745468587) (lf 8265006115321614434320) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 107762542403652) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 1071984262045827080) (lf 6510321745) (lf 6510321745))) (node (node (lf 5435957257) (lf 3408207) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715618958) (lf 1008889885857792024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 1107970730417373204) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 9002947934765865107470) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488019) (lf 918817891968114712) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 116561655005256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436465169) (lf 1062957274601717828) (lf 5436465169) (lf 5436465169)) (node (lf 1657385143260479568) (lf 9002893903664964468772) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4630585349) (lf 17249001663) (lf 9076861034940148318264) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 6420151563962208682000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107765) (lf 8265105211006091182126) (lf 8389107765) (lf 8389107765)) (node (lf 794697) (lf 1062939679260966920) (lf 794697) (lf 794697))) (node (node (lf 774698310208405636) (lf 3391789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651620) (lf 100065759117336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 130852286480392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1153003977374351372) (lf 1925349) (lf 1925349))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783057) (lf 123155906297886) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 12886237248) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 138552827412566) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 1071971070926241872) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 9076590809066900946982) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1153035866970128452) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 112159850332176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 1098975073886666760) (lf 1826971) (lf 1826971))) (node (node (lf 81605370723237347941498886) (lf 3473719) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 7084324427007554584600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035937878814244998) (lf 1071941932861472780) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 7674737324360576057356) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235091) (lf 3277175) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 109962840309806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 936839992360697894) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1153022669743390742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268885140) (lf 14362001475) (lf 10268885140) (lf 10268885140)) (node (lf 9076653868811560468630) (lf 1134993975838097438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852433429) (lf 140753326931995) (lf 7852433429) (lf 7852433429)) (node (lf 1135041812513849524) (lf 8707691961886615994416) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 40133852274697) (lf 3522827) (lf 8781695123058330501190) (lf 40133852274697)) (node (lf 15637880999) (lf 9297933711458680799248) (lf 15637880999) (lf 15637880999)) (node (lf 106115557171377) (lf 954873077803106376) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353229) (lf 1107993268392067080) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140973581) (lf 3178821) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 7084369463003828371480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028805) (lf 1062934733740933134) (lf 7047028805) (lf 7047028805)) (node (lf 16443547813) (lf 7231862345302922264590) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650327059) (lf 9664225296) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 109963377180726) (lf 101716973740181) (lf 101716973740181)) (node (lf 61029271330887) (lf 1098975076504469552) (lf 61029271330887) (lf 61029271330887)) (node (lf 7449927727) (lf 8707610890496253411364) (lf 7449927727) (lf 7449927727))) (node (node (lf 105014031999119) (lf 900827139401121836) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719513) (lf 8265006130714777223212) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839151175) (lf 1098955282677071880) (lf 5839151175) (lf 5839151175)) (node (lf 974965) (lf 8781541988576371720240) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1204359) (lf 141304224719069) (lf 8560172056890246201400) (lf 1204359)) (node (lf 1297089473536000016) (lf 1135017070347386952) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 5839167561) (lf 738672804676943880) (lf 5839167561) (lf 5839167561))) (node (node (lf 42334217707533) (lf 3195173) (lf 1153056760107286632) (lf 42334217707533)) (node (lf 15772016811) (lf 8265042144118633463824) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 85221680726024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1099008059235991560) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114908697059469) (lf 3539279) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719405) (lf 8265105198911463276568) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 792718756635082774) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 8781713106670514438158) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 10940039198) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638441930791) (lf 13690847308) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448785) (lf 140750642962500) (lf 5436448785) (lf 5436448785)) (node (lf 1657384043480219696) (lf 9076689887159191650340) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 2483200005) (lf 140753998954686) (lf 7674737355146901635140) (lf 2483200005)) (node (lf 12148056197) (lf 7526956208386795044880) (lf 12148056197) (lf 12148056197)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 792724797103849480) (lf 778333) (lf 778333))) (node (node (lf 918828891447050372) (lf 3457327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 10201186328) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 698136016963354636) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 6789194529629104635916) (lf 1925351) (lf 1925351))) (node (node (lf 14161207443) (lf 3342691) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 100067101294636) (lf 12953460881) (lf 12953460881)) (node (lf 100344827939109294114947084) (lf 891802896575283236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 8781695095570539806740) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301641) (lf 13422362691) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 7822194193255813709854) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 1062977065811017832) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 7674728331454972461094) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 8781713136357328388164) (lf 2617368583)) (node (lf 15503581351) (lf 123154966773776) (lf 15503581351) (lf 15503581351)) (node (lf 12819292335) (lf 9298059833138968330294) (lf 12819292335) (lf 12819292335)) (node (lf 999920077649821850) (lf 891813885987192840) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96216999387271) (lf 3440955) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349415) (lf 9297933715856727310360) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120453701) (lf 1107962482402443276) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 8707800028486463782924) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 117659421818926) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 1098969578946330662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 9076734915458884042774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 7084333445201925619756) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319253) (lf 1108016360619688046) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 1153022671488221232) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9740205143286557491204) (lf 3162383) (lf 1153052359779008582) (lf 9740205143286557491204)) (node (lf 15637881009) (lf 7527055287578597376016) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 8265105225299742343240) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054863) (lf 1062958370958917640) (lf 6376054863) (lf 6376054863))) (node (node (lf 26939175854089) (lf 3342661) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015240155279) (lf 7379562404179991855128) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436416009) (lf 140747891392526) (lf 5436416009) (lf 5436416009)) (node (lf 7047274567) (lf 7674638246268285353998) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517438318590189256710) (lf 878297594512916496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322573461) (lf 117659958689846) (lf 134702322573461) (lf 134702322573461)) (node (lf 100948774286038799349235726) (lf 882806692436803640) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 7674638258362913259556) (lf 16040911023) (lf 16040911023))) (node (node (lf 999903581552459926) (lf 107213927071788) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416622745) (lf 918828887218683948) (lf 12416622745) (lf 12416622745)) (node (lf 7986667543) (lf 792711602964119560) (lf 7986667543) (lf 7986667543)) (node (lf 974905) (lf 8560226095687728234544) (lf 974905) (lf 974905)))))) (node (node (node (node (node (lf 286725) (lf 1693418338862825528) (lf 8707908134668730171440) (lf 286725)) (node (lf 6509813785) (lf 107214061289518) (lf 6509813785) (lf 6509813785)) (node (lf 499739) (lf 9298113870836938735660) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 1062927584632881160) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 2885787659) (lf 3195157) (lf 9076843033735778336848) (lf 2885787659)) (node (lf 127555698294948) (lf 8264952072126085890064) (lf 127555698294948) (lf 127555698294948)) (node (lf 1153027620096901296) (lf 1008922871206674510) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321375) (lf 1044949469739221000) (lf 15101321375) (lf 15101321375))) (node (node (lf 1140957193) (lf 3293511) (lf 1140957193) (lf 1140957193)) (node (lf 105015105872015) (lf 9298023787849274884120) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035271) (lf 828747553519894548) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 7674728318260832927758) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 107212048023568) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 12885540928) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412365) (lf 1062950675384467512) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 9076590807967389319204) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1597579) (lf 1153060609204256988) (lf 8560226100085774745656) (lf 1597579)) (node (lf 1400995) (lf 1135019269370642508) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 8265042160611307880494) (lf 1400987) (lf 1400987)) (node (lf 712777) (lf 1071939182068416520) (lf 712777) (lf 712777))) (node (node (lf 95117487743115) (lf 3211559) (lf 1153056760912593012) (lf 95117487743115)) (node (lf 24741897609229) (lf 1134986279256702992) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713432342661) (lf 96767425511432) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589652176) (lf 140753998102536) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 936845489248256140) (lf 3342681) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477585) (lf 100066161770526) (lf 4362477585) (lf 4362477585)) (node (lf 59928551710789) (lf 936833944711200790) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 6493992585651732906004) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551489900690) (lf 13087637548) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 14362001486) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912724066449) (lf 1098987171132375110) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662547) (lf 9076734923155465437220) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221601413) (lf 17248821441) (lf 9076689904751377694788) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 86871082516496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 828759092217905160) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 43432789811215) (lf 3375413) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577741) (lf 6420178589958019465240) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217785703672605851654) (lf 792718755963994124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 9076590794773249785868) (lf 1925315) (lf 1925315))) (node (node (lf 29138736029701) (lf 3408241) (lf 29138736029701) (lf 29138736029701)) (node (lf 7717969971) (lf 116559775957036) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871749) (lf 1098968479434702884) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 6493992586751244533782) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1677893641) (lf 1335374) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322663) (lf 7822230222052832739358) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1071986461069115419) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 8707800042780114944038) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134610055) (lf 3211529) (lf 1153055658179723332) (lf 10134610055)) (node (lf 127005875364007) (lf 7895918111459421437968) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 7896125303430559924288) (lf 1564831) (lf 1564831)) (node (lf 8389369941) (lf 1107986671322202120) (lf 8389369941) (lf 8389369941))) (node (node (lf 711647915559436422) (lf 3375425) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 25841409253391) (lf 8264925054926368129048) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 9003074034455920082956) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 112162266251316) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 828759096714264624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 1153051257046138902) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302559) (lf 774708756708950046) (lf 1302559) (lf 1302559)) (node (lf 3825639449) (lf 7896017206044386557996) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 639588113840177160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 8781532981377116962864) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 9003074054247129382960) (lf 77978150488493595035746308)) (node (lf 4362280977) (lf 105564055650368) (lf 4362280977) (lf 4362280977)) (node (lf 417835) (lf 7084360467899201519662) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 828743699054886920) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624254603) (lf 3408159) (lf 1153051260938453072) (lf 13624254603)) (node (lf 3154468875) (lf 8264961079325340647440) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1107999865461932040) (lf 1843297) (lf 1843297))) (node (node (lf 5435957261) (lf 3457357) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 918817892102406168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 127556839325892) (lf 1044920335634071572) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257863) (lf 8560226076996030562318) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 10201096216) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 891820488761327684) (lf 5436465225) (lf 5436465225)) (node (lf 7315726385) (lf 7305793448880598712356) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 872488965) (lf 1139544861982818492) (lf 9003056044246666379320) (lf 872488965)) (node (lf 55528894341157) (lf 83572547584016) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575917) (lf 7896161322331974303790) (lf 4362575917) (lf 4362575917)) (node (lf 696393) (lf 882795691481792520) (lf 696393) (lf 696393))) (node (node (lf 112709673787525) (lf 3326247) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 94568200896536) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 114359611817992) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 8707502790911056789516) (lf 843843) (lf 843843))) (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 10603839518) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535388872717) (lf 1098963531296833558) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8707655917696434176020) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253401) (lf 12080930868) (lf 1253401) (lf 1253401)) (node (lf 93696104703966975552176150) (lf 123159530176596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912656949392) (lf 1062963868517138459) (lf 114912656949392) (lf 114912656949392)) (node (lf 16309182643) (lf 9076861023945032040484) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 882795696851353733) (lf 3187075) (lf 8781587035567761784900) (lf 882795696851353733)) (node (lf 10846928735012479320070) (lf 100065222246416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 7896161325630509187124) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 1044931877552914440) (lf 1810587) (lf 1810587))) (node (node (lf 43432789794823) (lf 3359031) (lf 43432789794823) (lf 43432789794823)) (node (lf 6936768500368374268044) (lf 7526983234382605828120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127008023044231) (lf 936833944040112140) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 8707691942095406694412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840614172431630340) (lf 3539313) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 98967723868206) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 828753601303609382) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 1153012774138593302) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410057) (lf 14227767363) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925142) (lf 918821190637289502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820741) (lf 1108015258624950299) (lf 6241820741) (lf 6241820741)) (node (lf 134705544077493) (lf 8781713119864653971494) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355901063) (lf 3326217) (lf 9002947965552190685254) (lf 13355901063)) (node (lf 15637733541) (lf 7084324422609508073488) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568176) (lf 8265105220901695832128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980386013) (lf 1062957271447273480) (lf 16980386013) (lf 16980386013))) (node (node (lf 783713206178758790) (lf 3506497) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 810731501045317656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416069) (lf 891797947900542990) (lf 5436416069) (lf 5436416069)) (node (lf 15906676933) (lf 7231799294908138962958) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 123157382692916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028331806735) (lf 1044931880975925296) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960527) (lf 1153056754604359702) (lf 7449960527) (lf 7449960527))) (node (node (lf 34636696838159) (lf 783720904101576748) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639157) (lf 9297978762848117375020) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 936825693675814920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7674737344151785357360) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 14020088513050138345532) (lf 1153055656837546032) (lf 1335429)) (node (lf 1297071879068254224) (lf 918844288233209928) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1548467) (lf 7379517380278345973806) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 1044916484389896200) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7453250302387237781643) (lf 3178785) (lf 9076861061328427384936) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 900799095546380304) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 129752774959212) (lf 1728707) (lf 1728707)) (node (lf 794705) (lf 1108013059601661960) (lf 794705) (lf 794705))) (node (node (lf 44533509398537) (lf 3440975) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 1134990677303214104) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 738675561106538518) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 9076734911060837531662) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 83568118751256) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 117661166649416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 1071964473856475204) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479536) (lf 1153029267752779812) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 1409392645) (lf 17248936159) (lf 1153051259327840312) (lf 1409392645)) (node (lf 12148121765) (lf 6715299469142098378768) (lf 12148121765) (lf 12148121765)) (node (lf 8389107757) (lf 9298122879135705120814) (lf 8389107757) (lf 8389107757)) (node (lf 794649) (lf 1098968476816801800) (lf 794649) (lf 794649))) (node (node (lf 918813498284261508) (lf 3457325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421184014633310388236) (lf 105563317338136) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412634141899923931268) (lf 134150821412872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 6493992581253686394892) (lf 1990885) (lf 1990885))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 138549069316126) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 792723704772952100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 7674728321559367811092) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 12885450816) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 1098992668690514000) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 1153018272770555942) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 9664315408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 8265006136212335362102) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 1107982273275625480) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365067) (lf 3277113) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 7379472332187444281368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 1098963530625744908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 8707754992490189996044) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 1044926383417786406) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 7674728322658879438870) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101165338640532) (lf 14362894422) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 9298113863140357341214) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 140753327317100) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 8781478938181588418608) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9739988966106397196292) (lf 3178765) (lf 1153049061244076102) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 6715398548333900709904) (lf 12416589989) (lf 12416589989)) (node (lf 141300197728441) (lf 963880277192065096) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338135) (lf 140750642249736) (lf 6510338135) (lf 6510338135))) (node (node (lf 26939175854093) (lf 3195205) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 819738700300075032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899512329) (lf 1071941932995690510) (lf 4899512329) (lf 4899512329)) (node (lf 15369543845) (lf 7674584203072756809742) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832446984211) (lf 13087408144) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025331) (lf 112162400469046) (lf 134702591025331) (lf 134702591025331)) (node (lf 52232104501263) (lf 1107982275759226928) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 6789194542823244169252) (lf 7449731119) (lf 7449731119))) (node (node (lf 122606218043535) (lf 918828892922937388) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416639129) (lf 7527172396562072010796) (lf 12416639129) (lf 12416639129)) (node (lf 6376054855) (lf 1107962482066030600) (lf 6376054855) (lf 6376054855)) (node (lf 7986913337) (lf 9002902917461288992816) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1335431) (lf 141304224719037) (lf 8707746009480191049784) (lf 1335431)) (node (lf 303139) (lf 112155421147203) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 7822284274044454305838) (lf 1564843) (lf 1564843)) (node (lf 712789) (lf 828744798566531080) (lf 712789) (lf 712789))) (node (node (lf 42334217674757) (lf 3227941) (lf 9076870070726705397868) (lf 42334217674757)) (node (lf 15771984011) (lf 9298059812248247402512) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 85222083428360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 1108015258624950280) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 114910844559503) (lf 3424599) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477615) (lf 9298167903037351002136) (lf 4362477615) (lf 4362477615)) (node (lf 15772246155) (lf 792716006044074006) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 9076861011850404134926) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 10603749406) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 116561923440716) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 936857584546742342) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 8560226089090658467876) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 140753462083774) (lf 8560181070686570725444) (lf 4630683653)) (node (lf 15369412773) (lf 684626313432203280) (lf 15369412773) (lf 15369412773)) (node (lf 12685058221) (lf 9297978767246163886132) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 882796790993436680) (lf 761939) (lf 761939))) (node (node (lf 918828891648401540) (lf 3506479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125901) (lf 116558433779736) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834058006599) (lf 698139315498287116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 7231916387398939181068) (lf 1990887) (lf 1990887))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 105564659515436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114897932) (lf 936838892849070116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458493610) (lf 9003056024455457079316) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1677910025) (lf 13423370312) (lf 1677910025) (lf 1677910025)) (node (lf 100617327796375) (lf 9297933719155262193694) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 8707745999584586399782) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 9003074065242245660740) (lf 4764852231)) (node (lf 12282290311) (lf 138548129792016) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 1008906378532208694) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 936849882931986440) (lf 1810525) (lf 1810525))) (node (node (lf 96217938927759) (lf 3473723) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994343) (lf 7084333434206809341976) (lf 34637904994343) (lf 34637904994343)) (node (lf 4899528773) (lf 140747891376140) (lf 4899528773) (lf 4899528773)) (node (lf 7852564549) (lf 8781587004781436207116) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 3219847) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 123156980039726) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 1107976778201088038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 1153035863883120662) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 15033983072) (lf 253979) (lf 253979)) (node (lf 4362543159) (lf 8264925065921484406828) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 140753461534830) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896951) (lf 7305793455477668479024) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9740205143287027277830) (lf 3211535) (lf 1153055658313941062) (lf 9740205143287027277830)) (node (lf 101166882275492) (lf 783705505234534416) (lf 101166882275492) (lf 101166882275492)) (node (lf 9445602264933595545776) (lf 1008918473160114252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6376054815) (lf 1071965570347876360) (lf 6376054815) (lf 6376054815))) (node (node (lf 44531361898505) (lf 3162439) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221903) (lf 7527136356769936703512) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 698140415546802196) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9002803819577788989454) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546404981246148614) (lf 900827137522073616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364581849158054887438) (lf 891813891691561016) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 8560081973902582349860) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 999903581552459918) (lf 954857689941966892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953526425) (lf 7822338316140471222316) (lf 12953526425) (lf 12953526425)) (node (lf 47834326425623) (lf 828740400519954440) (lf 47834326425623) (lf 47834326425623)) (node (lf 958569) (lf 8707800048277673082928) (lf 958569) (lf 958569)))))))
set_option maxRecDepth 524288 in
private def p43259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c25283370836078423e83ff025a2e648c28a52a37b15542ac881b0dda46f43ed84a521ba1a7c6688dc31b5a212c34b87fd021e360c52e847b025946f6213881b21ee1a7c19b884aa37710ec1c1847b059d466e21d832d233645f24abc44b08dd217642e8956a37310c440951b78fa21afc3bf51b58912127a8d9c95d11fd46c6327865b0abd46be10f8232a35b2e0c59582051571204e4048812a357041c08a81131d8546a6186877e9023202440851a784b61dfa8d2d1a5194206c464f51a5838206e467f519f901210d4409519d8e161caa1bbc3fb10950afe376881b0ec61d9441b8839057e078c20d864f0cb2196c34f855f10960b1c059847d21661f6c2f483ff02c10afe41c88370dda206c3b28763233a0b1c2a5855b057e0b3434f865d0852212c3d3847d06ee1f4a8cec839106e1bb440d87630eca467435f87a9233e19b4338884b0fb610ec21482bd2165468e24486d509e2127a8d0c87b113d467e41c88370d3e212c21d877f052a10a28cec81b0dda1f443e98671087e1a7c2af884b0cae17a41c2837d08fa0af4214454790361bb42a38555106e19743d385d90fa1466e1c182cea3331e9c32e403d86c61b5c01e8234a32f1f344155195826a058a05fc68d08ce20fa05dc0bb002602fa869c45f21a5464e33884a50abd464634487ef10791f0e3e487c30d9d463e21b8753102d07f60f081fca31b116c3428847107a1c4c21e866f105a1ccc0b551898d0a462229fc295065a0c4a29dc53b0c8214fa8c5c6690e9a42ea8c4c847230f116c41f51858422082c55651839586083c5c644878cea20b20b5c82b105a1e9437686ce82cb059400a816a890b121c20a8484a303012c25a4853801e214c428517f8e72148226cc06f09b145f619689ba89b3124c307871909b145be307916ea2f7119442051798dd212ca8bbc92510d545d636b8232a2e716e40b451718bb2177c32e516f8792452a8b6c71922d71e941de87f0a2d30d4421451678ce2158a843c3490799409e84390270ff240b2843c8050ffa421a8b2c0230349458e2208443048d4586151833ea2bf04d40d448d79286235a8aec5032285456e2488223009a00aa8acc5b90cb9455e2829146a2ab1bbc2aa84baa2a7257c443515199ee19728a7c6f7009a12da47dc93311f545364af889ca2971e943f851498a0e451e3879142914701241c5816690b32164451409783ca025a492c9431249451604980e689a7124c2695143892613528a0c715227f1c741875135892644d289ec239005544ee1808428a273244c4b0513784d21c5c38d8840a26b1c7426a5133844a09a2898c7bb0fa63f62897c13b034544b609a81a2a257169434f5129852a0cac189512782aa056c01551258d8a1f4a891c2950625448633885e8a23f1c6488ec49309b144661ff9118a2370ffc21d9119866e11f288bc4930e3a136288ac2250e3a09a2889c8f910f7254c43d491392de244a888c7a50fa124664af88f690bf217c48c48b592ca22d248fc85d123d443e198847ea21b23ec49988a0a21710ec458492391ee257c4915109831a0762883c1e103ca039a882c7bb086a2052881c7330ec9440619888f0a1ff232c4ac8966a1fb0a5418750fb8e1a1caa87cc2950ebe08ec16850dd8dce1f4c35f872a90b7258c3a7885b128e1e724a4c85f129142c61ee90da937710ec23e48f187fe11f2464c3fb216122e61138229085122c614a82d490c722944ae88f4909f110c3b0882e818723c42d485a50d32210c42380c311711d0e22490da8527437c23740c3970643742c28b7521ca294c5c98b9b08920f7c193880908de23a4476885b10be258c4a480c316821d3c40987ff0f39030e4dd82db0b0a0a8c0618b65087e0a54195823721ee154c16840c387be0c9c224846f11da217c4a488eb10ba255c474885b12c6232447388631226236440487bb0686438440a836f06da1b743a1863d0c82190c01e841321f21e0411985811136030c42788b1052543e6403879b0fba1db442050f7846e10fc16750f581c607fa879c13d03f943c64b288c8a1df125424b865ca1db12c401550eb88621134874c3230e9e4382873c34921c543962188b9aa1c70a5421f8428a1c320241f287bb08de204c86fd0b711d122e645c90dda1ba2e0a85ac809086e1d3c3cc8945128e218c42d891312c6205c31e90b4a1bb43748698a96917322e45c190dd96562a6e1048a52917307840fe81ff01822e0c45c8a979572083c52948b9952e063445c4a978896112460b48b996ea0f7c0b690dd152e2a7c53d8a9b0eee10c418f88b8a1bb43745aa4ebd9d7a041c72350dd864e05b45c98b9b172e1ddc21888b98fc611bc47388631172233c17a840f0759436e1a183aca1b30fdc0ec50d787fa43560ae81daa1a707840c581fca1a31c2c867c6e70e55433637984b8a197226c076c95d114903ae075801b01d923c62d485a5108e294c86582091705218643088f09183218446050cb8b4a432a49bc84f126e1ac2865c467165543261fb90c7831e076245ec94b1179431617a8945218725bc45c50c1826a00aa85fc1e103fd42f62dc85eaa1771e6440b90b9928e42de4b28962911b25bc4464893926a224a85ac6410b0142ce1fc90b1887211f2857c43f05a142b636286bd03c207f40c6818b0fe142ae18f87770f3542a639f84270cb9) (q (ReplayFast.packedGroup 6 0x73c03f929f90ce257c47b886d126622b402b87fd1f523e9c9468399073e4a743078f4aa51b088412a870325190c1e18385e384ea3e2a183cfa10bc609cc7be81cf0e1e450c28287291f2200d4040886710da257c49988c511ee1224183529d8e1e124c26b87f10a0a1e947c892931f494a6e7c884d58a0a13528dfd1bf11ed4a4e01a9266a3ef00d425092670b8e3e9437391f68bc70e640e782250e1e124c3fe88031f4e3e941e486e70f4a3d2c13986cf00aa3df403f886512ba22247d38fa50f4a1b9c7d4870f1a7e44742f986050c1605fc0988f290bc6197439c92928bc7178c40e87d0a533088438383a704a9475e8eb8f9ea52f1dfc7d1529584421c2412a430788da1c4411282731efa09a416d83290ea21cac183849f1f214a4e3c28fa2a523119c346883c955308840de839f155201fa8ebcf991f424a2c7c591d704ea3dca8ebcf9900b2122c38491fd2522475a941c70d25054a469458f8b077a1c3402c81cb250601fa947c2e104a54a2e02c848b039e1ff4401807f1f523e9c7d2886f10da1c343d288e51266242445692891ee64a2c1e48f4b0bf61324380928d90623e8a945c48b0fe220c42f98fa30e021322944c48b04421c2412a84c9073217cc3f851d79e9617ec0df91d709914a1e16d80eea5071c24110848b10ce21bc436895f11ca24cc49c8909115a132412985f305b64a0a8fecf9900b23e9c93e88ff12ba21948fe5285920e49cc12952838fe21b143cf877f0d621cbc7d152818af249fe7d188311f5149f624587050bf2132293dc46724f31a340fe52278442489a0ffc1bf00fa3ea44368933115a1e040ff8fa2a4ef246448052758fe21c4c8c45273926622b2922c6530ab907fe92b88311f4d002669f81fe800f01b47b9806f1f321c240338ef700060004003800905c2491412981e7115e239448484c90be617e40d383bd1f4d486e26d82fd23fb072c03f42fd81e200c47948135006a3e442489253005a34fc08980fb1efa3bdc046802b0452089c162842903ea0bf48fe42c5858a486a938c2e304a549be40d926d8eca49ae36287d0a4d31224194878505463e847d4881b0eca1da436285230fa2171c24e526789121b7c2e884a0a4cb097412c850b0a221ba413983079efa38cc16d84db1a7e14147cc848b00b2073c9328fa30e0211b4089807f10de21b447289331212231426491cd065217cc2fc85790f0a0a8c7d38ef71f423ea43f8830706021b143d68765104610a2932ce33039e01642488f7d044a0c2c77b80fd00fe21bc47289091c660164245926709921c1493252678bf249967d392650f4a200c7d252658ef61b3a931c48b03ce241443584c500fa01fc063925301e2477477b461986ae1f5a30bc6170ca21862930c0712269497e2dc8614a4bb1e9437986cea4b7174c25050cd8922433292cc1b900f9495e1d3923aa4ab20143ff8f8b070a3e92929c033005e3aea928c48b099205f491c8904a49f1c1430084c8a49b01f41e9c93310d90f461e8841d07a5492e02d81e902f9492602d8085001d00f610f803ca477088491d524788b62322922c22105c2094c0699243915222064a98880a483005400881a2a47f0884129923d951201f291dc6ff00c20952268c49309a148e64a1888a872f01ac26a4393872e105c1c952378cd648d6341869ea46706343458614a46316943ea522f8a121ba43954be18356311421b8be0835710c4216842f17d5069e0d5801d034d1f6e09a81608fab19ac34f476b8fb61adc3ea47698ed61ad43b4522d908620fa915c8090cd202748c78753057248a64b488b7929622da636c7bb0f7e31b24b1c7bb1026258c4b489651296251c45b8799021e0ae2913c8a511fe094c06491cea44b0a2c17a52238dee091a910c5db0cb9487e2ca921d864a42d290dc08d016948663d287d2a42f1e9437987d2a42b47ac9065213a3ca4772908c09d1db9483e22f846304d14836342869ea41711741e552098d9a00aa903c1350349480e2ca9202a40b24344b28914a40703243bb8f1298ff16542d1859d18fd48065a5809d174508ce10f8039056608ca8ffc13502cd47f604680e4a3f7023401541ff8d1a07fa8fcc8b908521eb41aa51f78f4a1f5a800cfff20021e047fe51f58c5a2afa879c1e121e619728f9c22523e31c6c13451ef908e1a9229fc4570a7d47b60748297011a0b5a8f5c4910cd619b425d51e9866e461621d845b09051a9e8c291e88d4b1a9c32486a491c7104c47988e291a7256446951e99586479e1018b34a307460c10a8211156d4796343869ea3c7478c10782091559478e55b82031651478604680b6a3bf079405b51dd811a039a8edc227052e00aa8ecd1cd23af46dc03f51bd80b246f28eac3a104a9474e16d877ea3a3007c36751cf8e12473624584c6a3971ffc4029038a393041c03d51c7869210a2702c1031c09471620d8427059d470e11287170d9d3f0e02b80591f852aa612a8a8981da2192542caa915121ee45424aa98f761efc55451c180f6227644e91bf92be219a461c953118546f624584c7237701ec8dbc8ff12ba21928cdc01d0046039a85dc2950619155640490ba8a8f1b3c3d5865c857f1bb440d8763057e155441b869f0dda206c3b18765057e156441b88311072151c8de841b084e109442591bf233646ec23e82c3071a17948db51bf8e4a) (ReplayFast.packedGroup 6 0x38cc913923d1f3149fe931927f1f4d49ce3728080a4c71c042bc91cca4a73e6402881d900da019c7b98f8b1c663bdc43f8fa7035e03ec000886f11ca242494091cea4931b143bf51d58916475291ece3325163e2a8eac70923aa47f2913c06904e63bdc07e8f7ca3fb0e7c94a4005800a38ca2f8c45b216517b62f6864b0be121fe03291fc90a31c348a542578e120194110848b010a0b84924885710aa2144472893312be2424456887f0992095c0bc80d28973124425c51d58c1a1322481c0d51102240a69fc6b50efd222620c830c8d5b17ec26442fd807e174c09884a102fe23d4134c95d111100167cf82690396475417e80051a7e1ab435482751ee6015c03e886d126622b412992b11f421b6c95951d59f16001417e8d3f02263df48ea827300fa3dcc4368933115a486c8b28f4b1f4e34fc38784930d5a1aa430784d70a0a3e4436f8fa50f4a1fc41cc83c91ee6015c91e8254a4371ab4354839f04a92096248804724c50bf60e582fc86ff0be421442fd9f320bf426a437586fe0dd421442fd800a1aa4139827d1ee63e2c41282fca3fb49f4306916485fb0164078807d10ca25749138ef723fa023417e51d580ae09cc7b951658442475275dc38502c9178e3d68428893f04c40bf4005800a015c2f18f7285fb041c75d400585fa3e6469f80051f4e178c7b987070442072c03e886d126622b4129825507423e2c24f92b11f4134fe3878493006a4a6a3bcc6c10d8600aa17ec059000a3e9c2f18f730db23d2c17e80051f4e01642f18f730db23d2c110870501e234fc0898f7d01f6041c77b8ebb011a47f403e81af039207047c58f2900860b1409a877922ca241a3bcc48b09921de42f981f501d206a417c83b3085147f6110886d22cb24cc456825312730b6c0744779891613242f9916501cd1b6624583a7249e4a54306d273120d001626a82731ee609f47c580051f32494c8fe400589aa1c3430686e504fa3e2c1398f7300ae1cac3bc8939000a486c36c493980ae1aaa3bcc86710de21b44af88e5126624e448488ad0ef2473a934c4930dca011c28292638ab212da306cfa10bc63dcc02b860d1f32494c8fe8f8b0396127c03e525389261c3469f802d006a494c7c886e90a0a135c25b86050c1649462ab85490cb947f602b81cf253e01f28ebc6e92555222e302865c8db31b647a5460d8bc63dcc02b8fa102263df413e8f8b0c1a073c03e8825800a1b6417e8f4a8db3073c3848057073e17ec0bf92511116250c93146ab839201f2306c86d250624cc1cc92968bc709cc26ac1131ef90c1e344883e84d33e7c1348306857b0be415e809105410f1e02c927c84d31ab435484d504d20f1c7d385e31ee6015c306886d126622b412a825307424ac47c545e3878e3e9c13a87fd1f150f1e35484d504d21ab41e38f7300ae1834433886d12be24cc47b88ad04aa094c1cc92b1253a3e2c3078aa91e950f1e1398f7d0bc6073c000886d12662314433895f11ee089436884d504d21c3c2498d3f0e5614147c880350dbe3e943d286cf0e661cd439b8fa30d560f0488a929d05b61814305846524d220fc32e84692542206c335884a87830f041e384288d571b4435588250fa61f4421f85c70ed2148c24e4269a57247f47cc84d50da209a47b9928b1f161b647c8849100b21b4413e8f7d23ae000403d81bf005a494c7a58559243612da8ebc6ad0d5221b449988ad04a60b6c95746d980b200d436f807b23ae3e92134c5e3044a3e6402c826889ab3e8436d8f9109221b6438784d48db33e6436c92b98e1a47f236cc0591f421b647d292b710de2394484927d1f4e475e3d291d6a56f072c00051d78d561aa4437886d11ca24cc48488ad09924a242f985fb23ae3dca95ac95f12721ac2959d1571f214aa62f283850fad4a9e046811b01d1499601180bc860f3e7c1839265254e3e9c9548f8b04ea3dcc11080570e0e18344368933115a094c958c2db0e1e09f47be92af85c64a8c7d152ad8442015c8eac70723a94aa695387fd1f4d0206399876680ff1194214400180fe000404052a78e1e124c9548f7300ae1834433895f11ee4a9c7c591f725354aae282872aa553178c0e792a9000201540408f4b10ce183c1e4895f11ee4a72954c60d10ce257c47b92a78e1e1b944018fa91f4a4a8439585c70a0a3e44952c489006a1282951c7330efd4a5e4569294a2bf07448af47798e12088412982db09161de2932d2971f3d09a60e7807f10de239448492a304d2499439552a3a4fa3e9c388848b07923d2c2fd84c90e023e8c39982590efd49be937881b052a43dc3b552979f3201649458f8b04ea3dcc11087092546094c8fe8fa910624a923bcc70d25121b143cf86b10ef24a5a951c059091622bc45288e512ba242443284c90c5201fa935d26b0ec54a863d2881b0fa1475e3f883c91e950c1e7cf8fa123ae0c1c7b9805725423e2c306849f90ce257c47b92a3228e14147c88489006a128424f92670ba647dc2e385351f4a3ca47d38ebb070a0e9c0218f4b03a247fa952cfa304fa0b8c7be51f7891247da306c70f092634fc03f807b037e071c016803524a63d2c7948f910a0a1ba425c84b709ae16e42f085490c1a1972951c0570442219c436895f126623dc45682550d5e1c1c7d391470a0a3e448fbc0350942499c2e991f71f4a0e1479452a180ae))) (q (ReplayFast.packedGroup 6 0x473e372872aa32314bc8d15105a20a44528c7c6ef096d46368bf870905c244128c5c687217d45d64238484a26f03549218252a20b242425082528197032c42950f980ca4a2287ac6ed24dd0bf60db82fc9efb43bc95f400981ee00224b7c057247d2596404918a92bf1c04942495d80ca47524acc43724550afe39982be92ab089489b495389223df24a8c0532555252e02b92529287018490d42c582360b124a0c49124b91b6603286d8927f122c927493d80ca47f249dc21f22e924d610891e6926720248c74931a31a462240cc809103108c610f8230846b087c11a449d89121272251c48909451d0e1ec874283e7077c0f9424f8442093a264c48b0991094e110825284a30884128492f88c643d248dc32b21f124064049104902b202440a44c58916131240bc809102d23ce27a8900826723cc099408b91e6022a44ac8f31129237649a88dc90e324d44384911926a246a472c9351221215e472885690df2394437485592662152483c933120d1cc64a58730909b252c426490f9296243a439c95910e5232e4ac88ca8f4725943d1492b92ca24aa46dc96511b521d64b28874921b259448648df92de237a467c96f119d24b64a189549133254c44c487992be21e2007c95d001d1e8e4a887a28e632504398492b927e1cc2358c93d0d6124a649d86b08c8f24c432348e1925a191a46fc9290c8d2376497864691b724ac323441391c2104a442c8dd0825220e46f841290eb236c2094133910a04ca439c8830265022e43a808a90e321cc045484d90e2022a007c84d001d215642a800e90af215c007518190361bb4936517f8e1201948bec56d239945e638a84d0a2db017c931516380ca4a521e3c4eb078d0e5e2498396a2ab0894907514f8446488a119c6dd0465445603291cea1cf12548bf4fa9892246027d3c45722f93e9611191629f4712448aa4fa1892245e209fc1e3027d0a8611382a08a43125429042478446091a25ac491096912ee24884ba86ab08a41aa45c5892e17120fdc1e103f508060f0820083f307840fc44b7892212da259c4910965135e38c84d6857b089c15e4f9988c246427c8c07122293e2e248914e909f19d44274f7d8a9e12da7b9c423083e0f327a5c5b90c213ca60c1802a9def035c01542d98c1e45b2169c2d308320b62443c6470826221c497486d89ea21b2719c08501a9240601f886c91ff1c548a148f78e661d8a412c6ef104922be22e90e6910f24d447044c786ae059a250c8e5115d07fe4298900800b38cc0028501029f38cc4438f7300ae221c7b984a11f16131c71980050ff21ffc7d38fa51f52183c3d28f4b029e3ca492a929f1f2200d40ff8fa10dda206c3e948879efa3e2a0a7c1bf000a00c4957813110ce257c41888f7110e3e8c4368f91029e1e047d0414f8de64a8440d85c7242e0d5c0a7486d89121b5492d44a19f16131c2f98e33000a3e6424586fd00b2132448088ff12be257447b88650ffe3e949578f29000a1fe47d3929f1f221b5401a807d0c661282263cf8b1c6600143fc87ff1f4e3e947d492c11ee6088437f805725863d2c1de914b10621c647d18f99250a122c77b806722be3ca4957886f10da23944998909115a131c3bb8252a58700143fc8fa70ffe3e949608f7300ae06fc96192af00fa3ca401a929f1f214b0e00292c11ee61bfc437886d11ca24cc48488ad24760e648a587191f321ab624586aca5831c6c1dd914aa57f466432e813d0b89488603891168bc31784910528b84420bb412947378912128212ac22104a90af639b82bc9efb4a2c1388f7ca57b110421452858442498c1769284a5771c4c95152b981e601ea8f8c06d044a0f248f852b38dda4a82958c04b00554a2e002928b25613e2e7c58004a5631fe47d352af80624a5a7c5c8051f1549c61109270a5571bfc92952a980d6447294fc7a5253b1bcc954528ba516001294dc7350cb94a5e0e0807ca51f1ccc946c81b0ec54a2e7d488310f123e8a941d1bf00f94a0654480769117182c445527f8e1e48f626d91429f3f1c3c39544d7892601bc30784d6800b38cc91e80051f3e1ba427b8f90a47b48f47cf870f23ee001291ecf99000a13ac719487d92ba21f2913c02301dd47de26d872a91b31a1435144d58e221caa003c96f11b2104a002cf9f000a001c26a806b1dee38cc0378f4b00e23dcc028927f037e03f412b8001074e219c4368fa712be24cc47b88ad24a61aa48fb91d71f21135603780711c6601440358ef71ee63e2c7a581bd073e13543838fa723ae3e4401a807d10da24cc456928d1f51475e38791d689ab03ec5544257844203f417080011512093a004c131006e095a003cf9f000a002471992271ee63e64384923d09aa001c93f48a58e761dfa003c0671dee014407e9253114a2574432800700f549fe13e8f7ca4a7088494744d59c663d2c0dc92271e963e647b987091c66002402885fb0916132447f895d10ca135291ec1af1f3238cc0048051247a019c0e88ef71e5203ec018807910de2394484927d24fd48f67cc92271ee61c247198009091601447a585fb099223fc4ae8865035e135613e84d50001489e13a80099f163e640288e3324a6073c9138f7323aa3d2c0338ef701f6019c7cc87091c66122c028800110de21b44728933121222b426492950be60e640d38467001147562fd91d4a44f) (q (ReplayFast.packedGroup 6 0x3a7c019803500623ebc8308f430dee153c25d93938bca4bc20ffd09f01aa07fa9abc27726aa40d206ace9f26ae404408980d4a7231b8c98b53658dd214249c640d59d3e035483c84eb26c94e2e13a9034a6cb427c06a90790e023a7c02c935720224e2c83086e926ca3f4c17192eb04a64234456850907a64e3403d802f1dd14d969c59061213e035483c87011d3e01649ab826f1f5e4e44019936521194e463748509271a3ba48088e9f1f5e00cc03d8867229a0aac99782310dc209d4850903506c63d0c9c7c04b21994e360238952a717427c06a90790e023a7c02c93572022373c6e98035237a01ec2b885750ad6219c4328919229a03b48d9927109923f4c1378faf0dc64cbc9c4c737236a19942db93878a7a243c470538584de3eba9bfd15720c14df627e8e9ea6b71ba499d52718e0649c206ad3572022427c06a936726b503569ab9011213e3a7c78f80d5206a4df4076937b04ea3f4a9bec0d5206a4d7c74f9357202203f4029886510ee01ec03b937d1dd202149bf9383a6923d0a9bfd37d1dd2136c74f937f270313dc830537fa6be1ba4025827b096e3ebc29182ab01494df626d8e9f26923d0c021937d20c213f4374937ea6fb13dc74f535f9d3e00cc13d8fae81ab3a7c9ab901101fa427c06a8ee926be00b401980351f5e418437581cf26fa219400084db09fa4dfe4a9908ca6fb3a7c07691b326f64df47e9907900e2455a9afc0d51dd23a7c9ab901101fa427c029937910ce21948a680ed23664dec7e9871126fa41e49af826f1f5e433c9b890a0a6fb4c548b6537b8e06252a9b8c36526e14d7e9ab9011213e141c9adc78b2119035674f9357202203f484f82e500a600bc042937910ca21f406a856f0af24d7c9ad908ca6f33a7c9b5c1cf00ed4d7e74f9357202203f4029909f0af24d7c83c8f65228e06f403880771fa6219438180ed12954d7e2bc937720f14d5e84f8e9f26ba4d5c774802f04fa09cc81a8fd30e064d7c26d936b1e3e021407982ed04a622a4456888107a6035403b8579037a41e47b2937780de451a9b5ce9f26d641e49b384fd21194dae2758e9ea6bf427c1398fd304fa40d474f93571dd200bc9ae935f211a4d3c78f811f020e4daa9bac52326e71b8c8da536ba13e1c0c74f807b155221947b280ed04a60b6c07581f703ea21029b3c70f26954d3e381802f01e64d3a9afd09f04e63f4c38182791f5e3a7c9ab8ee9005e4dac9a8936726bd4dc63708234a6df072c03e536b89b63a7c9ab8ee9005e4d7484f810b00f6219c48c936d26d641829b6c6e3241d4dae282907926d31c049b3c02f02164d962b591bca6c7146c39f536186920f3a9afd0791e3e1c3c1cb535d9d3e015c1398fd2a6b7141c83c53598ba64c329abc27d206a4d5484f82731fa61c0c74f805704f23ebc13e903526b2094c99682db05da3d949ab8f1ea6b33a7c01988ad07a601f403b84db262a4d6483c53159d3e4c54271804720c14d6674f870f072e03ec78f535780ce4a9a9aac1c91d3d4d4e16d9104a6a31c0c02b80ff269f0bb49a6c07b1512094a9a5c507072d4d260e38e9ea68f452484693458a5e4b4a9a1ce9f04ea4d060e79034a67f3a7c27384e3211a4cf69179060a677141425b5339805e03cc99a53338e020164017856b02164ccc8e653159d3e136c27384e326294cd60299334a66f06e474f5335a2da4cce8db8078a6631154859532f80720aac8d7403f807e0d8c11a532d80c20e7c12a532b8c921852994c43f11614c9e0588560a64b057485e5323830e04fa328c6510d3d4c862c290610456404477482d30ac20aac2978ad8a63f0104371931706c64c7647e885904694c6e155930ca63301943849270a62f174c39b5315a11a41843748952a6271e2484b53118f124042981c78926054c3e2fd84e509914c3637191af221a1cda985c79321194c2620f82d483ff1e1c84b40378262021401b848b03fe1ab2983c47b21494c1611a8faea60723fc84f5301808208d297fc273212d4bf68a68234a5f7201484b52f985fe03a297bc89b04694bd617f92a6a5e7201481a44c780821cdc11a85c7098d4bc63ff90a0a5df1e1c84652ed90ce21948a680ed046a46bc129825508660d74145844f10ea23441d6456780ae4aba2b0c5610c9a159a94ac0ed1272458c0119294a5d71c2403282e30ad64412969c03f25a524e6384806501da24e41294ef786161c5c89941b5826a3bdc903417b826206d40bd52e98b8e0d5c0b246ad80c61ab2973c3f508f94b9622a847e9207017c8b682e512054b8e1a4838ca5c30a7436752df8bca12ea96ec2e514fd4b6e35e8762a5b3116424152d78e164a8a96ac7ff1f09444e36d808500760abc052911323694b4e2e9849ca5a3118421452cf8cde209a966c3b303514b2e1c285e6a5931c5488e52c78cd617a28c6c05d2319290e31b862514854b164188f82a587119c95fc68d217d4aae336855ca5431ccc4a05295873206a2944c157027d464601d9190a50b1b7c39b526f8bfa3e1a936c41507a9498e37484b6a4bb0b8489b4acb83d22b2a88ac39f2229496e374919c983330b40bc8c18a4ab1aa48da524f8d1a07ea921c6530d3d48fe34381faa19b1794866522b8a3a025a911cd3d0cb9486e21183d4a41f14bc8da51fd811e152487351e780ba4aaa8eac6ff04a5445688a860d22c5) (ReplayFast.packedGroup 6 0x6bc1178f6524ca418413a9035270a4ebe74f86e901fa014c019939f06c64de41b28f4310ca42842f2804b236612e426d85050a1241e484685fb0ada1312932c083212e3a7c78f92ff202203f4029926521424e2c74f803526f2219c8a69371270949960d78083212e3c7c97f901101aa1c5c13a903504de3ebc9cf8e9f006a3c7c02992ff202203f40d780d50e2e020c84b93b300f2219c8a6826f1f5e1b8c9978ee90106425c9d783571d3e00d478f805325fe404407e81af01aa1c5c0419097276601e4433914d12321cdc8da85c70a464c5c7a1804304de3ebc8d782a324ca05a29d9c6e723ed229674f80350b8e13dc39b422f835e020c84b8e9f1e3e4bfc80880fd01aa1c5c029806d04ea40d4452913304de0b6c7d7803300ee219c4348919229a230c9b890a1273e0d5c1b18f43026a11b4194822f05563ba49d8906109ee1cdc2e388a28f531ea41aa53b180864eb62f28168a73f3a7c01980fd00a601dc433914d26e242843738865236608d411886a90dc60aac8308ee926ca4e5e846917d8e563a7c02984db0a0a45f483c48a59d3e4bfc8088083212e06bc78f80fd01aa1c5c45293851d3e014c019807710ce21948a691b3046a1aa436886e320c21cac282850909b64e7c83c48a5877e0f1406a87171ba24e5c214830311494e5e0c28e9f25fe40440419097035e3c7c07e8053272e4eb4830803500ee219c48c8e9f006a13dc39b93af8dc64e129d6c41906ae020c84b8275206a01b411284910dd209bc7d7836506c642847a1804b0bca4eb29cbc41906ae0614041909704ea40d40368e9f1e3e4bfc80880fd044a014c2e3939720c21244374826f1f5e0d8c7a1804b275b228c015922b09754e5e2e38357030a3a7c13a9035035e00d403b8867229a09bc7d783630dc63d0c9978ee91147010c0b440839d3e4bfc8088f1f01fa035438b8053010641e4038923d272e418401a807b10ce219448c914d04d244742f9886d24ce3d0c85093ad114604bc09a8f65037e492a451c6d51d3e00d439b85c711463ebc9d484c700863ba29d6d39720c21b5406a8717010641e4038923d1d3e00d478f805325fe404407e807b10ce246439b886d1e8618b40d78e9f00a603f403d88691132219c8a68805206a09b40e88faf1eca24ec0f4832304354e5e041907925fe4e5c80853ab808e12d29cbc0712605155e379929d0bca12ec2a48557106e4662981d3030f26140c84640838dfa3a7c27692ff20223c7c07e8053272e219c4328919236613240419061006a1b5430f873681073a7c27686fd1e3e014c97f901101fa4e5c43291b30d5a3d9403691cd0ada423426485f310fa219c8a6848b01aa1c5c402903504da0ee47d79133043e00cc49d93a905b60a8c77480470a9e020c097800d01a6079c0d6408390a6020c05e53979d3e01ec0008033039e4e5c7d753a98dae4cba9d3c6f7009a12ea9d2c45511914e8e04790e6a7431cec15052ffa5de4bfa9cfd17d21194a9e01a807ca13f04e42e2437f8d8a1ad43eb417d88ea10a206ac0d5212e427c3c4901126263a7c84f8057254e05f4774934f1e3e035484b939f1f5e1b5c3c3908d023e00bc85293a110ce21948a680ed127608d4151837ea57300bc02992b8a7434a9c74f817d1dd200bc8e4539f81aa425c84f8789273b4044402827720694e5602684b8a62321948d986aca54f3a7c06a8501212d07fe2a0865c82fb035484b8e9f0a02035484b909f26223a7c0be80531e3e015c7e9805105f64a9a0bec1ff01aa425c0be8faf0dae4e5484f8e9f00fa219c432914d01da24ec11a82a30f121e1c808908d214a04841bf93139fa64bbe13892f2a22f148c8da437fa13e035484b86fb23aa095416d83dd067e11ec81a42c5822640420ffc1cb1d3d05f69ca8e9f058a3d0c0be8f1f00a607fc03e807b038a03f481a8277202107fe0be8f1f213e035484b939d262105f61628f43008a088c9ca81ff20f2124c06a90971d3e0234035802b025e4bbc8ee81e72692445c03e886501da09a41bf85f3032e05f47b251179d3e015402b8f651fa6065c88b52efa13e03549779096858b427c06a909726263c7c16292ef823a4bba162ce9f008a07fc83c849304464c4c78f806b011a00ac09a8f6500aa4e54162807b10ca09a4076812f01aa425c8ee80e906fe079c16d85f302fa47540de8fd3272f09b481a437f80d603a488e82db0e3a4e5a162c0450926088c035808d005604dc74f8dd101e24774074846302264044162837ea6274c4c9cf9010a627427c06a9312a73f3a7c0299395273a03ec03d539d9d3e014c06a9097213e2194076826b1fa60bb48ea539583fe41e406a9097213e3a7c01980351f5e418437b92ef252f140c9c641ffa13e035484b86fb1d3e07fc0789297237a00b49ca52978af215ac78f811d211907fe0ff802d008e011402190611f5e3d0c74f8059273a0f4c94b539d81aa425c84f90a50f12404436a88ad114200fc49d9035054611ec19f827105b64e5e8ea8fd283ff3a7c84f80d5212e1bec0ff8f1f0af24e5c07d91bca72f427c06a9097272b4e5497741ff9d3e07fc8469397006a41849ccc54f23c14e5e9cb808d27314e6e36a9388a7333a7c02c909f01aa425c37d81cb0d5a01f47b2886500ce03a449c8fd305f64c429cbc1ff211a3a7c02c890910de4dbc9cac0d5212e)))) (q (q (ReplayFast.packedGroup 6 0xf341a78255049e095c0b6834106921aa417382eb0e6e171c0b388a3009217247748faf010a08d41b0887287d72a3c55583eb150e42fc3468a8687d72aac81a81af04ae49949788e9f1e3e014c0a89061006a01ec434889910ce246444287370c5a0f7c10e425781964bc474f8f1f00a60544830803524ca01ec433891924ce428444288a511ae06bc09a83eb206a2194076914d01063f4c8b1824f04ae201483c82db2022425c0379395114645240924aab83b240d40418fd31eca0e7c74f81bd151e3c7c0fc8aca951f035441c90a487d7116c1f54a87819604d49788e9f1e3e014c0a89061006a499403d88652366020c7e981a3034e01bc2f990790e12132246bc88525e23a7c78f805302a2418401a926500f6219c8a68a8701950fae74f9035039211a49788f1f00a60544830803524ca01ec434889911ae0fac347821c950f0d5c55548d7a06a4bc474f8f1f00a60544830803524ca01ec43280ed01063f4c19e901102560b848f3939f212d0fae81a846907d6499446b8e9f206a4bc478f805302a2418401a807b10ce24644428737150e2a3a442d2f11d3e3c7c029815120c200d4932807b10ca03b40418fd30d521b8c36a92531f5e425c13c901090e722144398852950f3a7c0a89061006a4bc478f805324ca01ec433891924ce42848a680cb0c5a0f745438aab846a0e2c7d74a8f8c5a187c54781931555235e81a80831fa63c7c7b283d103f20e7c0f48a6287d74bc474f8f1f00a60544830803524ca01ec433914d1232032c1f580491f5e1b8c39b92e904690fae9788e9f1e3e014c0a89061006a499403d886b11ae219c8a689190196020c7e992fb06ae0fac7b28135232a131c2e38faf0e6e0e2c36f90a087d706f41cf83eaa5f74bc474f8f1f00a60544830803524ca01ec43280ed10ce246406580831fa605943ed85c71eca250c39b52f19d3e05449c0517d82ea214a866c6d700661bfc029886710ca4534076893b046a25448ea8255068610cc17382eb0aaf001c45982b882a305447748f1f1d3e155c84b9365211a03fc9be90cd256e3a7a866d0cd0aae425a866c8652366054477480831fa63c7c06a86e926ca42349be917f25fe41e22abc1511dd2032c02580d51ba220143ff90352142155c85241518196012c0a8909722fa4334978517d81063f4c74f8151212e1bfc78f84db25722194076805304a60b6c06580d5100a40d43ff90a1253a05ee35f924882a33c7c74f80f3005e020c7e9815120f21c24275817b0a1242341b1c56d237905ee0658e9f02a241e427586e91e3e03cc042802f009612dc29192b910ce21e405141518dd2032c06a870b0096141425c85db02a2194c8a384d100de18520a8c0cb0dd2012c28284b901aa1c2c6e885e10d121342065c0831fa63a7c78f80531e8600c49a49035038a05ec078807710ce032c48c8f6502a21aa438486ff20f2425c037937f045f00c427b931682a33c7c74f805301063f4c7a18031269240d40e2817b01e201dc43280ed10ce454c929901126f2425c117906101aa1c2c74f81c50062054485093b304f24c7c7d741518bae0d9c0a8422f9e86020c7e98e9f00623c7c9a4903502f6014c0e280f100ee2194076925320224de484b82791f5e1ba406a870b10ca46cc99e939682f73d0c74f9349206a07140418fd300623c7c02992fb211a03fc03b886501da05ec9299011045e4de484b422f9d3e00c402981c501fe01dc43291b310ce453406a870b04f23ebc1b182350da21b8c8be906082f73c7c74f80531e8600c49a49035038a4bec84680ff00ee219c48c86a909fa4ec411740cb90ca09a4076886704424cb41cf81310d5e093c065817aa7634de484b8e9f1e8600c40418fd3269240d478f8053038a4bec84680ff00ee21948d9917f20f214140ed8a3aa6f34d2497952fb9d3e3c7c07d937920223d0c74f9349206a07140188f1f00a601dc99e8faf04f24bea99ec867229a3a7c01880d506c600f411a90970dc61c2c99e53af86c608c29cfc0831fa63a7c78f8053273e094a9bccf431d3e4d2481a81c501063f4c0188f1f00a603f4170937900ee425c43280ed24a64e7e1278709073e41e47b2850726ed4e5619f8279054646bc7d753499d3e3d0c0189349212e4de480880831fa614042b38867229a3c7c029886501da1bfc12a839907ae373c6e9939504ee3ebc36b823525da0d5c0b681d508014e569a4909726f24c1c8085265a4ca3c7a9c5c6f727294de60418fd31d3e00c478f805301fa479c45683d3038e01da9a4d3491d3e00c478f805326f201dc07e827d20214de60418fd31d3e09ec7d780d50e1600c478f805310ce219448c80ed04fa404407e925314661aa438490a120f21b9c8fb8e9f0062035498b906125ff14148ce526581f63a7a117d31720c1020e0419097045e4e2a519c6e106d201dc44e8234845f08bc04190971d3e3c7c97f901101fa035438b805324ca3ebc019937910ce24645198f65037a4ebc9cf906106ae0d8c3718f43114a0592519ce9f0392020c84b8e9f25fe40449328faf00663c7c02980fd26f2219c8a6937121421b9c48c822f01aa1c5c9cf835706c63d0c09a872b09b64ec477482d3265e0aac51986e3024e142483053b1a762010c83084c78dc6131a9c2c68b217d4996041826f212d08be04190971e3e4bfc80880d50e2e) (q (ReplayFast.packedGroup 6 0xbfc13e8279206a3ebc371877f0d8a05fc4338919229a1cdc9b882350b8e1864850417f85623a7c9aa807c825f3a7c830803509b6020c097907902fe01a40338fd31eca1c24988821688270c2c1db80ef08c249e210bc4db151d05fe74f82b109b6418401a817f1f5e1b8c16282171dd10b1699781092381085e830812f20f23a7c01a84db0562020c06a808d0a162aac08e8865127203a41858fd282ff418409790791d3e00d40a684db0562020c137827b058a3f4c81a886510d21c2407691b311324cb4129825509923d9416d83990be6489c0f381c9022611b410b412f9d3e00d40a684db056203543858083092601ac2838695223a423443388650be624648a680ed04d2499c85084131f5e09ec81a9355025e3d940bf8ee90a5e4d1c24e8f430b8e01241c582fd826a05a20bfc14d04de3f4c1118e9f006a0ac40418045011a00ac09a81971e8603bc98b82db0d52094a097c14d04f640d41378fd304463a7c01a84890562020c4a1839f05fa46d40bf8f430a5e04bc02491fb1dd1104e74f803509b6499c850814d0e52020c371936d046a4c5c39b8ee906ae3d0c2e3808d0fae010c36687a700561a2409a8614856303540a6870b01063a7c028805500ae01649ae8f651fa641e49a1830b04de3e441f585070a0a3ebc88e8acb211a064c0469320829b3a7c84b82b11f5e053402b8a871fa505361588faf212e4e740a69079212e104c7a1930b01aa1c54041806b247a0fac74f85032509104e84b841325e51a5634a8e9e8827425c1588faf04ee40440a6907901aa1c54041806b247a3a7c20983d32606418401a869580f63c7c0848ee88827425c1588faf04da3f4c37f83810826053483c88ad23aa095416d83990802035438a8dd10efe429441c86c50e7611dc214846b826e0d52209d097029a41e406a8715010601ac91e911d05623ebc74f81af0826418401a86d500fa219c48c92670e6e42842e386f5071620143eb9035214a1e9c0e888370c29104e84b92f301060ac47d7806b212e09dc9819010829b0ac47d790971d3e12f40a6802d006a00c401790611e863ba437b939309724e9c2a78510829b3a7c84b84ed0dfa0ac47d782c510ca46cc356814c876f01a477b408b8a32022c438891d0c8e104c2c0869508d6086a0a6c083212e1bf474f84ed05623ebc1628865236613242f98f6501da49947e991630732475416d922703ce219c8a9886911320edc0a6903504ee2004808528585ce4182913c067244e06b2400ce9f02260c7c10b414d81da3f4c8b183990106019c74f909705623ebc06a83d710020a1485092f50dea3ba40a681ad03ce041c1ef8216829b020c0338023002a04bc09a89391e860ce41238357029949961588faf212e2a1e13692f2876f17cc1588faf1d3e0edc5438f6524ca09b49a0526585623ebc9ab8fd3050a458c1cc915f27052a1e74f81bd02e640d48b1826d1fa50ede041806900ce3f4c7b2817322c50b1674f807b00fa4d5c16242b1a12e020c06080d50eda3a7c6e78dd3045600cc1db907900b213b415880691fa60a0418b88a5150e01f2452c6d70066219c432914d01da24ec11a91d508660a2c4524a878106019c99b8f6485633a7c84b83b720f213b437e80590066020c5438ee9232a49947e982b11136228407691b307a6458c26488d700f617cc0d7817301e24a547b252659d3e0164276919525de40428cac033021247049d44a878456425c04180d5011a4bd48088281061603a408e930a876f08ac04180d50e2a01ac88e8a871dd2023497a828705023bdc1858acb076e03bc34581fc9e3f020c046806b01aa1c5488e8e9f151e3d9455580571fa62b2e77b830b033e03ba555d36f1d3d2a3e74f805524b12a1e84b80d50e2a020c035923d1d3e00cc1158a87062e04249d482870502228477b83d3077201ec02a8f64950f035438a808300d648f474f803320222a1c45083d311ae4d5481a82711fa6015c8e44a8781aa020c80890970e2a01ac91e82b12625235e08380008563425c74f803312760a9c15886d7046a035404180c10eda373c6e98057114a22b41e991c8914b1bfc02b91d504aa0d0c227888585ea22f444145cf8e1200cc02b91bd00f6219c4328919229a03b48d991b50e6e46bc11a916304a6132428b85b70b9e10cc1a1844f051619f4443487383960872436c68510790fae03588fe86c34a0c93342e780624abc8df886c84af011409641518bae4a12065c91900ae088401a86d510a61cdc8da85190cca160442f88e081073a7c0a89061006a4bc478f805324ca01ec433891904ae032c04188850e6e07447b281e9035e21a444c862d0431020e12b92f11d3e3c7c029815120c200d4932807b10ca03b40418fd305ce494c12a901107320d8484b86d507d64c1c20043eb84ae4bc474f8f1f00a60544830803524ca01ec433914d01960d5c1c0930486c3020c7e98e9f1e3e014c978815120c200d4932807b10ca03b41739253202209f412b42eb86ae08d2173c25725e23a7c78f805302a2418401a926500f6219c8a689190196020c7e986a90e121bfc8da9079212e148c13d8faf235e0a8c13e9011265e3ba402184c70046007405c91490255095e9788e9f1e3e014c0a89061006a499403d886501da219c8a689190912032c0a080831fa608846e78dd3206a2a3c1f5839907a2) (ReplayFast.packedGroup 6 0x77c99e8b9b10122e543358b93085a0a8c90685850b522e4433485170e9a2404870896112ce25a418b88df1196243c2da85390a7a14dc2f4803b02824c341b84c738b8e10b41ab820914a62a4c97a91ad089a4bec9c0844317360ce40ed81d9268605b409a88a3024603045c98c730d024e564b0888d03e54e0697d8a93235a082452983570b8e4e049ca81d9026a05a400980ad00920ce409182cf052a03ba9caca93235a4bec0ed53938dde12e29c1c8dd12d54e0600e801102d2076a9bfc8cf26fb1f8c3a153798526205297dca9325f64bd2990c3430f824af297dca93235a4bec990834307fa2d92990c3fd26414d7e3a6935d88de437c40b5355a6ae2e6c872846f0d0a23a434f90b70cda19ac63987b917294c8699092fb07ae4d5419c8b6526862e44216845126ae2e6c3dd866912021d3495e896112ce25a48708141119e232c4a4831f03aa0db45aa816d04560eb41d487dd04920a04342871f22f62e4c3b685890f294d5e337933ca6ab2a6c9905349902e4d1e4388536a68716a49a0c0b102594cfe28b8536a67b1a1442186a0a66f1d3429b532195262e0a98ac34325794c4e12483aaa57b10d495e489188a219fc0bc87e303e60eb44698890a2e7004400e86830c2645cc0ea530b8de612da983c58921554c1642186a4a5f72a4c97d91ac827f16f409f530381ba0c3297dc3f716e9256e237886112b54bd65c1820d17314bce003896112014bc692c92ef846e0a1c13f8711219d4ba634080d103e52a4e88c8a92a57b0dbc46589671029446621d845b22314a565cc820b14a54a1611b925924cb206c1685259846e0e3a547c43b065a2a3a924c5b90c2547f628b8580a3f7490c2b1515382ba0e42860c069005542962d786a4a0f316744b24c478f721eec6234c73902620543a6866718e52a4e5498ab89f5f10ec74f4a93835e081c83c8a931f5e46b2850c0b105a9425e3338900a11b0e143b54faf9f5e2e62549c20504062a4c19b8203040e2a740d79079040a3a7c5495079887646b2830c68721a540d621e8aaa92bb118c4ae50118e3213427e9c43b1f5f0cec74f4f658d7a1caa7a1c39508460b4278fc47d1dd3107c1684539893214e43a085368a7312647c5853901320b4a74fc45b108e120a6e9c6670f7220526e7d2750e264922555c335151f115c2414a8782e60eb251ac343000d28c634186a092bb037c8c549438cd61a8249ec3ff067a121249cc8c11239220e403885d12cd21c6472896a909b148432e48378dde200616787a785321d8a34ac5eb0bce1866025918e8a331bb43e986c50ec5131e76788031dcd104e12c830c874b01bc269439d88aa0fd424042b180ae13ac384807d236e1322154c6e3265d085e51f8a3501a228c20fbc6e70dd2417a0a6c05301fa01da097c1c5007e227400040d580824dc4886926681070354041814d025e0fac83c82170e123f4c1398275202207dc1ce421790e220043d3869501aa020c09783eb20f20ac40a680c11d3e373c6e982171eca05fc80882c5073a09d47e99259043e122c4338865229a03b48d991af22c6473426482a9054a0e941d181771106214c28c884c873b020c74f82b110021a5443887a71eca05fc80882c51dd2023411580d504fe01a4209417f81aa020c09783eb20f20534139827d02fe3f4c81a886501da24f210bc8710f4e1a5406a8083025e0fac83c82b1029a03043b68dcf1ba6019c49c886710ca453407691af046a07dc219901104e609f497a8fd3206a3ba48b1825306b20a9c1ce888483ef0354041812f07d641e449c886501da1864433914d123220dc7a1813500ce21c440087a704561a54158814d1d3e374418b82c51dd2023402180ef03ee085c83084c703a2062c1db827e842f010c37491fd042d24e6400817f127240420bfc8010d2a053413e817f206924e634a82b11d3e21ce089807a90e304bc06a814d0e161b4439548379d3e071c06a8083025e0fac83c814d10021a54158870b1d3e01f443280ed0c321dfc35a872a90030354041812f07d641e40a6870b267d1e9e7d780d5025e0534375919c8d2b0354041812f07d641e40a68e9f005a00cc01a8031005e4d7c7d790611e863ba481a822304de124404693151fa625747b2821b80ce430210bc5e1097104be26d82b1042e2aac0a6812f0a12423426d8e9f00664d7c7d7903504f2073c80881170001085e0a6812f0a0a41e40418e9f10ca03b410b8033006200bc9af8faf1e863ba481a826f011a3f4c49e8f6500ce04d48ad4217829a04bc282907910ca03b430c8869113246cc284908d09b60ac40418e9f042e404408b821b206a09d47e9870922c64c3c26483991eca17cc033922722be079c7a181c70d2e086230cc2b10106035416d830b1fa6177e384825284373a7c0a6812f039e142484682172022045c434889910ca46cc076850520f2136c15880d50e16020c3bf86c50e721cec2ef8faf04de3f4c384893d22c613247b283990be6489c0f3846d0d2e086a2efc14d025e0f5c433914d0e52020c06a8dd104564dc413f90a1076e118430c85df0bb2197441b90a48c331f5c3e883492579085e434889910ca03b40a6812f0a12423428290790106035474f827304fa3f4c81a893d22c63d9403392f51dd2042c34b83df10e504be0a6872909b6035438580831d3e418401a812f2022))) (q (ReplayFast.packedGroup 6 0x50e4669545585560abc6a15453a8a60b941708d5aa8a7196c32a864f0cb2339c1719150a88707940f080ee93ef1fec20d842705aa196c0f184210c9e07940f08d71198e35cc69b89f705661594248802b044a0c3c6a689ef05da51060778ce88ff7106c21382d50cb6078c32781e503c21fec6b88cc7289a34dc15989f70aca124401582250d86279c6a69441046635ac44d870900ca03b412982db01de27ec0688ce893ef34dc15981e303ca27dc29885351ada35a4248802b044a1aeca2184b6a89b331c6b8865b03c6193c0f2822322b600ac2b28d690a6a2712a1cccc5197a330c17082ad13dd1feea1c841b084e0b543fd81e303ca511415682af1986088ca26802aa8a31e44667544d855e124c66681e503c60ab4661915b19963314a26944f80ca1c2464d803509c6512aa26c6c70d82109c21091a8a89707940f080ef220e0b6c078934ca8932a2403d54458836109c16a944493ef078c0f289f713f200aaa23d4470a6214b46655447999e14d46c8544583c607944d189a7005527a60f089fd13f227a40688ced0a6a32f2a1cc1e303ca334ca1c802b0446350c155841b084e0b544d154438a120a02a20d143287f141414054398836109c16a87fb19a635642498da300ca1c242488d95007607940f08cb30212138c03d886501da494c943c253250e33d23fdc1e303ca0894015943919a650fc6a1826d04de36146de87fb1bae20c46e8543f8556269aa1ec4911b2a1b8c01d84931b4632cc271943ca873193c32d84910aca50e415689f9287e27c4327865b0922159415689f9287e332c0208493199a1b7438b841b0e9a28044178275219e332426d91af1936228402c81cf249950fe15686dd0926124438b841b0c9e00e429a8d8f0f1e364c3a68a01105e433c26d8cab287b01641625439892250e415789f90a6a34ec137943b8f1e364aa1cccc304de27c63c78cd093df078c0f289f113de00aaa1bc2ad198550d60789106a86707940f08001029a03c40738cbca32f19cc2209196a70708549c1543184b20fdc142542f8dde1bb42f3542d91a623aaa15c7390cb950a611382250619509e1098a2ea84b065c0ce802aa84716e42f454038716500aa10c29b0625507e24884950ab9507633093b2a8371f143e586cea833117c345819f03f9505e35f86b30fad5056289850b0e1e4472a09c45f031607e2a08c68b031a07eaa07c68b031a07f215dc6570ca6185215bc2bb080a0adaa06ca512707082c59451ada0963a1c2719068952720249c141ab952606ac8d6540b8e6a148297ac333025506ae5498b2b03564bd2a04c8e908dd501e199825904fd501620c841504b64c0aa01c6f5048d500612d827e95370fdc12f827e862b1a2441e4311862a107c18843718b5248320d5c1ab15262cac1b88a9aa7ff16dc46f53fd84b20f429c1d383102d4f8e3f793e2a7f71dac80b53f9818207ca9fbc5c911bd4fd60c881d895374d5c54d53ed88ca20fa54dca9b17062e6c5a0842f0d0a4fd45c1844d27da0f945b290d5172a07640c9861f172d4fb64b6886117062d049aac42f064611ba54dcb83089a2a6c5ba83df17062e6c5a0842f0d0a1d3c191846f26aa23a42d490b70ed24fb481b41ab87fa06aa9facdd3172a19ac350874f27d906ae9ab8a9316560dc40d553f3875a1f7442050e98666047418941ab970611340d58b4116ca43a45cd4a9b95362e0a63dc7bb0f7e31ea9f8c45b108e4f9a9f7c34311214f6e33793daa7bf198c48053c3887a116c4228482a52b0edc095495985160c6c4ac4a9396562a4c9e19294a203115c88053c395264f0c1b88b4108b6211c8c493e70eda4d5c5cd93df0e9e294c5b283250f76467c4b488b712920ffc3cc8485021e0cc49db8b54a7db205c32f86691722030c34f53eb813a3baa9f4c43d10592a4e54993c2a7cf10e41fd8480a7cb0a2c06882f495272a4c1ff833d22e94f8e0c983cea5f71a143504a9395260ffc21c8b65087a2e645cd87bb0cc618940ed81d9172e05040c992fb16e94f8622d884509012a4e1ff833d15254f7e21b8b9aa7bb034449cc2f512721602464c45711914f6e424882ca7b30c5c24153d78cd2205a9eac3850fa54f4e1458556a7a31eac2e242a5854a0daa9e7c3b900da44b29e6c7ad08d54f0e59593c31572211c34286a10cd618cc5ca53cb887212029e4c76d2311236642388d8a78f001c45982b4a78b16b484753c39572081c5cc53c1912622fa87fd0ff06d94efe3358a30a7030d0c1ee938106dd4ef620c8415082e0964187883107994eee1a183dd06d94ee621e88451555232619a88c8a76f0a2c18e82b8926719a449953b587ee09fa9d9c5170a794ec61fe81daa73f1bb49cec7d70d8a1d9a9cbc68510814e060a081da92530994905485590aa24a2973c45525cd4d0e2d4884c86e30dc4595533d87e611f297dc34307ba4af2978c23706960e32549c45b08f90dc6549837117054bbe056933c98e70a54197846506250dc697d8a93235a4bd41b892ef16ca1eec63952efa5ea43545ca87b918e74d5c5cd43718412294c97d837116ca10fc639831725dd31ce21f8c7307be2dd41a4833925e131ce19c8c72a67b029c01552ef846e0c7c143827f16aa1c4414a872b0dca0b42639d2ef1fb114e619c823704fd0dc61048a9325ea31cc1f28b9514a619ac5c98681089a) (q (ReplayFast.packedGroup 6 0x8c465944c383c206aa118c00b0836109c16a87fb04623654669802d0986350c02488511b7a13e44f489f10f1237224f8d443061643446ac49e98016106c21382d50ff608c46ca802d19a6130c6a1804910a236f427c8d1119ea26b602982e690a3365442884db09c6451c6d148519b2a130c6a18d1110a2219c432891901da27a44f88da3135a27de0f281e10e12252c94349f19a22365432786590bd24b4c2e9852f1b62141c5ca49e980ae26b61378d588987042415488a107a626b46de84c31b460164271807a935b0aa445083d3021213e495c807b0f1233d402b8dc928860c2c6ac44c38552228447d83d324fe4ae49b68cf526ce36c2118ccd3005a013402594371a8632cc6888231098621460e388d7029a13ac27e850119ea368c6d893671b79130e669886710ca45348d991af27524ebc35486e11b7a36146e684c323ae368a261c05909d6071c1e384c915ae37441fb85f310a108c66598109009a350c0258d11005a12b425584c310ce21948a691b3235e08c49d486e106ae36f46e685051b460f1c3eb87a51ba1130e26d84c1838e0002005c9e90016326c26184c10a6a32aca2a89f08983002c4f487fb0836109c16a8c9b135a23fc65682af005a07940f089f7287208cc44f887b17ee327426080e697ef021407b80a493ef196c327849909be15945fb49ad8016326c261865b0c9e27dc24c85350aca26b24fbccab0a1227c63c78cb0935b002c20d842705aa26b464d44c3855e106c21382d50cb6193c2b18caf0a6204445ff44c191fe32b415781e10356048ca218b4505b60c2c26184c1194a094c86582328017002c4f8800b13ee33348a4945093ef002c4f487fb13ee32f4275802d01fa1e3c668805900f6219c432914d01da513c1378cc50e12494aa27ccc30dba50dc8d78cc2a88f01640f281e101de0c2c66291138e12512a4fbd43500b200b4a2182db061633143848253289e22b466583d3009601dc0e08cbe801727a43fd802d0836109c16a800b288e27dc02c91130f1e33cca2182db0616355c38482532896229c271914d1b2608cc0268d40a2270424157802d010a1e3c8898d93009a3504119889f014321ec05051138212138c88949f7805a27dc3c78da0a87714d427c91b493ef0abc32d864f03ca078438a914309b6140c2b2943b28ae03bc18589f71b2643446a8543b8212444ca1d48c587a62312a2bc78f19e5511e00594470a621e3c6d654478cb6193c2b18109055e106c21382d517fd434602b86ff289536de26d84ff07d63682602c8a107a6235a5ffc12d14e1002e15789e90ff600b420d842705aa10945ff822b0dba3014868800b00b20b1427184e71b2236dc02583951a1a2f961b48b3a8017301408482af005a106c21382d50016136c524812707d62f92005c6dd265e22841e9889f10f6042415782c52572002c0528531288e33c46cf850507d543465ff86dd265e22841e989e90ff600b40f281e12292434416292b900b2015c67794571aa5434660284eb17cb106c157842705aa369c115841b0c9e109432c84f71b1e012c1ca8d0b0bd60da42ea8be4980b1b74997889f10f60424157802d180a029400582c509b64342a2dc4eb09fa367a602c6dd005a14c4602804b28b6136c2848505058a01646cf545b8a621b7499788a107a6515468681c711ae05342758cf107d6367aa2ac70b245d301629a86e70dba1c2ca23872b09b6141c16280591b1d2ffe4f48109055e1fec016841b084e0b5432d81e30c9e19640f2945517fe456c02486eb047a09ec2b28c05168614d46be8d511a12071402b807710ca03b48b28d9b0f4a17a43eb4c058c9e196c2b2841b105e2d0c29a8d7d1b3234241b3874d17d52ffe157802d0836109c16a864f1a6a015ca2f882f1a8e516c385865b0c9e51845ff922f0ac92ffe602922f0f761ee40278be302be2ffaa2fc1090dce516ca2f94618f220012a2fc70b245e1cac69d84db0db646d4a2ed1bf00f5516e38585350a6234ec9178004a8ab27a4137945528b307940f09457861603baa2ad45702120abc3fd802d19ca5154042945b10ce21e405285351a761424a2c545b805a073c0a654598a46048c2d7545784de09d469c51138a6a444aa2ac41b084e0b5432d864f0ac6049c002853114e127a64f494458f0a32d2a1cccab009a328a4f4c427084250e418987fb005a27a4a2286dd0f1e1e143c88dbf19aa36d49b38da500b213ac162544d87724902a22c7851a8950e63fd841b084e0b544f487852871127ea218122836701540d9849ea87350dc6a28cd5005a08cc45083d32872012c65a8d130cb61954327865903ca07840e0814d287b03bc8a8543999aa196c32785651b2e27de29a8b4293d3106c21382d50cb6078c32781e522b615943c28d9719aa14d44d6c2af16851fee0f181e50ff627a4111944d005651144d682af28a926b621384211b9227dc1878d5905c626b24fbc26f0f1236f24f4c7fb0836109c16a81e3084207944fb943913d20c3c112943d005551563c28cd4a87b50dc4d349e9a86e078c0f289ef28aa27a46e48d4305c63564112943d005527a64f781e503c203bc0f181e528a60894015849113d151564f781e503c2335417280ef197950dea2a943719a550e64fb87fb0836109c16a865b03c6108432781e50aca12440158225061e510ca2989ef28aa) (ReplayFast.packedGroup 6 0x3582a38c427084207940f085a70efe039c186487f959608c420d8427059e1bc46f08cb1229221fc1378ca490ff32b413d8ca910fe51b66f18cb89bc307940f1915b09b623fc6f0919d1961378626d8de109c646746d04de189b646746c94acb8462109c0f1841b03ca2b2c6f0946d28de456c1678cfaa8df136c47f8501195a1384655546d959651b427d8caea8db1404565546ba8d613e427f8d90a8d732bc2788caa9bc32b2c2808de0a8d31e246cb513f884e10840f281e101de44fc1cb546781de048aa32c7891b49518601792b900f633bc02b830b1aa533ee3778cfaa8af44d414054378a1a06aa9eac2db28854f3e3c987891b6943b608b8109199d3bde07e81091979378665a87890d5537763c48cb49b1b1fcc65b4c05810a03dc2bc890295971aac118842703c6106c0f28acb180a32ac377915b059e1e2465a87330ffe32dc65d881b0ec933fe0d781cf038e35f46848049259533ee2a68080980b1aac118842703c6106c0f288050ffe1fe46f0915b059e33ec6028cd71b16351c8ca878900ae014c6ed8d5d19f20eec77b4cfb99b635248ca878900ae014c6ee8d5f28b233ea602c1e503c6456c2488c052566337c6a591950f12015ca2b4c0583ca078c8ad85e521da363466f8d4b19fe30149d450ed903643b267fc1e303c206bc0df81c719fe0ef40d150ed8dde12440f181e50eca1da436490ec9bc3193c32c8d7d1b3236746f08d9a959708c424c88050ffe1fe45658ebb8c9e19646548cb7197632e46f0c6ed25661e9440d93d50bd12b2e11886ab0ff2201401a8de11d7623d407691b30f1250dca308acb279e0164868862900f9518ea3187170e26357aa31cddd0e36356a565cacb0e2a1c646ee546180ae094c190807aa86f1aac1188de10f121fe437c86fd0dfe2b2c9e7cda51b5220c46d54de1806a1fe43ff86d510ce246439b87890c3e4f3c37e86ff006a1b5439b85c72872124c6f053cf8f1200d436a886712321cdc2e3943710ca46cc86893cf287150de6ee8ddf2566376a9e7c4930f122194076886712321b546f0895100ae094c16d9443251f33f44188cfaa1a301642644acb8caa19640f2911d21a2357c30a8ddd19b62b2c95c8cfaa1a31364868883119aa50dc69650d19a6650dc66f4ebb806a1b5424c88f30e6e499c2e38ebb21a2332275dd4610212235c03d81af251e015c6ae8ebb1a054a3ea30810900f6016446b81bf035e078c0f2822504da4f3c685804f251d4f3e0f093cea8c332fc66b838502ca06bc0e8807d00aa33029e7d3cf02ca0e146975433871605a2947c4930055379601a81cf11ae50ca6f1c8311975378601a9293236a1cdc29185c71bca376c6f088311bc5379637694571bba4a3c6f254578dda1e949598ddf1ac2513e39991c2a87336a46d592b31b4d1aae3558d6f287220146b2543984621aac6b79439289e07840d581e303ca517ca2b802aa8bf1244249850ea8af1aaca28c22504460a02965c1e30c9e19640b192cb02c1513e26d84f509f651066b48d6d0ff71bbc3fd54398d5635bc11884270836193c32c87f91aee1ffc6ba8d7b0dda1e9440d92b30fa6057c1c185e9059e12c43b45437837e235a9cec6bd0ecd4d2e36a86d71ad2013469b52099036109c20d91810ed6473e12082ce93d3078c0f286cb24111fee2a684b68d57331c0f281e30ff627a401584911ad200ec2498d6b0d8e1b2c3bc82310dca109c20d84df239e0b3c69b87670dc6148c8da88f511fa03b48d9886f194e0f1c3558d771aca09d487c8d4c8d57016435551cf892635ac2488d6909be00ec3658ca700b209ec1378d651a9a1aac43f88651aee03b48d990f893e3157c3b349e9998e088c69b80390836109c16786c9044a1fec3bc82310dca473c26d87670a4627c46b691b1287e35ac653805913d2042c432807a93e3136c1118d370a12141c6b48d6b0dc627a447a91b493d308946a680650e12078c0f080ed23661ab42648d1d0be606b41cc91628ef3078c0f287788ff7329c4f4870b04621b9400b80190e661b3c3fd8d69198e13dc4f891491ad64344943c05909ee219c432891923664a4c93e8d750f4a35da4f8cd69198e35b48d8928713e12ffe11c804e93d31fec6b48cc7194e13dc5ff8d6d0a5e4a1c68281c713d24b4a943c10b09ee00b40f080491a6e4db447e886f11ae01ec0d781cf037e015c6b28d1d279e35325ffc7fb1ad2329c27b802d04621b94663842708362ffc02482cf1a6e1b8c86888671232453494991b50e6e08d46ba85230b8e0d5c9ce50d18396235a5ffc2310ff635a465384f71ae600b43728cc7084e1084682804f038e235c4338919045e4b4c354852304de08e46a6830f0ece25bc5ff86bd05da35ac9a58ce897ff01940f281e109c64d3ca2049f1809e214611c87668ff708c4663842708360134167804b1a0a329c01681c710a21fec388870f0e1a35346b58d770bf20ac2428cca70dca136c25385090a0a35b46b59333010235ca3fdcca7245e35b427e84c284631fec0058d71198e21446b48ca713e2136c275850104612b5e44e807693e3329c0258d05038e013469b8c05046521460058cc71ae21fec36d8851056634dc0248ca71a0a13dc0e3822f13d323f443788d6846308c46b748518c9e196c24c85650016331c6b885350836109c16a8b428463451c6b5400b8016))))) (q (q (q (ReplayFast.packedGroup 6 0x7946d08be505b60c3c1898225093e12448ad802b059e012c4be84eb28ea130c6e184ab2566371224fc2251b4232c402c8109005e078c0f28d9309c6130c5ec807b10ce24648a682a91a821bc46e2826d1b060724236849f05461da43b3881b0d8e370401581510092343a5f2cacb014a32c443d8dbf0d5633440f281e109d630140778cf292fb343c6a082ab083610946e0839517c921fe6c9915b0501029643d86ab0462109c20d84210dca0294167887f193632d467c897d195a09bc18791f7180a510c64e4cf984721de253dc70d108129e66628d5b1aa63014673497d8446078c0f2947690ff106c21380a5059e21ec355887f04de514c77b84210626088c0f181e5047200ac091897c91af0c3ca2148c5805e00d4665487f8836109c05282cf10f60794213842103c203bc137830e893f042446b88c50651029611886ab0e5a0294089887b04621cb4052887f14f21b942138421093e1354187449f90f608c439680a510fe29e437286ab19fe127ca21841b084233e453d8f9f28f533fea2186ab024629ba53cc6ab084e10842d38bd906263bdc67f8a6f94f20c7c18e8a6e99ff1aac77b842708420c4c20d8a4b19f3514c13a847c93df44943b2487f84621cb405286e510f61aac21381e30842193c32c81e50ece1b1c364802b13de21fc2f3827504f60c3c02794431dee514c67c83f907fe059267cd4430d56048c53cca6b064629e243fc23113de07940f186e50ece1b1c364802b005a1af439680a510f61aac213842110fe09bc187872b09b6141ca218ef71eca3f0c4338865123246cc67c929319fd33e66d38ddb22da33e27e1c07b21ea01646bf4f658002219c48c8f6519964a4c66b4f659eca4a4c6cb8d8f267233b27b2cda71bb64ce467c487f8462193c20d89ef03ca078c37287670d8e1b24015802d0e5a029435584250cb2013c1c7887f0bce05940d784db1eca330c69d8d4711ae46fc9494f658226141c7b290f510ce45349b88d990552335a4f7c1e503c608c437287670d8e1b24015802d0ed21cb4052887b0d56109c21081e1103621fc26d850713de510c187826f04ea3d947e180e6a3431c048de4fc389b603c487a8fc31a9543d60e780009f87337c433914d055236727b2ccc91afe35f469c80591bc31b8c16249ef8246195411887691036193c35085b090ff08c43dbc6e51eca1d9a396c6e50a9a1d9c35e922e814b21ec65a8c9b0d56109c21080a5194a0c3c3819443193a021407b805d24ba175e2bc914919590296355887b04621b9464d85d70ed21d9439681e503c61b24363802b0f6e32ac05281e503c608c437287650d921b1c01586c504de013c65d90f502be1f4a052c5230076510c1378c9d1946021407b82ab0dc64cbc8d080a48f6f32ac65a8427084221fc3db8c9d06260b944f747b78a464d9c656870104ea1eda5ecc5a7220d1ede1378ca9196e1b7c01d848908361094651838f043e0aac1b2932f17d6226c450893711f61edc25149ef996e106c212826f04ea328c654838f05560d945ec487f995632dc36f8cb5084e106c210864f084a1964652830f05c6510c64e805d10fe012413d8c9f0bde0e441b38ca890ff3294651932f219649c22ebccb5084e108443f826f061e09ec1378ca505c632a465d881b196e175c38687f71971175e65482231956193c32c8cb713de012411e8c9f0bde0d9e2eb8367182127be37281e303ca00ac4f786c7064a1d9c4be889f8b4e1caa43fc87f04ea32ec654881b100632da43fcca3055632d42138421194a0c3c1718b3890f71aac118873310fe33ec6f086e50102148ca30826f1f86326c6518cab05560aa401c889f10f62fdca2c8c9c9f8708c439986e501025184137870b28f247dc7e1547b89d613dc6c75479806600bc6614fc383ca078411886e501021ccca3094790b4e039c137852319f61aac7e1805928f634ec6658109055601ec676886710f22fdaa3dcfc300b208c437280810a461aac0f281e128f2169c0738ef700f6219c4328919236646d424e86a90c3e4342a3cc23128e31b948ce54618e1651c43954fc384621b9404085230e6645243858cfb0d56363c6668fc311fa46d436f86e31b4e34f41379471219d3f0e084886f28c24ae4a218cee9bc308c443f8cfb15961aac6688cb11b2600bc0848de11a820aa437188a107a63f0c16292b900ae33cca2c8d569f87136c27188ff1b41378665886f11bc251e437c87150e2e3f0c6ab807b10ca512c4f454798e661bc4040947928f6014ca2c8cf2a8f71bc4040852319f6364c03d8867123246d436f8dc128064b4c68754038092500aa3cc1e128e206aa4f4c0ed129633ca43fc23115961aac213841b059e21fc4f48cd10e661bc46f081e503c6456c084802f04460784a3c947b28fb143c0d5547b8e26124c88e87e70d9d51e60f281e30446370ca3a8da128ef124c89e547580b246ec1e35473906237124f4c87f0462106c21382cf13d2452432c86550c221c2c0f281e322b61bc411187330842193c21281e10e5609ec1378239046e0f34a38802b035a1d8c41e881b0bce05a40eb81cb132127a643f8acb0462106c21382cf0de237840f281e322b609bc11c82370e661c2c39594710ec627a48a4842703c6106c210864f0cb21dfc418830d1056441c3eb80f10bd205840d7800110ca03b48d98dab21f2) (q (ReplayFast.packedGroup 6 0x3794025872b2326058c0b489fd87fa09fa4fdccad03c6079465a856b17fa27ec4fe92b1236125ee355897d0836109c11582cf19361aac15582311596029424f87790dca196c0f181e50e661c2c9398765236212443959193094e00ac4ff85d510f332ec40d8cb690a308c43558acb014a127c3bc86e510a2136c273878b233a3692428c6ab014a43b4565849f0ef2214466680590d56078c0f288791986456c4628ccb00f6219c48c91b50f161aa466a91bd0ada511c65e487980b208c437286ab084e106c1158033059e01ec4338865123246cc9b98ccb0f1633549398de5198a45fc384944b197921463558acb014a127c3bc82310cb6109c20d864f005e21e4115887f059e21442af8d8f24e64da46cb485190a221e420d842704560b3c5a184910836109c11582cf0d56029487681e303ca2824015812d12f5282620d842704560b3c2538b4090f31aac0528acb093e1de4118865b084e106c32a864f0cb221e4167922300b200bc87686e526d201ec6a2886524e646cc8d88de514d521e6428802f0d56029487682311596127c3bc865b03c6193c0f2915b0abe353c137827b1aa635fc02b807b10ce2194434887901da230c5fb92711411353e052802f0d5643b402c91bb00b2196c052864f03ca078c8ad855f10a200bc35590ed1596127c3bc82311a9e01ec9b4886710d221e44618bf7141309bc11181e303ca376c399870b24e61dfc11c823705b600ac50483e50651353e0178d4e9bb7196c21386550842193c32c81e503c20c3ca1e4d4f80b209bc13d8d4f22fe1c24a258cea94d701647b2485190a221948d980ed10ce1aac15582a3005e029487682311596127c3bc86e514d6376c9b48ddf1a8a49cc8d88de51ecb34d48bf8709289633926f2c4910e16078c0f282250056129c3954ddfa6d22464151802f0cb6078c32a864f0cb207948ad855f24e6365c8da86a9237a15b48a8944b04de356a6edc2ab0546196c0f1864f03ca34f48ad855f24e636949388be584de354a535c6ab014a2b2c24f8a6b0ef1214635582ab014a2b2c24f877910a229ae02c80571aa609bc69e48518d5600bc05290ed00f51de632d81e30c9e07946688cb11b5a368487684e70ef221441558a6a90a333446588dad1b4243b43bc84e70cb6078c32781e510a229ae6a0915b0abe14345c848518ef20164273802f03ca07849b4807b058a36fc43386a910f22fdc679944b01de0c2c6ab477980b2139c01781e303ca14bc6c9915b1a820b1435485892379127e0528acb0d561de46d6849f0f1636fa24fc6ab014a2b2c3bc8cb11b5a33440f281e30926127c112802b005a08c432d864f14d6157c6c9887f1a821ccc378885090ff13cc43f4a6b84621ccc565877919a207940f18493093e089401580a50d56109c20d86ef22b60b3c6a082ab0ece32c487684a707d6049c5244779893e0294118842708361b943bc873304de0b3c3b391d723611de624f827524fe1de24f8c4f709fa36423bcc6ab014a1de46dd878b1bbd1de63bc865b014a193c8ab855f03ca078c249849f044a00ac01686ab046219644f88cc919963794433891924ce335c40d92090a32057c2f449f18ef2455c24f80a50d5627c46c88d811bca219c8a682a904de00124f8c6ab0ef2455c0f281e30926127c112802b13e21e2c6cb49f18a5e00b4355878b1b123794433891926da4b4c6a280491a251de632d80a50c9e455c2af8231093e109c20d8ca91976200c65b826f10360b3c3b4449f814a127c249865b03c6193c0f2877913e2456c2af8be493e308c424f87790e660294372865b084e106c32782cf23ae27c23bcc779014a32bc355897d8f1632d23bcc6ab014a43b424f82310dca124c32d842703c6106c32781e512fa331402b8ddb0ef2157c462807b10ca03b49388a6b19a93bde03d8a8924e1376e4be80a5199e13cc3bc8cca92fb127c93f897c9b8b012c6864cff9a1a07146c04cf980ae4a049384be584621b9421381e308360794535497d8d560294876849f04621b94249865b084e078c20d864f03ca1de42af897d14d71ccc3b382cf044644f24bec02f0926078c0f2887b044600ac024897d00ae01ec4338865123203b49388db51b2e4d14689497d90f607940f18493044600ac0248d551aa2340c29784c110ce2464969487b805e21ec6aa8d511a6a21fe154910d26d921ee017805700f6219c432914d01da49c46a282a91b2d1de68ab849f814a2b2c35581e303ca33446588dad1aae21fc02b8109005e14bc279807b10ce219448c80ed236a1aa44a5825327aa33ca052cacb0d5621ec0528cd11b7e32c40178109093e25f45f28d5700ae49c445388ad229a0f4c03d84db227e33cc5358779009601246c982a91a812f96249810903c60794112871d0056012c0248d931a820aa445083d314d633cc89f84db256d29ae91e92b892fb127c56580a519621aac668810910f636fc21381e3083610840f2897d227e0c4c67982e517ca456c1678d410556048c5354be595960294658849f10f625f489f8cd119e636fc6c98be5226a355a5f2c05309ee4d3a4becd0f0c9e196428185e90d56334426d85031b26174c4be8d41038e0424017800110ce24640a88dc103ca078c2498223005608c49048dc492fb00bc98d449f9596029465886ab19a20424017887b0462109c0f1841b0842) (ReplayFast.packedGroup 6 0x356402b878700f6465445242fb807a33d404c81f780d208c417d89fa826300f467a8099026235641398069014904c66a181311b2a07dc135c4fd196507de6598057005e042c01e8cf503c201ec43280ed236606ac0bfc1e10a0a368c3849163261e132412983991a5617cc16d9226826332cc017810b09e621fc9b68d7111fa09cc4378d5900ae01ea01eccb301f203042c28099026200f4052812700e236dc6d1403d82fe3614098802f03c613f413582732572350c6de88670dae24648a6823526da4dc401e83571b2a3734688804b275905fe138813189fa4ae4544808501f2014c6ac80d31b92186c6958221005e4ae44338865123245348d9800f22fe0b846d18d7102fe095491d86af1b7a214c098827d1a2236140fb82791a8507de2c2865b0c9e02642b1936d26e236540fb804b267505fe1d3817f1062375a30dcd59005e014c27e92b910ce219448c91b322fe368c43e80ed04aa0e6430d487d8d521bfc3838dbd1ba2135c282920f1b29186e43291b300a6030404c858503c6195432781e122fe368c03781ad0346183c04191651b0a049434f83ff0c35034e17687030ade44da007c22110fa03b4129824f01a61abc0ba800e9b8b0b8453e4db78ada295a30dc10f0c35353e035944299ff139c6db4ccb802203ba4fdc1e503c201a4077461b83c2186c0f089fa998735b46da92711aa92ff66d28bf79a5a28246ad4bed9ada15ac6b54bdb9ade13b46b54a29944a15bc2b68da493db27b4507820d14512b2e45b88ec94db15bc66a4a6b94d629b407980f9195d29b664d80ff199d29ae64e8cbd021633c2515c4210caa20fa512c65b0caa193c32c8cf122a215ac677461b948e083452e460d9ab234ac6d18d851b621c242738aa88c0302945128c9d00d232940338ca10c36183413d8ca9073e326c653860119660abc20d842705aa109421083cb13fe29b406e8bdb063e11f45f6460d814a289464e80690c0232cc64d860d00d632b465280671942328c119889b01da458c1d3946c8c1b511465346018c3602945128c9d00d632b40348ca50e12019c6508ca700a2109c21086e5145632d418782e30c021c3439584db24e218343564a2b8e66186c38586e5014a289464e8067194201a4652806b195a27fc00f8021084e106c3278a2b04f60b3c3b2872b09b61b6465c8a67906205aa515c7330e161dfc0338ca100d23294654839f084a10841e580dd149d186e0528a25193a01a46528ca713fe326c51582e3196a0b6c6588067194201ac30d878f1965186e656861b0e661b643bf8713197128ae64e8069194e32c40358067050a28ac06e86010f12378c65a461b89d232b2300cca1194a32b432a8421084a196465c83d50c3618041d38c1a945732740348ca500a201ac656870904a61e3c65988a7229a4ea465186f100ce32840088a2b0546091c1fe8381193e06c45174a2b993a01a4652805100d632b438482531152230c03381e10652292411b8a4707ae08141068a2f14ba0fdc5269173149e0d0c4488a5a944b02945128cad00de32846538071194a0b8421080c1084e0c345154a618e2a4a8a515c0c113fe078409181e914c1289606089ff014a048c515806d144a3292515c4bd0caa19640f08ca10c2607a42fd8a66944b02946538709193602144ff805124a64974456856d0af2241c6578cb5144a49f4a364a2589d2137c6589455195528260df85fb056127fe4ff8cc7020e329a4ffc113021a326a4fdd40d1529261e3c48cd492f7196c32a864f0cb23334155922291af33cc1708d568ef334d41708ce48df334d48f38d408d57109c21088d6893f15b41708a06814b1aac213842103ca0784052849f0df232bc6cf90ed12f636d43bc830f1aaa03bc171812719e215e453f4779814a1be4657849f1b3e01644c386ab21da333c565877903c6079411289fb000a0aac13a8d81141227fc01584911b22138c6f049ff80b227fc02584e31b2128266c08d0d19fe2b5c9d749ff855601ec16288670dc645346c893af1b8927ee35580a51596127c137877892f725ec11887330d562b2c052849f0ef21c2c3bf86f9195e367c02c8987084e10844fd830d222635524fdc2310d562b2c052849f0ef2109c20d89fb04de0b3a4fdc6e524e637948d8497b814a127c3558acb0ef208c426d947090a3363c02c856b0ada365c67687330e161dfc18591131aa11be6428897b130e162437c498783c60794a3c915b11891be64bd849f13f6333427386ab014a43b4428852304622b2c3bc86e50836193c8de86f90e021c243828cd5198a336c3999447044a20c43b18127130e05aa4fdc6ab1596029424f877910a214bc4fd852304621b94355842703c6106c0f2878b0b36365c6ce873324e61d8c1678843044628ac89e49fb92f600bc35580a521da21442918acb093e1de4118842703c6106c0f2915b059e49cc3c585991a8a369402c91bd0d520b124bdc8510a461aac56580a5093e1de4118842703c6106c0f28c9b0a5e32ac8ad82cf24e625f2428c2310d562b2c052849f0ef2196c0f1864f03ca21444bd8ca322b6157c4be870b04461b944fd87330ec6109432c85911976206c41888430f62289436749fba4e607940f18223144244f24bdc41b084e08ac167885119361aac15582311596029424f87790dca196c0f1897b193e27ec38592732362))) (q (ReplayFast.packedGroup 6 0x441c075806905b6094c6ac418180b204846ca80350112136c01e8db103ca0784669818119ea047405b8bd90a4601a48da80eb1ab223d4135c2db10f9060666981211b2a022426d803d192e07740f2818101e203f405a82c11ae1060602c803500f646f443388650aee15cc48c91b327124342090c08909b600f46d8842703c6106c0f285090a0636f46d18cb30dfa0604669854f06ba011c05e80f1023a048467a8d7105a2072c8ad800110ca03b48d991e70d5a35640368d2a830300f46d88089196609ac68881c70302350c0f281e322b600bc2818da300b214246de86fd09b6078403e886501da46cc86886ad0be634ac033806d19ea35648f391631ae20e6413b81db034d09ae0c08d43009a00f46d880890a1236f40f187ff1b9a1794a194181996600bc0c08d11009600f46d88089196600bc2848dbd04d61ffc6e6426b8302344401e8db1011214246de81e30bca05a41c288051b09060601e8db1011232cc2848dbd0dae140c6d180590dfa136c64b81dd255e21943ff88050ff246cc6e68d851ba2434435685f325da4b046ac408984d6130c0c08cf500d602220c0c4c304d60604695806f011106062ab8d9504d6004401e8db1030232cc019802f1a86334c37b89528303155c6ca803d1b6222940f0818103d2291a0c0c87f0aae36541358011007a36c40c0936512a6048437b8280830309ac0288cb3037201dc432826903d221fc0b680c100e635642618cd30246021400782ed1b921c5426885f303020e7c6c2827d0a0236f2452c0f106ba03d4669487f898609ac03880898112368a43ec0ed04a51abe01792b9010a1a4600788648c3701443848a091a56019c67a80fd2892252a2abc1e1035613dc659452b85c206f41cf814d1512093a292d10719e909ae1358dbd03c232cc28081aa8a1b432c8d7435d808e153c8ef42fb884e106c0f280b701760114168426b807a36c48a48da303c202240d5417f807a36c49b28d950dc6079405a8043045e3442098c043016902262758cb2807b00f46698089008e12440bf8cf50262350c64b81dd196600cc07f805305f607ac6ac826b00f643348eb8dbc85f732cc6d184e702fe33d42b682fb01fe04c46a18033237a1bf43848dbd04e6356217dc17f026200f46698585084e106c168812b05f507ae0f181e5044a01c401540898262350c6ca86e3008212242c2864f0cb615740bf8cf5043e00f46698c9703ba079428680f1196613cc029807b093e219c43482a31232453444c80bd26e61cdc11a80430a5614942198d110b9a0d740a4814510a6022409583170aae0ae40f588b304321a4446f450d8b0a36540bf8cf50262350c01e8cd305f60a8c65980ff09e6014c24fc6e3008247048d7417f893e00f4669817f1ae2046c88380691ab205fc6b8803d19a6046c0f0850d0c1b0bfc075450d9b461c24032817f1ae200f4669811b1966139c0f08dc90ad64d4c075449f807a334c2c2817f1ae2046c17d81e503c201ac19580e482ff04c401e8cd30b0a196c213841b0c9e079418b82d1196605fc24f80bd0aba13f40f081ab0a0a186a24fc1311a8600f46698585084e106c18b82d105f632cc07880470086365468884f30dc607040fbc00110ce2464117417f8262350c01e8cd30b0a109c20d831705a20bec65980f103ee078c0f281e11b46139c0d5817f1ab20894034802b008e010c6ca850d1a221b8c09782751b0905fe01e8cd30b0a109c098841b062e0b4417d8cb309ce07840d58d43006603c432d864f03ca0194384944b00f6004443280bd01da46cc0bf855c85f7196c32781e5017602d4023855c83ef193c0f28019283e02f2098c03d19a6078c0f28223008a04c46ac826b03ee456c0158d950926368c032870905f632cc01a944a85f700f466981e5008a1614327865b03c607dc8ad855d017a0b046b882230056124c6d181311ab2109c2108cf5061a127a0fbc26b026235640fb8da30c1a34ac03382fb19ea32cc6b8917f01fe24244378277000207246c2460d83ee04c40b68073007a334c02281e50c1a35c408d82c101691836659826b03c2045c357860d03551abe0dc80008c1b04c46ac826b0c1a014443280ed236605fe0bf861b8f2636f2306c1f700a209ac098803d19a601142c2865b0c9e07940f0855d23be02f407882c11ae20bec659860d035609ec28642fb83ee368c13581311ab2019c8c68cf483ef014413581311ab200f466980450b0a196c32781e500d601bc6598cf51a5603fc0fb8d950aba00d405e82c11ae20b843c9807b1b7a2194076824f073e09ec6c241f780de01ac659805119ea03fc695826b026235640fb8dbd0dfe2aa46c282770f2635c20fbcd2b19ea35642138421084a141413c827b1ae20c346c283cb05c20e7c60b4131996604c40f181e509ce13cc6d18d9500e2456a098c13100a201a4038806d19ea32cc6d18d2b0ada03fc136826f1b0a36f40de86fd23b104c601e8cd303ca01142c281e322b6088c015849303c206ac137850c807b026401e8cf504d604c40fb8d58826304c4659810b007a33d42c2809905f636f430d82790461186e02b824900d6019c13d860c85f732cc085802f00ae01ec4338919026200f467a85850cb6193c04c856303c6079438f91911b2a456c7c5806b0a2104c6659802f021600f464b81dd1a8604c46de84ff05f6) (q (ReplayFast.packedGroup 6 0x1444ff85cf005e01ec43291b317b61e4c6aa8d270db236e25edcd1d127e35da1a2c0a500ce01a402882db17b636846a9834523a92f6e052805113fe2f6c6688d57005e1c249a64bdb814a01444ff8bdb068a4754602c7931a990d16052805113fe22b41e9807b000200bc1a24bdb999e3554017944923a9282667f8dad09da367a2e7ccd11982331466d84ed0db1098e2e482630b9e28246d04a6794ce195421084250cb21ec440d883c941333bc6b58ccd001625ec95c886501da479c6a980a517b651924bdc4ff1b3e136c27c85731b1d173e2e480a500a227fc4bd84ed0dfa282403685cf005e01ec8de8865236630140368bd919c53016052806d001615e45ec8d2d17b71ccc38b91a697b31bf43564a799b3620c46ce45cf8dfa13b465e8cc12622173a504c6fd09da0294028800b084e10841868a09005e331c65e8cc512a2257c4568cd5120e1ccc264803d0bf2336a504c0a509da01444ff865b0caa193c32c807b10ca03b45048ce919ce49c48a89475251d282627680a500a227fc03d8865236603b42108427061a002c8b68a091ae61ccc01e94751aed2826276800b23ce29e4399877f28ea518a4fdc6d5236925ee052805113fe35bc6688cf3005e13ac03d886501da25ec694806d1aae1c244a5497b9ade33cc66880a509d630146df89ff00a200bc03d8865236624fca398dc284c71724052805113fe002c213842128f2254c03d8867229a25ec13189f784b60c324bdcda11ad625ec49d8d3c84c70294140826313fe0144a3c800b0b92254c03d8865236627dc4fd88d7114a46544c349fba546002a4fbc0a50502098c03689ff00a251e400585c912a601ec43291b310ce453400f8d6f1a8233446798d2905520b14602893f1b261b846df8dc313734a846e04953a38a2f6c2758da109fe13e46cf8d8f19f6519246bcce522da3512452cbdb1ad633a46b78d730df6221e2bc91bc8b93029403885c9050121fe28187fa8d5f35bc27c8d688d231c0c938825305da33a22e4c421014a01ac2138071061a01bc02889ff0016172453086af0d2235cc6b48d4d19d235bc66384f9269d1a46348887f19ee1e24679487f8b9e2194076887d12a24dec6df487d9aae1bde3c48d5a8d5f140c2b946918016136c2b985010c8f13dc6c945c9814a27fc2e486470a0213f46d6464780d601bc03880510c8e33446948cf31aae235c357464780a201c4037806b0f26186e6788d27199e35542e7802f010a0b8434845cf80024ae41a245c9814a01ac038806f1a9a33a46b78cc71a3a35b401784ff26a24ae46b9886501da495c2bbcd77106235ea2b9c54d1f15155e53c8d4c8a531bbc248804b03d614949c984bb0a9a1442292c5e50ffe351a1aec7ef07a90d160dc8cc085d71c5c951427781f6041c65e41f183e208c64dc820d13bd07c60f089a083df34142e98d6883db154c8ef418188421954420417fa3c628ba099c6e50ecd048620d864f0ed21d9c376882a8113078c0f286c70d9200aa01ec7130efd002e65981211b2a002c6a186e30082022426d813310ce246439b85c710ca46cc8a6803d1b46143c94983c71b9a374437387a505d61f5a099c13301e200f46d18059024236540058d43008209dc0444133807a368c02c81211b2a002c6a180410112136c0998d2b037e01f4044803d0242143c6d18d950016350c371804109b6106c327886710ca24648d992930e6e0f1c3568dcd0b8e374438086e70f4a37243e88831105904ce044803d0242143c6d180591b2a002c6a186e30082136c64b81dd0266173c03d849f1ab2219c151806d123209cc0bf80a4826703ec67a8067220d032e8df92ae807b04846ca800b1a86010404484db03024dbc0c080cb1a22002c6a1803d1b6202242838dbd024236543718041043e122426d8c9703c607740f088671232453439b91b5046a24ec3fc85c70cca17241ab84331ba205a4451801119a608c4153809d0a52026c4298345058233d41ae8a4703de04cc0f6864683df07bc0f8888686bb022401e8db103c216ac26c8d2b03d218b459a42c1823e441a0c0c0cb1a22124c01e8db100a2015c0298d5919ea07ac8838043023e08c2065c00b1a8600f46d880890a0e36f40908d950dc6010426d81c7262e0b9c47e805100a621bc67a94350001002e0908d950112136c01e8db1001601246598d110196368c2838dbd038e23cc0c088fd10de000213bc4db00f506060058cb30022011466980f101e61492065c00b002201141188089097a048413c850e801704846ca808909b600f46d8800b1b7a141c6598da3006a016413d8d8504f209bc0e7807d1ae23564432861b01da27da005ccb30242365436a82230112136c0f181e5006a002c6d184930056014403782e71a5634440df807d10ce246439b92930b8e50cc6e6400b80b21bf40908d95006a1b5404484db007a325c0ee81810132032c07992b9237a219c43285770ae615e448c80ed2366372439b91b521a219942db88df128a09dc6ac82c1062e002c0368dd71a5620c449f8082858300f43cc427792961e62065c0990112048402c86fd1b2a00d424484db007a36c464b81dd19ea09dc078811f00f646f40528d7110ce2194033806901da46cc6958d5921a21e2491d85ff0cfa05dc065427780b204846ca80350112136c13b8865239109de02c81e101da) (ReplayFast.packedGroup 6 0x2c213842114c2512c186457582421494135849304c615d46a68d6d00ae254c022828092a7002c2a981e303ca07b401580bd01e2088c151889d893e34da2bac6f928a615d4029887d01fa01ea43ec86501da475443e46f9818215d63c4857482431494135826302421be40788071220e03ec67446f9913a01c407e86f8913b124c0f58045008601c4a2c8873113a35b4452c0fd19e12276078800b0aa602ec15189ad26b23392439cd0501fa3382090c26304d6124c0f58045008601c4292800b10e634146808d0d0f12154c689873328b2338402987f9093e34541518831024121ce2608867123223ca040c93b0dda0a8c04046f98df215d43c48ce88df303042ba87890b9235b22bac65b0caa193c32c91510b9236d2292c52504c6011c2c281e10a2606aa292c2630a4a15d444e826b092607ac43986f8913b002c0f280f1022e02d4452910d12a51be637c807a90e7002c43389190f26254a37cc057180915d6135849303d6098c00581e5017a15c616582808a4b09ac2498263001607940168035006600c40f585290dde156425d80bd0596149468045299a76342437882cb048e0e04142426b84c6002c0f0826b0e6615c4294802d006a00cc01885750b0a1be42ac94368df3079405e82cb1a7614444124575801607944c380bd059634ec68086ef0a4a12ea294c00b03ca21cc3c9852901e202dc0f680b50df20a8c16588fd0aea053a294c79310e6026400581e5113a016403d88671232453437c80bd0a520a8c165893b12f62f6237cc52313f6261a294c05900f621940768867229a246400587330132193c32c81e5017a0a8c165893b12f61be469d82250e2e124437784bb0ec614a43e185ea913b002c0f28d9f0aa607b408e80bd19de0a8c16580531a7a01ec44e893a90e7002c399801117fa2f6c29180af10e624644fd8793130d2ff602280470022026432d86550c9e196415180ad10e624648a6893b244634ec089897a90e72ff4433887297fb07940f0805900ae014c6a98cef061603925edc0450086011c04c81e1017603c45ed886700f6000402c805700aa06bc6c78d0b1a7a354c69286d5025e51346bf4bdb801645345ed8d091a761b5c11a876706d21bb46cc4bdb9232002c4bd8d0b02a2369c376876692f71b5424481dd00b21bf403d91bd10ca46cc2648bdb10162034648821f126d15c600581e51ad601642b8885900f6219c48c914d114a254c05e804700864d2c6b48d050e6e05442e38d75230204824a9c5230aa615646b691a31ad1229600582a3059624ec69b485983ca254a2b8c059001607940788571005a00d405b85591ad115c6078800b03ca15c405b81ed016a148c2ac8d6d05460b2c6b491a31a6e23f42bac859127515c607886fd192602640ee8047008a4d2c6b48d370ae202ec151893b113622848d988fb239a13248da85170cfa162c9cd4571808e35a49a586fd0016148c2a991b51ada23d48d98595239909ae131800b04d603c44528d6b1ae601642ba802d0ae115d66b981ed0f0e35b22b8c6fd1926026400581dd008e01146b48d370f0e35b42a980bb054624ec44d88a1236623ec8e684c90aea15c49cd48a581e2002c32d86550c9e196407e81170f1245446da81ed0022441a135c26304d625eca328099001607740f280590dfa46f403d886710ca24648a691b309921e2464c8bfd17b6365c45285591276305e15180bc97b719f436a879317b646d25fecc990cfa02640ee8047008a365c6a286d526e61e4c5edc51727112f664c381e505c602dc05e811d059600124c3c5530ab236424bdc00b005a00d4019878911491bde32d86550c9e19640f292230dee363a452c1e51b2e1bdc6a242e383ca33b437b8ce484d709ac131800b03ca35ac6b986fd05c622944a9c02d12a50b8e6b5822500d20b8c8de8bed0b93047488342e383c607940168035005612446b4426b84c6002c213842103ca0c3c13580570dfe0b8c6b58d7312be33a41a285c9237a254e01a80331ad234dc37bc5590b9f0b2c05e45c983c22fb408e80ea868b015c008802d28950b8e135805704c602640ee878919320b8c008802d008a01ec6a290cd1bb50b8e3c48c9900ae026400581dd03ca4f3c2a981ed017a04741658cf71a8a00cc866807a84d71bdc6a64263814a098c034826b05c621f46a642e3814a098c034826b001617241a285cf05c600bc4c38cc685c71bfc052805113fe01ec43280ed23aa254c1718d6b0eee46f24a9c0a500d2019c5fe45cf814a01444ff8d6f19a2355c6df802f1ded09ae2e4800b04d60d164a984eb12f63682135c26300161ccc052806700d2172402889ff04d60d146668d531a4a00bc03d886501da475492b82db007a36a21a2c9ff014a01442e4826300d2019c0058733068a09ac5ec85cf1062337a5ecc00b0e66195421081e1005e01ec43280ed23662f6468e8d19232a475468b82db01d600f4698883d0fe645940d58d2f1a42169c40d83830a3128266af88311ac109ae6d08cd11aae34a401787090db201ec6e1886504d600f21a2c00b0e660294131806700d21724504834517b636846ab8d290db200f46e14bdb8b92098c50480a500ce01444ff8bdb115a0f4c483807b005e33345ec8cc097b717241318a09068a002c39980a500ce01a401e8bdb1aa6349492b8da897b70294131806700d2)))) (q (q (ReplayFast.packedGroup 6 0x4dcc8d781ef8a46305a0e3c22304fe35b432a864f0cb2071c0e885e903de1a7c34b8a2c838f078c32781e1034a4b2ca118d0503de071c4cc41c58102002c38784c302431b948fb403f8022029402381211ad213dc00880a50086048468280451a6e011c6b48081007e09d498f8d64807f048401f8d6b002202940238d69008a34dc37180431a0a00b4040800b04c635346b68057025e35cc9a88ce9220e03c42ba412f8e1e00441c180a4807f00440528043024234140228d37008e35a401680170032002c04086e500b200fc6b282750a3235346b986ab12be33a2090c011014a01140218047005a02040908529068a1be44dc8275025e01643578873038a221c03e803f10ca46cc46b48879b2e33b407e933490e700440528043005a344c4398ce10e02221a357cd8919d61c04357403f807e071492688a0825f363c6858d3d19de35fc37180fd025d27a64338865229a46cc8e686a90e0246bc6a249b98022029402381210df226e40f091dc9373078408e89ad8a1606aa4bdc56b2341252e1068aac8df30044052804728f50d1604085290e220044052801900161b943998345238514a629481210022029400b8019001602043728519002202940238d511aa6138c0168d5b0d561c0467386af81fa221a294c1210022029402380810016092402b947b0a521aaca2986af10ca03b493882530e123692357c011014a010c016807b00fa071c43946478caa108491645298022029400b80190dca1466399870b0d9e0d1628c83448a4b1c2488245198e66005c00c84ff8836193c533426b80ae092407e807b10ca03b48d99271198645fc6d2412180220294040800b0242098c02b870f008a010c023802d002e004400c800b0dca27c413584ff1a02343408b807b093e219c43282a3123203b49b992710a4649cc68944ff808e27c402b92af10ce219448c80ed24e208bc022800b0dc635141c1c01700321b9420d864f0e661b3c53383458ec602cc3b2426b93e2015c0058d091a7636440e38117255e33e451988651b2e366407687330d9e1e946cd87071296512c6764121810200448a4826b0242020400880a5008a010c0238383022e09d41a24383810200440528045024209ac023802d070609d40e3800110ce24648a684ff1afa4e4469c44ff802202940238043008a106c212838d0cb2193c2f4802d001613fc69d815125a6351c2918d4b1036146227fc00b007e4ebc9b882a31b3246046ce403f8dc600fa260ca4d029228ba1c1c08100220294090826b00860e0c13a8d06870700440528045008634040238d090dc6343401680810016073c0008867123245349b991af0a460a8c9398011014a010c3c58d12868b36446868005263e3602135c1210102004405280450086011c016800b1aa2340c69a86e304c6355408b85290981098e38786e503ef141c3954121802249fc040c00b04c6020426d88250d5e048427684ff09f251ac4c38d8f03ee0044022945683ef124c00581e503d607b405e8d51023a0a8c16586ff19da34ec4a58033219624ea090c08104c6002c26d88250c8d020613180811ade04846c9803503ee355c37c8da104d6044c384805700f60d144f4886484d702040fb8d5700ae098c6b781211b2600d4005826b0a4a01ec6a088670de20b2c1238919050a0e041c18d0f02a2370237cc08103ee355c02b82631ade04846c980350016079437c801100d609ac2928cf300f6350443388650596246407680bd24a6254629192548df3124c040826303c6079437c8d410ef3088c022802a8df307dc115828083ef02041318d6f0242364c0f086f9092607ac0388043008a343c6a086e312a204bc3bc8d8300aa34a4a2681af03ed254607880fd220e33ca3bcc08104c635bc0908d930df2124c0f580451a821b8c0218d0f006a002c03d849f10ce0a8c48c914d236a1cdc0a882350a46171c6e08357273d1be6090800b03ca07846d086f91a820b2c02280bd0aa650da37cc0590242364c29280431a1e044c3718059006a15d603d852990ce246498b45258242364c371803500160794135807b093e219c1518919222e02f2135c0f1022e07b46d641218016078c0f28491008e156441280bd23be0a8c16580f11a8200cc0908d57044a07ac0158da100a201a4036807b19e634a44338865229a46cc8d7916d127e1b846df8dc328c626e2090c03301e2015c03d886710ca453407691af0d52252c1298cf305b604746a785108103098c00581e504d6124c2928081005a00d4019803103d6261c29480bd10fa0b2c0a740818a4a09ac131800b024215d437c897b0aea002c4c3849303d651640238043008a33b46b48d091a76014c07e807b038e219c519914d0102366237cc26304d6048424986f903d6011ca348d688df3098c1358525024215d400586f910fa36d43c48d6c8df335a46a886f900ae35a467680fd0ef201ea43ec6ef252d1de66b4945310f915d60058987013207740f2801100a201c403580bd23be254416580f110fe34ec03d8c951aa2433467641218a4a09ac131800b084e10840f281210aea0044028806b061a25442a98a6103da02f407882a3059601ec24f8d370ef221f24a8cd6d12a235522bac1210a4a09ac131800b0aea25ee2e48d5500ae25ea2e4c427084229842e4830c92f71bfc4bd495199e203f4a24895092f7) (q (ReplayFast.packedGroup 6 0x2c934870f0efe07c20eec1e51a6a07740f7849e858b05dc040800b24d2124c01f81eb0242109c21081e500a201bc0358557061a09aca2981f1059609ec05e852305be00d403d886710ca2464076849d236a0b142e386a92302094c6b042df9a4635446cb8d7d0e062aa2162c035236a1aa436f82531ab909ae38792a283e3155c0f8878b1b22330c01a944883e307946a28d970066127c03d82a310ce02f448c937483bb34d46a8803328ba4dca0bbc003024200fc00580810dca109c21080a513fe00840ee817703e207ac035933b04d60c3409391c524e6514c43d8a7f14da32f20f8c03f0242000c05289ff03ba05dc028801f0042002c04086e5199a00bc03d886501da0b140348d5324e23694399870b03e10b164ff8427084233bc09383831b4a28a418992dc84d700fc0908003014a27fc0ee817700a2008400580810dca109c21081eb00de01ac99d830d024e231403d886704f609ac6628cc1197a14ac664426b884a10841e581e104d6354468c8ce7091214bc042898114ca45f4545426b85be09ac69182c519c50b7e6be8ceb058b14bc6e2426b884210941eb839f0a560f2c676852f1515077602880211b3e07ac037806b0c3505de8d8808102ee475c00181210102002ca38808a82ef46c4052805113fe000c090808100161414666802f00f62194076808b070601a40338d531a4a36ac41892991b51022e3c58da4800700fc04081e3011600bc018800328f232fc13d8cc903ba05a41c5817683bb0204001808b005e00c465f88c528f209ec66485e502ef200c66b40038016020401f808b029e00c40198035000604843728177000a34ec68081170922156425d85c70bca351c0ee82e3231a15b44818d351a8a0894388873303e31d8c28c86ce83bb01640f181e103961a5c000886510d646cc492927d0c76352440185f30bf634e468b8067077a06b20bbc00b010200fc045814f097a07940f082cb017a15644d6414f806600d40f28345118a34ec2a985ce8117016401f808100160794162814f01160d142a981ed023a02f407882a3059601ec43291b311ae127c676916d1b2d022e0a782c500b212f4090803f0102022c13781770aae01ec43291b311ae07745128a2922da36d20eec05900f6219c48c800b03ca46f44f48701054602f4291855926e6365a0bbc06903ca078c112802b092212f40f089ac8117026402c848b084e077421081e1061e130c0f880c10d5603ac03380f100f646f4433886510d203b48d98899198613242b585691932356c69682210bbe458c0dc85ff05be0b741d1817702f2022c42941f1898612f42ab91bd144a28a41358d54829f0b14090800b01021b94399870b03e21d8c3b285230aa6156415182cb029e002c2ac85530e161ccc3bf82db06c60c2c2ab825b0aed155e08b88a486c7002c2ac85530a4601641b181171aaa261c2ef886326e50d8e02c807b093e21946a880ed0bbd053e02c814f1a76045c03d886710ca246407691b50d5246f42b6877f19ca0b6c18585df1a6907c6040870b00161ccc1628059007e1b94213842103ca13fc2ab80f100f6219c4328919229a03b43bf82db0bbe15d418691c303e202f413785230aa615e49b991b519ca053c35483628af3124400586e50e661c2c29484bd1b2221448de870514f107c602c800b007e0b142ab80f100f621a4461812105460ca4234812b03c206ac2d581f08aef016403d8867229a12f400591af093e1aa46c88851237915d6005803f0aae020408e830b260a15d415182cb1a6a46bc6b086e1103635722bac6e50e661c2c27f852903c610840f280bd0a4615646a893731a6a088c123802b216607c22abc1e5016e1d8405a45298042474227fc70b0e661b2c36684fe8a331ccc27f42c5814a002c04082c50706019c034870b0e6601644ff807b10ca46cc076877f05b6177c68c893f14110e0e3858733084e10848d4870b0e66469c05242c580b227fc03d8865236603b40528121010214641c1806d0a521aa43808cd5058a09bc46b452980b201ec43291b3237a132429485fb1a5914a62bc85fb19c5146602c89ff00f621948d980ed014a01a403384c30992146493885fb1a311466052806900ce2fda261c7010e12356a1c1c4bd0aae514c2ef4121801604841c141c7a36a44348d74121898635b4005803f024235ac0e3850b0a3227fc663802f26d251d42bb8d728a3312442618d6d001600fc0908d6b038e016404086e503ca21642ac80bd23be0a8c16580f11a6e01eca3a886710ca35dc8a691b30e1a46bc35486e1261e46f42648d751a3a2fb42f987a51ae645ac39991c304fd130e005803f024235ac0e38059010207941a28d690986154c0f680bd01e20a8c165889c898700d46b580590caa196405289ff00f651d443292871aee03b48d9870d21f2353412f806d0c261fc21c1c03f024235ac0e384c2868b14243fd41c789b6138c2739440824300fc005812109fa13dc6b6887f1ad10486090806b19d21084249803f03d6109c1868d4d00ae0204387800b068a331c9a781c6868b04840378d1d037e1084249803f03d6109c035830d1a9a015c040870f0016216403e886501da1a440e3d2a31ae50486249803f03d6353402b80810e1e002c0f181e5014a00ac42c9269044635a469b86e30242254c0e38d1d037e01f44338919229a) (ReplayFast.packedGroup 6 0x328c01c893a805b002c37280d50e1647dc045800b01aa1c2c399802d195a04bc652806523a61492045c00b0006035438592a3065600b465680d50006002c38592a305fe32742b68caf025e329403282db0bbe229c13c8ca30e661b943968cab23ee022a06accb5029e0604386802d195a04bc65280650016000c37281e503c21cac26d827d19520354657856b0a4a445416d8ca102a3019c07740d58006002c372870d04fa32a413c8ca30e56136c0168655084a19640f281e1023e48bc07380eb1956019c06a89290c26452c65b414f996a00b4656812f194a019400586e50caa108464e895f09b629ec395412f84e6000a016c00304e6002c1318ca50e1e002c00186e5195e053c0a88c9d00ba15bc0168cb505b61ccc13c8f9f194605dc28288a7025e32aa0bbc00304a6093c3838cb909b232841cf827d1951053e0a7815180d6000c0f281e1220e0ccc077414f994a002c00186e5193a01740a78cb50e060bb4129827904fa229c6518ca91232453465d8f9f09b6141465586e30082035401f8737196e0a8c2e39180829f327402e870f0016000c39992a304f20b6c651814f04a61c1ca36414f993a32bc00588a7115222040978cab24d229ac7198c9a825f13bc045c041123245349b9803f0a460a8c099402d8ade4a8c65a40038006053c656808b00161084097842702a20c34653802d195e09ac4be4151800600b4657808b0c02002c0a78cad24d232ac277849302a1053e001802d195e04bc64e8ca70c02002c0f186550cb207940f084bd0ada13948c68ca5044a053c6558491008e00ac0368ca10c2617ec5e9825f04b605dc60c414f995e139425e82c48117000c0168caf029e329a016c12f0006180400584270842154c0e281c7061a0c4c0ee8cb103da32b424981eb10fa23fc0168043008a32aca37808b193e328c05d85d305464c320f6c00303ba32c40978421038e50a40e2860103c212f427481ed008e51f20f6c1e303ca0784015945f03550776005812f084e10840e383130e660c340e280030c02154c372826f26ca45249398763194632ac65682a30082137c98685d110f1071e0e2812f0006002c0e381dd0e2209bc9518275195218049b28cab1946089464e8ca703c6079465a82e50bae07b465684df140e4c7c0158043193d07b6654936519561c4420d864f084a196424981eb0a0e010c8678c9f0bd20e341b38cb683bb000c6538cb11bba071c175800a838f0714001812f193a329c0058ca505c201740e38cad0bbe22b448381dd196213a44af927d196a4aec65c41dd8006002c0e2812f193a329402e81c7195a18049b28cab09be257c96b8cb4838f180465385c9196a1e241318cb0838b000c300800b0aa604bc653842708420794010801100a202f415182cb1946071426d88251956137c27a803f195a32c444d81eb01da3294186927104d632d20e2c0030c02002c00881e50aa602f4165802103c206ac0e28cad03d6141c14041c5825e109c21089f70016000c653812f193a05dc02881c500da32944af85df196a22b43998907007a49f465c41c5897a195432c81e11942184c2fd81e9178505de16d82e505c232d41758ca4825f000c300800b025e00440bb811d03d905de001812f00d632b40338ca100d232946538caf09ca4bac36c946d196904be001860103c2477400186010016195432781e1023a32bc34f869702ee32ac27781ab0a1604bc289415183d609bc13a8043194632a498f8c9e825f124c34b81e303ca0544653812f12f905de0f181e50922011c0a8c9db005504863718120829f1e4c65841218082071a045c0030c021b54005855309b600b40218045015a327c651876910f205441b4931c8103010437193730e6e148c2e3926a807f010437191ae8007002c01f800301160204a3d834528b5022e00184db0389000e00580810dca022c001870f03ed000e0058081007e022c0a78345000604843728d8f02ee02944ff8021003e014403d886710ca246407681dd00d2354c9388da50e661c2c367877f0a320b6c3b1895104a5077632a80030c9e196c32c800b010200fc04583451b1e05dc6668121029e27fc052805100f6219c8a682a92446219407683831b4a1a445f24177801607942a981ed023a02f40788cef0596014c0f78d3c8117000c09081dd1b3e022c0ee8003001602040bb81f10e2208943728733058a363c24885590d9e13fc3b142c583c212644d641f18242000c0ee8d9f022e05dc01f800b010207946a9805703e208ac16586f704f602f401a8d7f0a4601ec4338865123203b424e91b522ca171c36f943883e307740018d5300ae04846cf811702ee00fc00580810dca34f4019807b10ca03b49388da50e661c2c0f78d8f0ab21d8c24884ff03e21b3a0f7c03300f6219c48c81e5093e07bc9b941f19b3e00fc00580810dca19542ac84bb0faa0b7a0eec177024200fc040800b03c6195432781e5092607ac93482c5005607c488380f106c607741718d9083bb124c0f581e503c600ac11181dd0caa193c0f0803500f6219c43489191186512c6a786a905b61a7c8da8523017a0a8c24f8329000a11a42c489ec83bb07746a843638caa193c02b8d5505c71a7c16fc69713b507c6249803f03d607c402b805319cd07c62108493007e07ac213830d024207940f182c50056088c04481770102))) (q (ReplayFast.packedGroup 6 0x11845e247bd88aa0fcc23f46b18f6a1ef43584d298eee160261ec3df1879328e22f8ca286070964135831108460c0a692cd2504d5349e12480c10619349621182de9a470d3c16f4d2185fe0cfa68ec5bd0b760d5268cc4291a2f0c1460b4d159fb210347ea4d13879a09241784d11817e4a44687d0ad0079343618682490751342e3ee931293df238c4b68812881b1bb44f742f7869e10a2179c2f7081a0bca684c6eb05a5341e66d86572325341635987d29a0704ec1aa4d018dce1f4a67fc457065a11fa67dc137085133de0128017016d33d61fd83b099e73b3472f80f31e0933c621782b48dbf1dec36f42b9885e0ae2677c01102c533b61c88049071d31fe90080f10b6231fc7614ceb86260c3c03491dc99d3006c00880b899cf009c00c80b498f311043e68673105d2fde258815f22411de63bc8ce696172c2c31c863318f12c2e58d862f16151de63bc8bf699cf1de462b4ce589961442671c327064a2fd2670c6c50d7a1fc266fc5b919b712948904cd78dda1d9266ac71b0fe10c0e418830299a7089c112830e99a348a44094ccf8d122102181c30307993336180920a999316e433884a50bcd066e0cd81950055331e2dc81a8998b1a344884cc38ce24562660c467122132fe00880e8982f02449d04c05980a305c07980ff1d852a1e3f18a86997b25846e94a67871a1bd41c8485580de06a2300c3490c0109360ac8a668497093412588549977019c0d14cb98e2244ca5edc34917b532d63bb90b499671fc437b4ca588b242fa651c68b033e0802530d0c314c132860858dfe993f1a348774a7b8e1629ea64ec5c10c25326e14a832b05a1326602b82549253063c4944a6ba52202fc346871314d5325e22c8480992b10fc3e5875d1051324e344884b27d932462708e7887970d241e5453d8b3a14f260cc1fd00ce42fa60bcdfd1d52042c77e4c059bfa37a407c8e4c9807108c1674bfd8b8a19721bcc37908512fde1f08b0497db0cdc8594be588b242ca536c46514d92f6e0cf83ce97b305bc1d6492b8d1a119c4954bd388460e5240ac43110292f163f78840955310bc5a54a7f82ba0e4a53cc77d22f529b63be877b110129ae877816a94cf08f41c946f98f9a1be2530c9e905e928ce20f82d6945b1db43ee86f69453011c2f44a258e4a1e72504c64b0cae1592503c229110d27ee29a901a93ef0a6421449f183123ca24f6c74f05160ad24f4c777175126e623380c1257d26b60f1834b21c5231607188c4933324cc43886ac930f0f7c5bf498184824782488d0bf011a2032477c91111dd25f634690d292bf42fc048880c8ef30fa41ef8af88ea719c43bc46ad8cd21d4c3564953889611345e24951a84a07f249fc73305a124be28e880c9257255403492be920f1acc69f490388520a643bf425181da094243ec4230832109c43e48d7884610641c748c581c200aa461c1fd21e606a2454c34d0f6122963a78c02913b19a45d14887869600aa440c43f21c622e41a686ce90ff057437c46d98fda1b62150c51b0a3a0a8243ec8b925c210a243cc44b10f121ee25d851290f3112460e437388520dcc167487388ca448a431c34d0851216635b86b30fe121460368954901b07f485f806701d1202e02384ba8ff7008c0d447f3807a4a423d1c26321c51de6252855c8e630244150472da52200f405f470584820b4a37cc4a50bd91bde346846710811b7e3be86ce8db31fa436746af8eda1e6a356c09d0d57162c9d946a985324d8a348c5950f31186e3bd93628c03117c21445df8cae15722ebc74d27ad173e14a90ae8b930de416b4579846e0a1a1a2c3290689034e02e80d2825f04bc89f42e789ea0b9a06ac20301a915de37492fe8aeb11849f1456d8b0e50722b5c215284d15a621f92588acf14042b3455789ce4cca295c11f25f1149601c936c8a33010498644ff82764b32261c05d24a5127e4068730890f2034495441390161e8a172c32b05c9102603285de880f0ccca0243b1887a4f821d7c4f725250e8e22c918a870710c4870437d8ff2472a1b3c1e1125d04de1be8136838b1bcc0e241eb892607aa1b1c43d27b50136026914e868b1a3405f929121a61c4c3f8432988b2503a172c4650efa097487e42e38d0e1a8216fc25924150b1642580be8583107c20a833905a10afe18f895685530cec241426b88ba104a131c423082e08dc168425f861e0c4c04690c083ef10c46e941f18ec2121a0f7c3b108160eba0f6d15503f90776204840711c104de09b87a8838f015c8ea41c580964b7a0c0c0410dc61cda0bbc6390c6e18a463e414f83c607943bc412f80d60b02090c6ed24d503561038a5c81170ccc89940818022450a016c12f005a32c406a8cb501021e1c6574081805a32c406a8cb50df6000c00581e1029e05dc161808b1946226c45091b311f632ec0e28cb70242206c36280810fa232ac0c084ab0355071601687ff19610606044887f195a1ab48b68ca100ce32720bbc02d196220140168cb1001632ec3ff87f9196e3aec40d854d0ed1053e0168cb100161bb43ff8cb681ab00b4658800b0e66378c65c80d5025e053c6c681218006002c376881b0eca1d8c15182c30a46153465181211955053e06a802d1962378c65c800b0fe60afc65b412f805a1c9465840d59bc61954210883c811700b4658800300160a8c16382c31936) (q (ReplayFast.packedGroup 6 0x11446cd4d2387ee348a126c3fd0499186e14e861a913b198c44e4fb78cd60b8a2e1c3530b85334e21380030e82106c16a425f8066001202dccd304bd003e02d800e952710c4549405f887e4a1201bc05f006d06d603381b49a8f078c6a34fa59342081c4c84f9f8046058a7b2c68f04613c5e6e689b49b7f09046df4ec98036004405e4e0b8c5a2cc26f1c1531bc508c611889a09bcf1ba47644103822a040c70541179d1e03ec78b4105980a03f407b81051bdd044608b81111bcd3d0e00d80110169202e2ac880a8e7f0a7c39f4f298cae19342f54efd888220ba77bc41d082a0e3a771c13902c53af61118ebc930310fc168898105a93796048842881ab1a3c06a4a3b8c6a28ea2dec5bd1bc93b762de81ac947718dc51d460183c21802764c04709713af611382d09d771d040014de38b82378a754c2ad05563b72719c6e90971035635380d50d1e1a9c52340d581aa28ba687c441283620ba087cd0f2356043c08c8de88abb19d42ae4df986960d345fe4dc984463722057c0af005537961a592889bc70d2c9914ddf9bbe08346f0c6251715377e3128b329bbb198c3308ba49bb7198c3308aa29baf2e0c10a8a529ba31bdc23384d703f93736106899c93f727ec8144dc9844a09fa6e2cb85041a2cb26e1c43f1e85252e4a58dc31652252e109894a9b87081c55b4dc18dde12ca405c6ef10150d4623087e906a136fe0ac804e9b7b10bc2188b4c9b7302745964db786924b426dac859222136c60ea838103b136ae347856b230629426d4c6bf0b89369e0338069079536969c18a51041a291a443c8b9110e10a26d1c6bf0d661f426cfc23713f92ef622483aa960718dc5814bb9977218bc5de4b038c5a2c0a3fdc01b0ff5367600e801102d1366e33f817903e528962cc8a248553116c21d82a89b3319cc3e1882a9aeb0d0c6ba4d898ed6314480b4d61a79a10a2544c45b1b11159e0e38a890acd323e37a87d298a331446478c5498a31eec6284d4b87e60fe41aa439b9aba0e6c3674d2d80ce0692671c6f1048d32fe09d842881cb039465d43c3877a100209dc3c3027531fe6968d6118850c166718c7f13b6277c6ca918308ce1a340fe818321a602fc96183b7281e4a443898c19060a03c485687f11b361adc11c827f050207443958d4b282a011c65f4d4b8b6248bc059804e9a1f46ac6f7810d1c99338e63f8d952306119c3469291017e34ac6874cbf997e3a440878df8997f04540838ee298ff47a41824c17802632fa2a3c0130022039a072c023003a0392294d0ef0a8d0e6e294802701c90c1607883051b2a305c96180bf23061a3486983b708ce07f40c1940f18324a443898d1703c2338c1cd90ad0fe21adc36586cd0f5a10a42208c3d1b32366c63f8045009a09ec6a5911d0a1e16ca63fc3051b2a4b0c94880bf2306119c34681fd030642b438990d3281e1fc436586cd1b360e6c67183b701e2305c35b81e11a2e1eb42148441187a36640e887a518320a04395911d1b3a013c2538c7e9b3b02ec02386750a16154c4134d9b918a00f26ccc27f1f4a011475e4c179a560cfa182c39b060a1a9c4b1c3ff07610ed634493ec860b116c1cd843d03c24a4405f868d07624b0c0fe83051a2e10a46c4813b827627ba182c305182d0e6e1da89631b2a078494880bf0d1a119c96190d303fa060c68b8d9907fa366c5a5839b176d366e6ca84670d1a07f40c190d3017e4b0c1db8d2b1af2277c4ed88c49af30ff4442c23d04fd0e6e21b88091b2a02fc96183b701821db467180f1067e2e345af8b7f10f20a2c6bc8fdd1f6e0e6c4424d99888a47e24f7c7ad06a90ed64b1845b27ce2dbc5db8b4b12c60ffc242833116be0a2c4f483b492c7460c3538bb716961d3c192845b1b122dbc4b18b5f1a5627ba4b1c0bf0eda0a2c1dac74f064a10dc4b14305876a0ef42148305249d305e1da83bd0852305c9274d9783be2cd2691c1851a4536565c682091669364621883d9212e363e86f89569b1b10148624d8987f24f2a4f7c7bb13dd254634589509b0b1a2c92f4c518f7231424f7d017081a404a153c433054e0d941ac89ee9ae71d3c6b94d6188d235826c1c42d06dd36063a783829aff1bfc38187968f5304ec3d44d7d8862205a6bbce4f09d2392a497c653125d35d6145843310e935ce3dd881297b30d0c1ed8bd89ae310d440c4d6d87fe12126b5d0b710260d7e45a887506be0ad2642c643102d22964528c850ea23032452c74d114907c622181f09ac334b41f48af298af08e462b4d59888610a22b2c6710aca35642b14d5f859e1ccc37887629abb009400f80e494d7119c0f088b914d620b26adc023003a03a26acc4a50b65355e42291e894d71d5c5354d558d6a1f4a6a9c5bb0fe117be338865d0a9217ba647c7bf191d28d62278a349aa308ec3af82d29a9f1fbc92f4c5781660b3a3d7c7af0b820d5261ecc57187a310a62bc3e507ba315a1a8c351079935361a1836c8f630cac12c845d21f9170e2e187b09a973964764810b2009352619390789a8f0d4c2144d458046005405b4d43804602da6a0c7c10cce052495e4d3f88aa4cf269ec149175d34ee21a85d69a7308e41434d13881e0d046894d378a2e162c2c04d35847202cc16948f188b223c2698c7410f3134be3f181ee92df13ac384896e9a5b0f941f38b049a5702fc17f92c2978b) (ReplayFast.packedGroup 6 0xe32073c0e7169502be00c80a9015d125600c86f1289d053e00c814f01490d4600c83510dbd08c66e28ba281cf2c841068b3e804f2c841038aae8033125400c80e7004e08c23b3c3270f391b2e14a832f06251b1e339884a8b2f1a2c7b245518d0a20ea24ac0e70929124e230883e89231a2492440218d12184200cc4930922006421d80210676116c8c2847d108a165c9618c9f137e517c285811d0aa209ec16945978032008419d843b08b611f41ff859723a51ae634684c68aa31b1c35c85510ec51b061f690868b1b115c19690fc8ab710ec88044c7908a461a00cc0190b2e12564ef8637132102e627f8428804f271437b868d2459006600c80218b2e25da00cc3ff067a02e42cb89df138a1ae400c855b0042115c88088c90832091c87482870e3e006435c82470d8e1d942c286c10d961cac3e985a713ae269c4f2919d12d2131c4a4879d05563eb44018f8c804302e436086b90042227c013402187fe0cf436086b9004200641438285048e4e948994027867a008400c8027237a12522adc3ff067a02e436086b900420064013843d22024b9c4789133050a1cac2d38495817a519a05cd23d235602e464f81aa817346ac4fa80b9092a165c4ef89c50c92156c33a8a1b19ce28742c881ab0e9e422422c8a270eee281224ac4950922157c4fc85608173165c4ef923d0b1a324436386b90ece4a1c91e89c5092612448359089209a420c27080b9067a4a1205cca1713ea006401380b9242225fa943d23d23564a1a648d23d19214a1e4fa8751142d4a163c48ffea47b1244249850aa21f0acc1558ffe9443115c8874597938a46222c6c58d1442165c50d458d8b0e163450b51bb887248f27b2c0df2375289e06f90be9403211449e49f98d8e1ae47b2876693af27e45008751144d26866a5842892ef25dc4ef82111342264419489d68af30cdc2bc5283908a07c285dc3250f313e9619690ba99cf1b1c35c84950922339c2af85611ecb19d43b249c581ce277c36386c10d72124c00c8491004e26fc4e292831f4a3d94942850b087610e42d380bd048e1dfc19983ff02460c2c13f52858d8e1b04880877ea507271407389df134325dc10589a0938b039c4ef92c3138a4a0c2338991281e275a941c21112ed271636386c113894a0606f92c2a4ff10c42eb44ed89da39aa939d0fd1a1645ea935c443105948b6869922c993f078464f526988c21a340fe9291077a1212933c3ed0901497622d8428a37b1b1c360868d08ce4b0c86981fd01be1dfc8de52598eee155268cc3551a31495e04c92558b124eca929c33d0be1493619e8be4a47b0fb4972523b8efe1bda916c6c10d9648a63f8922788ce503a911c68d0cb948262eb874d12d2243c29d51df8f72453a8d3c3ff03b5453e2189378a1df10d41499096939719cc2f449c581be1dfa099c0e92585039e09980e68c8f19543504133a4121b0435c84930922469c39540e781ce210c4e589bf0b4a039c904866f0d8e43bc2108655083627144168133107a191c195803ca1df19bc87749cba60a039a4e2c0210032477c05240e78d8e1ae4365868501ce1a7c3ea866d0fa21d8c4e289e481cf482436086b91396039c885c5ab0e55125e22d914e81cf1b1c35c87630032009c05b910b0016125c4bb910d1d5e039c762d223020e044c76252239ca204346f9510d81ea03ec6f94eaf9c0e041c75740e78042009c073852b017d442e91189e493a30cb488549cb8d82482435c85a50e55271624889c5139627443a685892219488e3a689c4a41f211c97d520b9dd603d479049f98e9a1d3c4fc52098926124428789bfa35626fa900c6890c2547e622c9384a3ef3fcc7bd82b31d8142ee22b90baa3cf0ab401f51d9861603a28eac463281d474e7d289dea3831c0c996430388c20c0a8d5c491092647048d591d189d6140427b903ea3971a2432e51c989be13a473651c18d721b0426d84932392137c8e051c98d721b0426d8491092639a4274872b1cd9471627a8e7aa38313d43958e7a93af277c31289d6a37b1b04365818d196546ee23190be892f125424b869923631a6c32e51ab89b6324636086b90e5513e627c8c9097a710fc11b8bd321ed46a64a48794a34f16ac28551a3867208dc16950ef8d0a43ba8d0c6b3273903ce0798076a1c31f34870519d886e1d3c3318816a32b1bb440d9218a32317a498585eaa2a71b748a9482b8cde20aa8c6c0c30d411a9e35380d514b946068c18dab14b945fe36a84f92549042e94192a480f700bc085807a8da700bc369943aa2fb13e495351739b4a365452e516d92962b0c8b2cb3522b708145c651578b5212da8aad38b0b4a4e9a415c43d1055454e15691aea2a31bcc85e41ed877207b28a7c16327ce05a289fc7510e9e2a8a89bc70b0e2e0a0289ac68708b207f2481c43f21c6240a305c60b202144963808936a2470d948284e1f8376387a88bc95d0efd445633686a0a227392426f8e4a8caf195c32685e6a21b422c2e8904c88ff10e477b847ea20f19c42f34cef803a33ba882c04126e2443425150f9887a20a24a8c45912a120ae424882aa17b19ac85e50f5a85e4a6c3b150ed887a212424150e186920fc48a950df88c61a3496181fd03062312868c62514b543361ec846ea1971c3c26850c18eaa4d8a7e1c75b0f9220ba37cc15d0df104be1f5812e9b37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f0a43ec6e724311aa620f887c825f01ac097421b8a96086a1afc7590d510a9e219835e84970acc15342218442092a461cc191185102e2058d12884b10946fc4d73886635ca6c0c3231b012a1e1f08a8693db10dc4f64d998d1a37426cad3831b292f662288bd894d7110c5354d8b8d1245ec14e86ca9b071a24365883c9abb1a2421e845b19ef21146cc84c698f7212c7cc4019a4f2006496149d3908631ea4e6c4430ec242821b8c66d06e108a675e87410006089e113822924b9271e36186bb221527062d591e4933b26744da49b18d921b0c79a498d805a25ca13bc3d90686360a016c02d26ae09da45cc32b059d09de4ed8215136900b601682770662157213bc457065a3aea016c45b108a10f445c864f01e226346ae8cf727d209dc3a0802c935f1a1441f498d83c247ea323c0d10eee1624789435d8c9e191a084c3ef0211030e29586a48053030c4f08029131a0fa42348685135e274c4e081e106ba26c4224910d258625cc06f89a9138e273433387b9063e453a4e3c6c9004a19ac2dc9343246d2706014899d931a08144ce49af805218a44c640c3805211a48ae4029a04626c422489e107be030c01489cd0cce1ee4943914e805300a491380290b721a24061902313620f7c4f086bb0d9a26744e387d3135e48441a1820d1b16276c33590bd0bce19740a092bd0cd227042a0920c938f2674014846902ba37348ab89da8187271c014c9d30c3e273481c90231362274c3f186c30d9a1fc435d801f0052030c0d6899d02f2384c0ae87d3135e48447b540c3a0461b0c36687f113c23edc8df89730cd647944e984310dee1db41939079018627028dfc6c90d86257491d4e13803e00a40f381ad03a9271e4f084691c2607440c6899d1b9a276c4e38667139a455e8ab91d8938f27842189023136211241ef8e1302da06344ce8dcd13b6077c0e8880908d2089411391d922ae27340fb87b907fa25848a789af111a233c18b8343000e0ea416e89a908ca271c186868127f1455e35d80170cd616e491b85e90b56455a709ce1313b60834913899c9c27278436186bb003e1b3434191bf0cce19a470989cd13821f4c0ae85b92492336c8a151bf87fa408c4d883df13c226bc9088343257a40ee0a081d4a0470fdc8114e138d06197c33389cd2492227c7099234a047408c8df89d2a047408c4ce9061207318944ed502387ee408c10689daa04717cc22681e713c211a436186bb003e1b3494287d3135e0f94908903b25122734335911d204617e48ed903910661a7a944c3e521de4a1e18b8dc8a50b435430f89cca47b1a143ea515da2ba26326a0c3431a81485e0f0921686bb117c1128229033e0d72916c225044e118c916521788ce22e22aec45b0ab947f62d587d48abb485c21e855d07f211f22aed217002e009400f8227045210f421480a5017a193c0018741105e47f432d86c30d761b343eb9451219e169c252855ca42f268c00188b9242e11dc6e4522d81be0c3290bc4390d761b343e989af24221b2435d8765214548463dd89e0a3fb005c00f8025016a029275dc227045210ec75e8ebb085147ee22c843d11713c5e78b89daa2bb276c10989b49c1f070c0e581cd1c1d38360e181cb03763832886c20f13693cde33691fa934727843a789a29d5f44347574f35a5021dfc05f4d0f8eee343a709c6c3003e4572708ce111c263ce42798f349c27138c2738f369c23384c70884dd1c29474e0ef868123a51a762d2869c99ef005c01280b503e233da8edd1d90b5606ac25f89c6a3b326d41048972a3a7145c9c351c38b4a1a928dfc2290ae946f62c491fca35708e413f4ead918a4b0a602c7cd2649044638792a8821309648434105980a04140888e0302123ab289fc7fd0fea40ca53ad13f14e21d3453a518b8b46164451f49f58b22166c5874313862627d4186513da39239a2893c01b002202da86dc17907ba1f8c22890da83f7006c00881fa87230d241f883908187189c06151258d0e2872860c46323150a7614e90c083f3118c06f81f8a1d30c644ab41fb8d0e27c406d81faa1bf1b9c8884f1d88ae0cc48594d9982d620f2687c0d11e39006606b80188d971fac3f386ce892b0a54365832f061a22c424a82ce99cf1a14423845b1079327e34383669923126c29b4c7b8d0a19bc41e816b107d31262d586a480f713cc03d450d8066015c2868254988f014c07d936a80d301a48ec4be3811a010c00c416b8e2620b4399816a952f0a5487e841505a1045e8cc91710fb103ce029802f01e5040e081811694db119c8794a278d063d2a50ec66d0b521a8a10dc735011e148200cc0190435286e00c90de92a300644a84a178032343a503c019140d221e00c8886940b00646cc419b8032066a4f8c01913e11b7e00c86de918b006446249f9803229b2440c019110121f600c887c8db3006436c405b8032016a4fac019289d279600c942493bf006489349d78032506a4e2c01925dd06d600c81b4937f00648ed49a78032470a3e1c0190f8524c600c893082d700640b546cf80321b3a015c019005526462459124845f450c35e85208197032c117497f952e2e0a4b7c76b242e17a2292c5250e9e1d345f1452598961d445f541cf839e25ba03dc525237e01ea4bbc0271695232663d8c471891227e2dc85e69077006416a82d1011a44f21c6c4230832) (q (ReplayFast.packedGroup 6 0x18dc4c7416b906205aa2afc4a50b4e195c2af4cbda49e279403580930d9a03a200cc46700312f6e23387ef17b532ce49983191b1d2f8e245848d0b2215ea511c48b091a19e42be4a1f81b6035c01549dd87ea0ec24dec6d924f517963b0884f0bca4c9a4bcc68d1345122624489dc921705b493d44898912242c4bc861d137925e64bc89d4939f0a2c49c4489891226dc4e7866b241d286e2d491e4943319b446c49978a3601824bcc489136e242c42393bf132e26f24a6c66f10921a82244c9790d0a19b434f85a9129a2864244862708ce503c4ea4a19891218e44c74a1794f61caa50ad2c307d636624a6c94d133d12264858489142a06ac3438a1094271a14508c66d231a1a7a507c68324bd283635d802b096217a24f8c0b10ec2468a4e1c4d109a61acc00884b6932f18bc4e74995896e227a4c9c613130b1c641cb494d841225d2244d35713c6242c244848d0e9a19a421885d712d2243c4c2853691cb23944a649858b32162450c497992f226124c4c421083624c24c2d35713c5260e232893092f327c4218890b091212344de89c30bae1d342cc934692e30c7c21885891309242e485899f0d0a260c4b885ab12f126163bb896493074b0c06089710d0a3d942d587d5260a489c502898313c6122c24689cf03ee18cc4b08993132a265c48987770b1215fa4b8c97512e216944c289c30cde26244b885a50912122c4218a6b134a02ec04e8edb0a063b4a4c2c9710b4a270c4c189e3086219a44c249f38956508a4c5c27d0a252616244848d0b3a1d349a4497192e226144c1898908ce503c107898e9313242c4cf43d586160f522bac34907e215d24c2c68512f31f544ea861f139d25c648589790d0e1f544c486330c3e25c4913898a930726144c149eb9092279e33782e2930b26144db89c90b4a270c8c4876d0b0a242c4cf8489091612341d189e3018219a43a6857f240a14da4c2c133136d005e197801692174d5c485469d8cda1a72485c9e313e6242c3428a049217242c2d5898393ce1a92485ca0f121626142c485951305261650f859d1309242e48589eb1419242e40481df0912123c246866911be242c99b49f393e6283e34089c893e7278c21881df0d0a28145078a110faa16ac4f984311012077c247848d11be258410485d713052846247848d144619a43a68a92941f2024247848d0cce282e46f8cbc940b19b48954a038fde185a4f9c6690412260a4f5c9eb13e319a44e149eb9012077c247848d11c2217c4e4848b091a4f242bd49e7908e26da4f2c68b2491278621c91c682171b8c27b810a87770ee41dd82ba87c30f7c1f083dd15d9277e7548e1293b7019426f927d24ee06024ebc32b04d5274e343819b03f9271e2a68dc0805b010401649c58eda0ed24d1c45b087a19d44d149b588ca0cbc87e49b1a35225a2132cb65157205245ca4017802e099217bc01705ed268e00b8cf6933b005c6ae4973802e360a4a8c0171b15006600b80189283005c5f141fb802e07ea365c0170d9505ae00b816a9263005c4e948c5802e3ab241dc017107502be00b80ae86a3005c1a84823802e286a3e1c01712a11d9600b8a168a53005c29446df802e28120cdc01703351b6600b89f08d9f005c36f46cd802e2312364c0170db11b0e00b89e48d77005c4ef455d802e275a114c017138906d600b81b4844b005c4a04223802e1f0a099c0171261018600b86ce8057005c015402d83021b8c98e402980c24a62012c5a70259005e01289b5002e157421d8228804b11a4099802908d200b40128017044a088c35d402d802e00a42348225044600b478b8281138e4c12016c02908d2485c220868d08ce005c91686c90d861b346e4877f080248a4420402992e600b401446bba76a2672012c0170d1a49ec869915d237e0ef46e4401f88821f5a00bc017067a005c36486c30d76007c01289a3141e208c4f589b114260ce419989f30eca1dfc50180ef0e9e343a4d8d3571e2e208e4d18a0f002e1b243618223242e4b0c4d89281023e046c3bf8a030eee276c5088591000a3b7c19c89f30566212c411908893b7268c00b89b11086284c3649281141e280c3bb92c30236047c06083170d760ce44f98765216a162479b8a0a935f1d3c4d449a393464d5c01449a393463c5c00b86c90d861b3493d9281244e062c3bf8cb29353164433185549347005c8ae8029108626c44ce498d8e9e15521cdc43f1b6d005e00b898d13c1089e23289ae802f005c4c68133805226d200bc01f004a005c0998017044e11e46954017931a089c21d847912e60cc435d86c90eca005c01280b50d861b341cd89a32415089e113898d0d921aec4d4800b066e1d924d4c1e113521d3c19b89e693530cc40f389730d921b0c35d86cd073626a4062820b13b6211c67e82269f870f948a74f6b88c6356279ac23b19350f161208a06877f0f141df84289d871c3c75ec06f22393aee930828483eb206c09040e580ce039407481f51bc90bae18582ea821700d40854361806a13dc1b0449586724d0217bc1e3138a334a132c45d052a0c341328443092a27140f182f6892b110c22e829519a645a424a4df98d1237e2709d10f1d8529b63468a6c89f313ac8e444f189e213e26fcc1931a9d27b618e89ec9ba3015c9384cff887633fa360c4550d81227e335889e9b9b11048704d138cea) (ReplayFast.packedGroup 6 0xaa260c4c114b13b4e2c8859b15413ab6288850b0dd212ea754c29905a901fe14a807e9c2727dc3654dc98cf246f26dbc9f900b52bd639c8aeb812614821f0caeb07c22bd2636c283274e143a622c03d107d2bae1f08aea834306840cc802a95d70fa41f28aea98770b4c16a826d24352bd657a83e7187531066368c450f7231026c6c64b2655172621185c88eb31d7c3ac80609173363401544f1852a22e2276d1ad09e213b481e4d99845e19726c7c4af220d36364df922a9b070ff419582372801320e0c88c829abb06440ea4d41869e356267bc41f183226fa366c68b08c642fc0fe81970d990d9e1b3868f22e644643534cd58a2e4fdc29b4c83830e00aa532ca3d040e2992627d3f500551e9e14082cf05a61b943d34bf387b63502355c06b00550d9e3458bf308c60d9ca0790bf03fa03840cb86c30d1e46046278211157a0cb421d82951e3a20ec11c8ab30e820b3c04c80b315761984355890f12d224049e18ac497e750643458bf3065210ec22c833703fa42cc23e816d07ae313c1088ab1156a2acc227834327862b142d183210cc624044b089690ab7233c4a4855b0759313e31b8a2e97e7489c6d54393871a49941c94a8f945a21140a54a2d94b628b46ae88d50295279e3d9827691e3210c0f848d59086279a209c7df082520663bb92248f3f1eac09e85c48d5f1d743ab80608ab71f743fc86af0ded14ae39187490f3912063bb91bc8297296c240814b0a56156c3cf86b1862e1ac23cfc3250f3d156e295814b062e3ebc40c452b94b6052c29588190296120452d88d50642156c61a48d594b6120440c829304162cca1e0c3c10f5a335240cc14b14b60c9c5c5479f864e2fca0a5c14b17691d1e3a88a248d63211c6b645658cda1a6432e4403a24e4772149c43b066e23c20a5c56509020a4c52d814b08061ac4599866d2312211c46c876d151e2e9c2c28b49018e4872358ca5b0aca0a4c0a58ba1108e33da201c84727e234ac7db8c4f27f5052e2b2829302960bce336920e82971594240829314b646244238ce727e21db45ae8ba116da052c59980c50805052e21a86690fba1db41d1913520c23edc060816d16fa2eb422783430f8249d43cf83dd075a234446a90f1216e22f41b7836d10320bcc17a814b028a1b743a38d828527159424086b114b60a4c516cc8317150a4e5c58431104641843428293174e2df42ca844907be11bc47488ed11d642dc4a4885d03ee2eb4258815b142217b439287b30f3628b4403429397424184149844916f90a4e218906116fa175c1ef82929907082459949758cce19a464146b18aca12045c584310d0a296c6c6820916ba2ccc225906116fa0f7c23788e911da42dc4a481f7175a48c450886b112ea2e9a6c6c43104122d745d08b330bae41844b68b7d10c2362e1ef82be8acb15945d94c4f8f761ee4627456594b6082c5998d5d08d2159424088230c5a2eb40ad91a69abb2ecc5c5821514b522be22588ae8acb2e2c5d98a5b04162ccc52d85a308b22d74240897d0d1a4b0c5be80c1089e35745d38911101a1ddc049862d175a15943a089a91b1a1e626c1c28f044135765ae92c301822e842018777174d343e4f786bf0d8a48ea600c74d0e9e3002240cbb509022b02358c5a10b2a31da0eec1dd0d6108860ee822090af077442b4cfd83ba4ad249bc1dd126d214e0ee8852890312041078a5a943303243bb840289032b042408b8a8bc7169450c453d8e9a14f2295c325169112062f18a5b19fa343c2f18a5b074644d403380c108b219b48c4884719ce23643b68585174e48745a4843b230a120429583bd0ff533f652d8ba119fa343e1018b3299fb0e8c0609189108e1db42018b5d19ef2a3c5d389991691100e3a6859d064225943cc84050806431260dc5090bcd2f8e3728a1694471ddc064921e854f42dc4048d7d2372190c15348af8892306a0d4c9ad115e06a24f1c679174d178e2f18bb2935f10dc4d745e39582084452d457987f215e21a2c46703c210f435c8845068a345c2f1929093ab199c8ef49c98f763f0a4dbc463218207f40c186cc9367110c498499f88821d0440d899e93570a543d8826b0eda03048de49a58e2600f4481834919c1267e1ca822b19e1263e392858f215525d639290aa923f129ca0a48a98e3222a248bc48f00c1236e34488da8f931a242dc8673104e20b43e488db882a106c4b9942b107d2306387850509a122a688e84d910bf01ac92746038e3e0ccca1845bf88c21fa4420448f8b7e22a2244c77708a64f920eec1dd09111236425830484031a2c361820083bb1a4c0ee89c8891716e42528cdb0a16056c0aa84cd005602bc28e919283bb19e44c7848f091612342c889a517c6245448b891d10be247c43088c103ba25d44d588db136e083418f8957133e489c34692c324f6275486980c102da26cc17983a10c05236e33c898f11b6267c1948a2291b7116c247848d03be114c06888db101210444f18939108a10f49ec49758cf226945f18915091e123467b89b719fa267c0ef820b11b625d440493b913c533f64c78463281e288a4d2c98f0eda1ddc4d58cf7136e33f44f189a503be267c9138a238c4a27524d2c8090b2219e4247848d11b6237448a896b14464674060853f134933f667b89b7108a1ae481a899f041625d267bc215041a25d4940899e931f))) (q (ReplayFast.packedGroup 6 0x11943478ac50e9a09b44bb919d0c5a25844b48abf1226233c48789bf15662af4344856d0132048c0608dc90b0e1db425e8bc522f6492455a87dd02da1144858426d870e0cd4562874d000611943448661087601fc7d38abd0c5a2afc1368099015a029c2b6890f12d2240455989ad140e27fc885426d9f4e10ec14a86f113a220043b1826d0e66163251ed17b1a160c42510c3f9144127d606c80dd005526863a68b36903f10c459b47a788ca1a249f6877b12e620f43f3877d08861abc79a4519888611941978295135a1464327800319a61d0405690af105e016c12187c50d9d1466232832f052a3dcc99490af015a090c6db4387903e14643d3836714ca131c1c38ae3147a2c4c56c8a23161d0e1e1b384c7042229f45388ddb154610dc53a831d070e4964550498d8eee0c744d747a78a32207c6ee895523f61e9c5ab8ba5173a2d0c21b87770b220c744c649559576081c5964519903e14641b3868f0d4e131c4aa8959a4522ac24aac3670c6e2abc4aa8ac4898f116c34481fd032e47e40f0843d108a0ec4263883d1a2e1f9c4d0495592b228ba28cc5190c6e2ac228cc81f23f6207c28c941923f203043d3863713ea33ec57d8b1712aa2b7267dc9f5155e2c0c3bb8abc959f166c4aac44f0cf2145c3bb8cfa8f4f47e422d868903fa065c50f94191832255421d833b21fa08e43d345198a322ac41038b228a33207c8fd8637103e2ab4567866108b61a3c562851912ee0a2c21b89bf24651466562874d0b36116c21d833b08fa26fc1eb82a3156a2b143308ab3086a0d0c48087bb2466259c4b482891196243c1b6862d045618d41678519013214ea567c45b178a1db43478ac50b362b3a919c1df08a62b1455a8ab310120d0c9794acf960625dc21d833b26792996532820b04222b3a916c31d0516114c28b877727b948a61088a4aa43b11dc21451fb867a4f0a6eec65f1bb9376e32f899d1bb52f3e2c88bce9bbb26746ee51a9813a2c82566c6350c6e2b3239ec73d0a41457611b8229234646a48ae51db8e9a1d4456e4bbf8e9a1d445df4bef8e9a1d445f749bf867a42ca122c2290d5e0b541698299137e09140305085a3b61842769ca4b013a2ce239ec73d085127ce33989f2961318dc31a862d16110aa642282a88907120c08f91f895db16245764bdd809647ea2afc6710abd14f6334853c8f230c9c5ee45a38f2242121c3c5a31da50de61c383788b9310fc2e450ff887e4bc24f0c45513c1274e22f89d293af10b487f497b852a275a084c45d02110bee07882fa86e73e9c14a8457065a334c21d8372822f1bcc08b424b9012092a065c4f70195139e273897a94e30d9c538481f903e48741098aba8b272c3c2c98a3c903f166c40f485790ae242290ec81f0b22166c6324d7d8e9a35f2535c29705321482414c33905a90dee94887e70fd602fc23381e1088643f453586af10520c54339873b06fe27dc1bd82d695db1ddc57650fd815a029c87e50e9937246f2576c75115d936f636181fc95e310bc87449398f761ee4578481f903e084c347916d157a2aec49c8ab0996710c46594939a8322ad41ef844b0a2e19e496180c1063e1ddc8de8939123a101443082be960710dc18e896495fb08a487b481f903e50644a5481f8c6e207a576c31d0f31207e6d58aff1602207c6de8b07129619e428b8661017e4b0c93d876d0182035c2c086c3122a42dc480893315da2b54581863502be09040568afd0956013a6dec94b0d12078405f9291258649ec57a86090cba19cc581481f8d1e212c40f894a99f70a2c18e8938903f1a240f08467258649ec06b86c3160618d42dc867315fa197425585212846195c39e881f19f52f76190832517b91cfe28f873e97c336f487f8be0a437067c3f78d849f4b1c3c3084e1388aa499a49fc337087634fa45cc93f0efd022634486110c261b2c0c880890276384a29fc43b065a0a5462b891b08ae14fc7d288b90e2e09b46a3893f00c1485e3768394927f0a6449f4315807a0c527e1c32d052a10ec7e1521190421d5c42648b99f4a096c45c49ff8fce352a17dc00313fe1d0417d520b8f7e2f5a501c1931405272e2dc89ca9a131b9468446498c924912754d2a31d512f163448bc494132824883438d871a43da902c297012d47ee8c7938f105d3aa6754877ea3b747c43094393846e0e4a8ecc2d50de21d8a8e4c50b0a22011c39484baa0470a14811827ea38f1f6c15d4d43a482449c6a151bf89ee14628dcc54f05a53f0e4e88fc305a146b601180151ab608026a1cd43034546a63768800a31b076c0e2850ea30b4ddc30847af8d664b6a32cc6590f5d4006800908521061e2484450858f0a1e3c842480190020b4a8aec23711ae43da062c0c501922b42378c2d50de20b3a8abd1690eb11ebe3d78428877f26fc1df50ff886a2e3a6b8d0ff1ae144ae28084f51cd5443e0cb8354980b19cc6024f738d121d5c3ae89f90d9645ea2efc64b0bbd269e4d38f72a21b11242258a769b1f1c64386851086bf20c41af47cf8f9e363a885c5b90c2201bc92f50fd8d8649ea870c62d1761431633a876486bf0d7c36545878cf2145c2c3857ca1431b3c4a850398c2a18440c888fe9327063434589932465408e375872a9ed70a547b54fc3808a478279bc4ab0a1d3c5e2188a5e9dbf012c0ea4edb809605a245cc8b90156) (q (ReplayFast.packedGroup 6 0xb44d5409f919e1d0a04dc333024500b69408751064616246cb8b3513b2113404d809f16fe0f7c9aa88e911da22d44868949056e0ae492a853b0f3228942958041081e0a3431f86650e6e1dcc01688f5126e1ed4209409f8646162404f8175129e2dbc43089ce81374a0459a844d1b2e11943a883230b12026404d8b6f088205d45bf83df26aa23b44a4879d0e3e0ccc1fe8287050a000c091823d0602096c06c888682eb1d4419185890a2e15d41f88dcd17662ebc332809f128a251c29e88b5082233c41159406813f1d44301879c8137026c04f80990d0211344ec87510646162428b89cf11ce23b44468913119e25243cc8a250f3a1dcc38f83332862048c5bf80c121b615f40f98063099205d442b49cf87ca4d524d5c5890a2e26ac34692272586434c060887917662d2c5af867d06461ddc4e749ab93562d2a505c481085a2474430894c93572d7c8588b34929b0f9415f493982a6056401546a3865e0a5461e89ad0b1b360c57e405f8672017a241c5b90b190efe1fb8d2484c30ce4130438d8d96123a130c23707fa0e3202fc26106920a6402f418f830a063c69c83bf050904a62fe8806807b2b0c094803d09062aea263c6831299120e0998847158a1d348f48482818b031457280c7158d120e3b480bb161e3baa18ac6e32601030e33788490d4500f62638129158600f455d8fd3062a1da418a83a301ae1a0c22c8c192312211c0618938862b1164341843d0cde212424186a2807b3f4c01e8ad90266462422d8ce7108e1da458987e7277e1d3c58887b921461dac3e884390d6a2aac18a403d82661da401e83351273476c4238e9f277e10e43b58939158900f609989ab23b61da48c48ce7108e00f49df86b522220cf474f8439127324e485149ab962e2b7456990b115d1131e0948ac31fa604a456184c70b6f25748c48ce7108e1c4c0bd87f1067a49a2263c12915862aec2638ce7108e203c3b491db157a162484785ab0356404483d84bf1581131e0998ac4835316dc505412995762adc5618a39098e04a4961846713662b1455e8a3f14e22afc335874d0cd210c42eb8969121e4cfc24c868703c206a451694190b72227ca11865d026e29ac049852108521b1435a843f0fa506a621885d712c2244c96180c124f6019c23381e10be619f48de876d0dee10c42eb8961122625c45178ab1064e06a455983c305ca0cac4d583e50f76452c7ec4a718cd21ee430f8a2d283228bc55a8327089221ce1ef914e8bff2bd437b453d8cfa4ffa263cac3147204a426384310bae25b4430874d2586257423389b324f6019c29e8971156114f62188ae5063e112c15f838307ae2bdc5778195087e29c2263c46713662b12236c4310a7a21c42eb412982fe2adc2638abb0d0a10c42eb89691292243c4b3885d0e9a19a40948ad112e249545588099052a0cbc09685ab03561c9456a8a250eda11b48bd87dd21ee201c3dd8ac8825310c42eb89691292243c4b089130e9a19a455e85170b1225c4340933f15620cbc09485ab03562b543b688730182137c2be412983be19a43a686810a2e2a4c2da84310bae25a4487925501321624226868512c2244c4468129018215f40f984bd02da17fc3098ac095ab1664392879494732b0c56f84c715f62b5451c8afe95f72aec26384310bae25a4487874d0cd22c3c92a8abc95bf2b0c57d895d098e457457f8ad515be36f44ae8adf258632d4580515d95762b0c57d84c7158625748ae8ab0a27b4b0c060922495972b2c9db4d7d817a049257dcafb02fd28e64078a3895f72aec55b913d101e476c5618afb0cd21da46be896912922ac45578323144a06ac2d583331ffe162455e4afba2ba2b54499896912922bea8aec971157944f62638ac29b7b0c7c18e8ad495972b2c5784931888224c2263d357158902e626380b88d171a2c6de4cb58182162465a50b18b121a049164c95a50245b24d2c66b0bd50dee23380bf2522078464a89f906f626927b9c32f11613776364884084d70ccc1354d47897a15ea184c29504b60c246a382289bb7110c3ae86e7105d07ae19782f700220cbc14a842105ee07ac9814db7a09613dc7434d0b8886342a6a0c3970255342e3ae8f3488bb0a5422e8d40947f16242ce8a3e99f7474489e4af795ee0f7c5804b0f945e02745574b079002108c90b4afb95da2c022cbc43f0b2d2b8ea16874294df239c86192248f7b0cdc3de47918f2229ba53ec46703c229162218349148929c619c915c92bf1a34233895e8ff7203414b839b0ff502e63468467183249ec96181e1087a1ae41d88d17017109861a4846104c1287e1a487cd143e0e52532c9f70fe70b1442587f2943f057c0ab819b143e493a522c9f704c30fbc2b4855d0fda0984843495584520bdc1a7807e8b2f08dc27843cf85aa0b4c21182970472066c1e743878b222e72136c38704da2aea1c3c26d070e25542cb821114a91636339942f0f9109b62c6863704da1a2c1c38463217e29c455e8a4513321a3c8c08a071589291613686370b1a2af41c38a711b561a2c23190bf140e29945224a7186ce2aba51ccb01147226645834a65933228ba07bc0f70f31281e35c82ff278512b625689ff8e52143a4bbc8cf03dd1636136868b1eca0e1a136c26d0c6e2ab2136c3870d1e09b44a5843d108a2aac353426d929603541c383350c6e) (ReplayFast.packedGroup 6 0xf2c1df8ac3244e11745d943cb87a20efc066844301621d847b98b35019a1d84058898717522d7c068877707950f461e8848f92fa2b0a1e8c0cd077e02c43b08b351752005c5af877701a20f2c1f283d088bb033405886270c3e2e645d785a70bca341a1e5c31f166a113406683cb057e10b41e8d1a316dd0f2e066844311ce430c17a828910510efe234802c87230fa44ab434f9d9202f435d8a28827f0d3c0aa813e854b10cc87882a510e90d161458b5e85bf0fe41d842a18b4e04aa066d1fb019a2e3214ec31d27a5099e1a292c283a70cf469f41278b4e049a066c0cd169505ae23480e6819b05ac940816b019a0c8c55492c316be2ea4060844b07d2117415f416b8afa0336066816b25022cd20cdc5a7094a50520b5c469005a0c8c5548267258603040cd887902d6489c14e416b88d200b4150927b2586035c36c84670d1a306443c816d01820b7c49c839126aa239c0b590c3186a074c37c8627184d0e461eb81da82d7239c861822d02d50b7e43c832308d230f49aa88e72186233c16f8819186a30749be8c1485bf322c62f937d18990a8643c92c301820c8c14ecae7162a120457c419ba586035c060927b0d1a078433a8323283225f40cd8ae7162a112c40c88bd11da11bc1eb863f08820d2411e860119da287c1508f7c84cf033459a422d8f9a09320e9c87902d630d430f8c3082d70c8c40c8c8b0c3e321a0a2c17b0b7d04263bb913c819f147401540cd889a079c234802d15520424344826703a62ea45b7868107ca273c47388e9111a43c406681f302da033c5bf81450f661efc5d785b924be441c3f384af214105161a1916d20760dba067c2df22d9033622681d316de273c47490f111ce233c1f28ba905b6276423481e722da1a240f480cf019a05ac5bf83430e860ea43ee87e122f61dec3be8145175e16e41118cc9207105161a187bf1a9a0dbc116814510a6229c129416b818205ac8b6426788d2079c8b6844d06462d7c301826716de15d45bf84811751099e301828b089a0c8c1338b7f089a362c53088e684cf0c8c5e2876d14de25320e9c1d30eaa1d6c85086cb0f8a123a0e9c6751dfa186c86287cb0efa25420b5c193077d054e1fb83d0821311340f38469005a0c8c8b68bb302122dfc0bc89870fc64d5447388e9119e22d486d83ad0c3e2dbc2078341175e31e40ae899f232d042623481e722da19d4230815303a62dbc220834907e2042406c80dd12720e4453387c502d61b3c843829d04ce1572084c44104b2042419983ca83a72ecc33f846903ce45b422689cf11ce22340e981f302da0b7e1fb82de83a70f94234916d0646030419983f706063f720a9cbb30cfe11a40f3916d089a0c8c5af871716de11041f886a317521ddc91288bf112607cc0b6815303a51c5e5af844d06462aa44a688e721861a8c4f492248d472d7c301c0d117510b7e16f841704b20ccc9fe828504fe1bac0b5c67502d60a7436443cb82d60c4203cc4db00f1054e230867502ba054c1f883cb26c21c6c3f4816b0c06171441687651066146c854463f87ca2bca301c7550eb61b222c6c599192115f623491648a7b10bc565453b82d620f2295ca9b052e24e21a6c41d0627108c1a683128a3307e420544f188620f641539408805b00b45d1448185161ddc17a88bd11da362a22ec77714dd0efe19983be851b0ff4146815321fd104e0538c8303b110460c8824484c308e40b442439bc60a3202fc481227234ea016c02d1719016e221829505a222c423289ad0486016c3be877b13f2193c3b2402d807a00b402f82610e9a2eda0fcc1f901be060c0c4822901350db619c836c8817212c044426184c24a0459a833906da212c5db84310cd2175c4b08969111a244c4878b7f17521a0492a8099013603046cd91bd138a2eca1b6c2e507ee0964a1887b120461ca41a8426184c22eda184c141262909865af89711751017e016826100bd0ade2c4933e84c34a0442588a50ed2039c19183332025017e01688a50ed200f4425805e81131a342338d1080bf37646ea805f10f20adc61e826101122f7c6c08c38856f0ff44c3903684c331545f48c3d19663052044c42d063e255c47490b70bae30346ba8c6080bf25f459a8b5f169642c45d4402d805a00f402f9281166a119400b86a304c2119400b86a31752145c2c486810a322dbc00b8b7f08860a5423286590f4e1a241978d0b061208ac11c82b70f661efc5d78673105e179c2f5808905961864281812c856f0d0c21682b706d90c26197844309e2326c05387410006484215bcba90d12231c48988cf056e45ec308876d1a8d0ade3ee8831177a09244da426188ca2ecc1308b6f135a0a3619782950b19098600b8b7f08ca0cbc14a8443068622440608c73061a187c3be877b175e048c11186731a160c24189882e802f119419782950886005c06e82f708ba45a412282670efa26d20bac22904c1017e221803d16be0c7c02f8b7f07be2ea43bb817516de0ce411b83fd1b3e3f5c38b88b882eb10b44a688e71226233c0ba8bb3244e2cd4340818f81a212020bac67d21b612044dc8b3480bf2d7c18f844308c22ea40ba8b6f07e20ce4522805f1af505d63bb8461063e10b41f2894d11ce23a447690c321e22524983871f06720fdc6b2818f1fae0a1c0e98fdd106208ac0a0840b06d500b601e8ba91696)))) (q (q (ReplayFast.packedGroup 6 0xc4c669807e862710fc14a832f016202a445f82d50de20c4c01540a98536036428e80a9012d26362d3812b025a0374057431381ba0c4a4c3c74d24a901ce12d807289f333ec8e884f923892566393872900c1164e2cd859292a704ac2a9812292a30974393828492971a3465248c78872288245fc32f052a10fc8e748b980de1d5a419c5b917ed085e05c88331295031606282169153198c56248938872384a16fcb33040e2b02161c2c30ad6042405c8b33040e082c52d82df0676491c56042df85be214e5a48bb5131a2e9a16fcb33040e33d456042c38ad6042416f885308b60fec1d8820b137e0d9c16142df8ad6042405c925305bd216e42d919c85bf0d9c16f882f905e2c8242bc94103b1214e2b580b91067494c06a482f966e263459748299f22421240cc63517051fee046802a8fb3198c59b47cd8b362f3a315c62b035515ae08480b90e0a1f341068b330f9a1f642b547e992e22cba2b5c20d166e2cbc218831f041a25c43bb898d1b8a26a42b58b208fb31f34106894b180a382a3e6c94b0f9718b486b8b888f7b18b45c4473181620b4a209c0ad082515ae3a0856a8e0b02e46d24109969e02e408492531646082c525410981722c8c1068b5281731cc4382810901721ef460783290c4a304a382c10901721cc45a78b5308b24f9c19487048e6302e40848731169e1ef69268b528f6b10ec3de473192b202e608480b90f6a1cc45b18089108a0a4c96180c112fa489c5b487cb189630fc5678bea8f9726343128be68f8b0c7440c47318f6a02e40848b6305261cc23dac0b90c6e2aca3afc0b106764b0c06b868d08ce5064345892b1a6a08e43af812d0502169c50b477d8d7e3412398c68d13461cc459d475b997209fa398cb71131a2da2354c7b916d508465598211149902e605c87310d511d5e45492c90ded1cc61fe84672586035c3468c190e2f24e40ed4393a5861a3423387311a2e42b437b4213a32e057421f83fd04260e4a354c0b9244e119c35493e70e0b189454746a981720c6e91387168173042418d80b88ad702c48d1431b88ce26fc31b8ab6845b2af4557898d158902e66d5868d08ce078405c83670e0902e605c822d0587297c524898d14ad08b61088ac5155e0c6c35442138f9a31e41618a7e8213042410992270c4a2db2109c10904262aca084c56b02121d5c961927b01ae1b643ad822d0c5a2d6a3adc4690d1e102a3abc213156105d60bd8af517f904262b584670d1a0424913897d258649ec60c80d7030624e40ba8756870f166c1c34757a586030418f86250903112c5d38b7d09022d22084c1090eab09b43ac41098eb21d5c225875513e20c7c1098ab5157a2abc1ef8af111ce430c084475788ce11a40f0868f109602fc94887130eae084c562831f02f61aa43f8834912051d6631b875a8eaf11a4347884b0eb20c7c3ab82130d511dce31b91f48eb302c494880bf0e261f9c3ac91a28ecb18943168bac8eb7189456046a9955e1aa455e475784262b123aac3ef17b51c6e14b922a8ad70854525821508d215ac1b387178c4a28b22b5c56b089611a43c8897d2586295c5248a4f0182120621784808e0b1fec93d46a98eee26ba1e7c1e108ce02fc94892c3079e49ea2afc45325d1123e354830e86b719c4506429d867a0a721acd2a30d66440a14ec29d17190d1621a88091ad50a9e25282a723250a765b7802d053a2eda153c51b0ac2335c2af429d86720a74940829d062e0a9c1f183d9091e2dfa153cb4b085a2d7c2258957054e23a214ec31706720ccc14e424b85161d3c404824a854f1d3c14582a6853b254c404842d1b2e039c1a2874f16be0a2c125c35b06b2092c14e434592a610b423788e90e9e0d14153435b90124f1c1ad86f88353199c0d446f999a20ad2357c56122ce12bc4cb46a3854e23a233ac41724d9195600a8011035918fe2c48b028c07047c961457d888a10a21e7cd17197d0f2e1e5912b1b6d0f2e27784fb09fa39b21cace8709d239e21c6c04b096d0aa60bd89070fb1088e0e58e92832b004c66540cd86721da2016c0cd05524a0c06682a901621d848d180cd0552213c058876107960b4c37a89cd053215f4346846708863dcc01681af071a088c53d8d3519ee49ec0ca840112560a121c6d4170fae3aa43d286f686f702b4382415f82be006208dc11b25850aa61e7838d019a0dec154438d819a00b40d783cf055229f4233868d067208dc22192c324f630641c691a304c60b444a0822914d60e5440e8a6c871b4b0c06b868d067208dc3ab875d1036208429088c3071a1b2c35791370ded0aa62be82a90199179638980608afb00b42aec1af22d914ee32786550a7628aa22ec01102c10f3e06682a9079e00b49409164879f2e341e78b6e87a329ac32e43cf87a200b41f1842d079e21e45af8b35063e07844ab88e7119e11743398b7f06862a1c5d984670d1a4b0c93d85b923962bd40b693f288bb00b41f1831f035e100406681651a7a0ce479543cf971a2e8c01681af18fe11745af8b6f079e0c7c225842d08dd0f3e06688ed12922ea419c87770b120c7c3cc8741166a110c230855d21fa067c3f78c3b079d15764738913166a2ea45d9867d0eee43a222ed15b00590f46102802c877f061486c42f1863e0bc2016c02d077e03340f8884517190f2e19c80cc805b0334154802c877f) (q (ReplayFast.packedGroup 6 0x259c4b488cb121e495499f803b0f7618945a48df9167a0d0c22893bb000e060404380a111f10a9e04d80e316410a964c98b20854319845a14045860e18b404d80e316420b0c4c980450c6a2d02105c5bb0fa5011602282a0821312944f3850b0222144a04dc10901360a9410583070c5a0b0c52683ff0f7646744b388cb086e203c312814b270237e45274109854a46744b383070c5a0dac40782a1086e026c161862502120a9c49e4109a33a25a4487896711961d3c21b8df902121eec19e83ff03b64e040ad8b7716f242c42b6843316a104265b38b69067a0ffc0ed90b10ada056c0848433813227a2153c8cb060e203c1618b6d10a62d743dd833507fe44049c093bd16f90a862d382a7067a0ffc3b282a0854b038c219892906d60c1c31682c308662dc422d809b03be2eac2458769174a1d448588b61066a18945da8df9170211441ee834307fe076c88081d91b0e3f540a0815b02aa10640b682a513ea2344686448b8c5a122c23ec625176910ce183862d140219cc4ce809b04164342022c43d067a0ffc880804503a626e2203c9df0009026e18380e3134610cc04d83ff076224a48ce89671196101c4178b22880f0ffc1d889290f7644041988485277a4e04593436b81c627e20cdd0c70055026e04d8307067a0ffc31680e313460dac203822b050e09fc38f871108fa06ac0ec806d226637e40cd87cd10b6189418e8bc288fb167c42d831d1645101e8ce8969116e259c465843313da1eec9dd8bc11bf218945e1436b860e24f442280e3166d026e183893d08b60cf41ff847d277a101c31680e301360a1c0ed81d902b6055435d89f5035a508497a8689106245247a5409b860e116c19e83ff08fa101c31680e3127a268c161809b0e9e076c0ad81550d76500c4fa8ce3284220c4054d13f0105026e115893d08b60cf41ff847d277a101c42287d908662f2c1ee834303b62f540a0815b02aa1aec1b589f50152233404d8bd1121e026451049b9850e09fc388913300da0762022c33d087a344c123801300220114a3349a381c60b0c592462d8c5a268a4c9c20b1491258e3a78bd092532cdc1058a5e90af2c941058a4c8ecb215c0ed462d860e24a43b2862d0e0a10cc87093df0f76259c46583ff270207640c98b7a92530b0c3168b6a91bf1efc5d84891976a187c5d8470592c60c1a315c1350359188e0c990d88beb1124866458793ea026a1a7c5a70c550c1e4c9834f1372038c5948705170a2cfc5c390b116a6119428b86610cf6077c060868f112224a45c789611012244c46f85871b9217d43b6862310960c1a448c34f13721c145c280e316522cfc5c390b116a6037406c82c316c603044fc8b290f7a1aec0ed81d507ae0fdc5b983431122188c4f98c828d2718b43498b888e0b26e4382413f830a04fa4dcc20d1372038c5968b21145e0b0c592834f0ea20c8c0608b2f13c6273c51f8e0a93c7166c47388e911da244c48689490b0e4cfc3ce84bd0932137c38f947c937326e44c949cb9472382a4dcc0e31472272a1a7c0e3069e36924c9c0e31b491a5e1a183dd11210d3e514869701c61a3c073834f16a626e434b870581c6278c349cddf091620621a7c69701c61a3c07387051b8a0d3c4948969121e1d443498992869f1a3c07180e70e0a37143a8834f13c528e66ef8635091606aa1a7c333013619cc0018ddf0b72472c047834e9453038c34b8b288917169c2454a1f83ca28a24f3c4a50b4e337c28584cd0d751a5e071868f01ce08344f38dc50d2e2c8c51c8a1f11d928e634780e301ce10bc161894d04cd1a5e34780e301ce1d44161826713c628fc51c86970646273c47689490f321db447388cf041a2c9c1a183d91bbe1a241998a3c947f08342248b27147337e46ef49e781c6083416182670d1e039c4f18705164628e447490f11bbe18d42dc8df90356336c5938cc90282279a51cc44b139d1c16071870513f128be3308b2c937326e46e249e38f7a272e071820d1c15264e04d9257170d1c162d392f484cf099c5b14623966608345c54267841a2c92071c0e304ce0ca451c40e381c6119c34682670e0a07841618623258606346fc85b90c2646b460b8d8500d632f44f780e923960244339857c8c47099c51c40e3945e1c1407186230956208a311c7052586188c2dc89928c47099c4f186231bad038e38282672586038407186bb139628e631289e2945f0b0c222868f10960f3a514c6710cba14741ad44819a3a04dc89042678e0a18949618a29018225f4517848104ce214a240cb4917160c642404a2f8e0a1894514928116b928ae9bf88e69453504406d80d70d7606340ea4a218ea249524f1ca2d04ce052a10aca4d042a2d8a3e5c6f702f63462382d2270ec919de33b89e285870b0c3828dab06ae1c1410b82c30d1e3252382c7cb0e0a0d5c94080b8943f25245768b2e941b17cc6ef49f98c6a06aa3e5c7cb21ae382a4f4c1d90246036464149cd82b2076a382c2c306ae1c141618da5138b4b0c1fe86f08f97081c10682c3156e0b0c10687ca85873c741ab8625058526e68588b86936b0d5c1d8884507f6085c81a80d4925346745c7426b86660ff41a482591a4624a46bc802b01b20a6c13549af88922f2a4d5cc011815268e3168b46933f1ee45c44997a35236e45dd46f181c2038c38b431388ca26b421f832f0162) (ReplayFast.packedGroup 6 0x11945e287ef07a90af615e82c285bf395407d8efe85870df481787fd21310af63d987f506fa200c81842a7906a1fbc6b040d98d120362152c11902023c52106c2a7041a1ee415242a78f7e1eec1048bd6854b08245e3426d80123622133c00906090916004848c848742e4512422d8d0e26da10bc0c70d2d06a633f81df101206a210acd9b1a4e0ea2108cae306fd08361048bc8840f17b486e82808277044c751407d89b601f2093ca2b06fd02e63a7874d17e1009e634800985860024013812701724a0410a41278012009c13340d5952249fc54540d185ca0182064ca4701922c8a004c63706ae009c34780d1001245b434686251eca49ec5608ab102da067c1f080d5085a112c15f831f156a2af447388ed068616442ad40d5804e03440048ab681a3009c3478dab063645ca022c6891a9d00ee22689ae804f011401d8009041a4a04013831301aa18dc022803b041a009c05880d1066a334c21d845b052a10a41a082cf04560b543a09283001222a45628ab507ba10d43dd8d7081a3116c06840278076011419a93c3004d03561038ab2804f0b0c01d804525020024013804500764a04004820d048a0cd43a780030c6a06ac2d3898d025a005431282df0d12170492887730a26441c66f8cc310fa471a01dc03b06ce011406a843b03c201fc346845b24f6306409d8fa6807700ec1618211008a116c06a81e10d1a49ec60c812708760d9c7d3807f02770a4c27f41278c6e011406a803b054e04ec1368126827700ec02280d5054e2b143dd88a9155e462c09d83250c6a216c3ac877315722014a0c8cdf06122ad209dc03b008a03541538ac50f7622a452187731476506466f8a3702760c2206ac0450d1e03547d383ff0d4d035601d80d481a30b9406841f186620fcc9de8d3e82770f7451b40e384b20d42068c295065a10ec4e88cd322ad011602280b901a2002407182070485034602280b901a226d442b404581a2211422d8217087a0d5c09d80d1008a06bc9e1833d01a9011606893c3067a0344422868f008a07c415285b101d6031478c41f18076355c06840c981922cba09dc6b912f24a44106871307624f0c93d92c3079e0ef409d83672296356415e90f8808b0344422868f03e201143534207840e2c92068c637045a0344208833b041a18943af8ac0867708b41b381278c4a052a068c411156210cc208822d04860354106833b0162334c9ef89611226189416f868901a203541068abf069e04b2068c0d5041a330c28a80d1165e19e42c887770b022b34060812681a319ec55e80d10b2234a2219c24508234464116c03b04590eb61458a34845b08b45584245848a2b1217ec65505f90eae32a8ede865f134c13bc06b024509161038b368487038c559420d80121d520fcc6d902a10366418861481371a2492f4087845200de19c812c802f1ecc53f40098012446401d4009810e026c6e28037165219ec0fc800916a6005c01b800916a6021c594809b1b8a18945c58b870d1200ec221867b031e247444a855f02da1ef440c925f24920ce43f387eb099a07540aa8244802f2e3c69d820d12c100260fc8087006e2ca433d809b1b8a166c330868f08ca2e1c28b8017171e212c3a68d3b0c4a18d43dd896112d22e2c48988cf121e25243448f99076a15b441e8b730eda1f74228834307ba4c542bd91bd0f320eb400483aa802f00dc232803b052a0cbc0fc83570886005c3128b8b0f4e196406c87bc83f300dc5b181f90c4a15aa106c913031e2e1a0fcc03716c60a3401d40378136021c6e28661041a07e45998243006e2c8c225831f060e27244738b3712262cbc01d84430d12166c28b86790eee15ec70584bd0b723d2c30983390fce1fac0c38410806f021c04d8dc5041a07e41218b330d12166c4cd868f08ca2cbc28b867908662cdc425874d24fe18d43dd83b51f3220f44b0896712d21db459387dd1226233c465890f129215ec3ca82770e8646f42b686fd006d10ce106808703f22ccc121803b08ca0a54197835708861e9c00b86591c160366219867301b2037417b86bb1ab207543d485ea88670cbc3448c73024620c405680a719061852121c20d166600ec59282430ad50d36218935e83f3021c506405b865e119411889ad00b627d43a0875d069a000c8714087810e489c6f040878076489c96180c103f2021c21986770c4a2e9c5058b5c8137026c23e86928137122c23e85230136198c1068b2308960c7c4e484b086b7287c1ad44b18a4600ec04d843108fa0834597848b16461ddc18f89a90e8202c48d18b24891711f401d80b1065e00944fc447d8a4610ce01d809b101e1a3c28c43c18cca1632178c44b05e10e1e333932086ff10b42fa407381ba01ca1b5c3fd0a710c1e216894c854f281c96142a58b2600f2150cb09161508c605688be842f106c29d418183c23daa071c357042d02ae055871a8143108c1e0409b8d1e026c0508231244e18945d040a181422e3c1068b37244e11f2050c0a101c6083434940e39396028601d87610162110c7b9884f01424b0c93d80d701b61b6435d84b117fd02861bf8467282e489c4be868d0efe452c420409b80760d5c0438dc513e22e3c1068b36810f07e405c403b8136038c15280450e0a0dac26d80f1013618b415085c705860a9c0ef8b3b16862d141c38b4d0e9a202469d843512c2))) (q (ReplayFast.packedGroup 6 0xb416281e1171e11841a481c92502240c951852b0e9e3a8233cc1af23050a7e442829f0055184e1f48612847f08fc48b43c5887e10a444383c5015a19e22d1c5a320021e2c3c99092848310fc1bd8241106e36fa33cc417180519de218935c8ceb13d447989230be9120e2dc866f0d0626243e484830cba1cd446d86cb0dbe154438a8f4a8013002469e429d80120a72016c009005900f6004803c8ce7002462846638012365a330c0091149196600487788c77002443c463780122b6a31ac00917bd18b60048c388c4b00245db461380122a522fac0090c7517ae0048c5a8b9b002458d45c3801231aa2e0c0091811167e0048c7c8b3700245d94593801231ba10cc009043116460048b348b1b00245e6458780122c122c0c00918e115ee0048c628adb0024579456b8012310a10ec0090439156e0048b1c8a770024561453980122c7a295c00917e914660048b4a8a2b00245c644ed80122e62269c00913b113060048ba2896300245d7448d8012297223ec009191910b60048ba88593002461142c380122a7212cc00917f106d66d190ce8333026424c85e902b605542c34161885a0b4a071c1990f620cac0b08d0907260b4c13d80e282c30cac12c8281036a25ec3d881990656109421d829521ee334c1619431080611f42d8823b047210cc23e85b104b2466c0b0848d274e47ac28182c90b72289c4b790bc891b00248f1847d0b6200f457a825905921a0c2878e0d0c0e1974335869b0ed6068654281a088fb037c2d5916c880706ac06f897e858725ec3d8832b04b2136c1f582811f1613e20dac1990f620cac212843b12f60b0c11d82390806136c0da83eb1f1613b2201c12d286246044bf8403086703844e9440384b20b2491b887a85931dec364919b1a5a19d2161c32b04b20a020dac5990b1e2e720d0c4c11e890666004897b011a1ec457a832b04b210cc21d843f05920a0413f913707ee00f420180dd023a02b411481a10e52037406f841b0ef61b3c36486750b8606643b5941522e21a148b641a181be105c39586e9036a068416141b587d611f44188675036a06ac0e18e1088fb1a948b6440392f61ec4219843b087e0b241958259050209fc23e83f707ae1c7c004803d0806083c52f44038eda10ac24687bb0806002401e874d041e2952246ca4d1a922d9a201c009007a10ac409896710ba201c31487dd029619d40cf840288fb1c7c3b68b8f170a29445b186690e9a16744d88900887b2e3c1028b3688670cac3d8897b04b20a5421980dd12a910ce8938d4523c220ec11c842d91ee1b941404425852a357c45844118fd629e2205c683140905460968125066605421c9c6e511ed0e3e4ae872c86fb11944364305846e10fc87b852b25c50b5e20a9308849b00245af421380122dfa0c4c0092232365493d818925860db421f823701e20c1442582131036326c8f6421384261a34961843f046e0ff4427824d071e235c8f089bd05ae024c410842486db489c6ca4367a5020024016840a842b05e444688cf0429090e1d284d31b3a0752103c66d1435063e830895d24f60e4c0c18206810f00240c78bb3031e021c151824326ae2db45da90eb1665063e0048087031e00b41ea836686a300241a84367869e00240168351976e43ac59a434f80122dba0c7c0870546063c121d06112ba49ec1c98183040e4d5c2224207a586119c0f0842913de1f2a0c7c087031e1a1410382430b522814982847d089a36044484243810e063c103843d010e063c1038323089a273c476894904864c142d5861f173e1d1c5ca4243810e063c2268d811122081e34285c70faa4d5c2d485ab040e113423e4207864636044e78ba5069e23b43a889491449063e19183670d0a0a8c3ea93570b5216ac5b88b670a4a2d941218932827f01ac964412988ce1a1c35d8239040d021e00480871766021c19d8bb506760d44043813f12ba4184457868716ba0c7c094413f976a1eec1f2842d16922ccc34281df089a04a418b831f16ba0db45d38b7d0d0204fc2c285a90b562e845cb866924fe1d3428b931512d22a4c0a0890f0b6a18bc29b8bad09324b1a09fc8090faa04b424a8bad01322e844ba83870e9a16248e985cd241104a61f289c921de19a45d6837d1741021e043833b1122171c313834e810f0d4419d808707aa002414e8b4b166a04fc094861f175d04fe0048627173219fc2d3889d17462ea4480818f12c22d7c46790db06da2dfa094c009089a0f94095812d018202b405893ef113a2dfc4e4813f063e27d45af40878d0a0d4419d812912ba10cc24580870b5216ac2084087a4f6060c0fd80868917187c5a3443392ba19ac3ea89c10b521046219844b082104a6246876b087a122c094443d8c3e2cc2094c685087a19fc22687bb07ca1a7c32f8901139225844b38317111a2174095812d018207cc094871f0f1e1e4c289880b2115123691e848b8b5610f223ec627165510f631381aa8867189c5aa4411863e0c1c1c188ed0e9a25245ce898f17210f56940840a86a32db4004835116dd081e1408207079f29ec91743518d0a0d421bec5a90fa90d461a883678c3e2daa1a8c7d50b56189c5b2434f80122ec45cd8bb70cd60d062d5920c831f0c1c477818e867700249ab802c841b31041068a84863720c439f86ca86130c245e387b917910c263dd920a8587) (q (ReplayFast.packedGroup 6 0x3f543fb900e80bf017c19e8459137e1bc40168625069e10d43dd863f03321b7c3a7831d05161be41f9822b04fd18fe22c928122361d7c29d86290b35017e19e8459137e1bc496180d7018200b4312842d069e130444e87771202017c3a685890c7e25a433e89490b361e543e1871f04720a0231fc625085a066431f84c08e0b0ce44dd46f1a502093236fd281049a07ec96180c1249a10b436f844f04251b7e3a7843705160c743e2834f117642dc64283448db349fc26046518b5604b21cac39509fa13ec2728e7a872b0e5428084eb20d118b63108777164608145a944958c42162424a8b2c8c432cbc1028b868b8709940d545b78c9619422c0c4611bb914de20a8a328a5f19bc6ed451fa03e40a42978ece892b08145c2448b8b1225921e8c42707a10e8e326924286cf363491a4297852e029c04b851f23b10a66342841f052a0a64622886c85531bc486042418482119c3468a7b245e05d2120d367249e135c03788ff0ded04a6094852b063e18d2100c6210b8507ee016862483f3160418f862c81570e5c8a184d101560044100418f863e0932094c31d06460b22044c0890d1a119c9618c1901ae0d9c09483fb0e2d04a696180d7137a4a044be892b053a04a40ed804904fd04a61ff83668113030c094808882eb444c27b84eb1fbd04a696180d7244e07ec0438939276104766bb84eb0a023fc2044c2070186022419d8b8f01721da41328129142a119c343848b02ea180c08e417589d63a2208ec0c30676022496180d724f625740fc9061125635e4222818e811302242d48494811304740fd927b030608a496180d712ba489c343808902ea1a6c01b4175a4f6060c961846703c209040ba86f68483078485693d1109904a62c7859918c9047634387d503f641844ae92c324f60cec495860301ae07e408e82410251099627680c317060cec1548ab909da14dc87283a305520f04225831f2586030491385b70eee1b6462e826517f629bc6c546d988960c7c5ca86670c3e1ee44398c588b6f31dc30f8c748a6f13b415480c30a6e00f491390d7010d14de10384ec87470aa4276906115710aa65c984ed035e0f0418f927b08ce030c1f482a9260a210c498860325220f0c7ee42a989da0f045cd8971040e2e42132c4ed12ba24ac0618b0d244e0dac04340c38a6e1c941d18459137e030c4ae88472312047c9df80890552059462488c904ca3d1229bc459137e030c89a895d0b6e0ca4423918919ce1cb489293bf05521c4c26c86b502ca3124259872b09f209944648f3e87470cf41f99174823f46246e78ce6818711641d1868721da047c06143c18a6e0f04364c207007914de4ae86390a6e2d54347c68723f914de29b895d16b514de30f853707822574347862f15c11a3e30f853712ba18c45aa4537878216ac29b92350cda18cc01e453792ba2d7228cd1bd227249fa1e0c1fb12ba1a1c91392c324f6035c0fc83c10112211c28c85ab0faa505460f804b2762021a28cc95d0a322d521e0c61f0a320cec91381fb12ba1a1c6168c37184a16ac50287d523de50546158c2f184212642c483c08a331464913853712ba1a3c1038c2a8d1f2574103861f185114de28c922712ba1a1c3ea85a90c4e30aa28cc33b244e257428c8627186d14662cc852324f6257419d92271172119c83086870e9a14642458b5d097e2d6228cc4670f5e4a8c37b90ad10b21d8a245d06b1cfa140427b9073079e41021e0c74d0cca49fc4b4890f267e187c61641998a32066459086870782211c4a18b4709160ca43198aae8917122c5a443c1967e0f045578537041e292229bc199164214645a28b3f12ba2ce429b8843169a25c41038b428a6f06645908519168a257459c8b3f224a2d0c4b88536878314641e08537a6ae2d321e0c1991642119c28c940f1692418459e83df089210c41e08d8b08de2ce4193895d14910f0628c819916421a1c47490b724fe189c5088b428333146434781991492211c36c41998a321a3c0ef8685108e210c59f8b4d101206645a08a050b561f5434f8b43168e197c93f874d12c225a44878b450d02162466a41998a321a140cc87d50c5e2d1a0ccc68f0a32210c5a68809108e2cfc3648aaf03be161434d85a916862d1493f874d0cd21a0428b897112d225ac46e8b39121e16d41e0853724aa06645a3468f8a321b7c34187050d1e2922382c51912861a945a385ab0c5e2d0236fc51916921a144a1848a8d1f1a3c36cc209167d1a3e3648aaf0a321a3c5a1868502664fc43b48b4d16761d3428c87bb2146250c3b5468f8d1e1462364c6c90c722d02364c205167e14644238c490406292235cc437102e1a5e33384b086b30cc41ac824c8d272114133435986620d640998b6086b30cc419b835916711a3e33692fa86b3211c19e833706621a3c075874f101e46241ac8f2114962c8c0638b588d1f203c343845912221a3c88a87688d1f1d3c7758ed316ae0b8e33682e28cff19b432e467996861d3c5d240dd977e258c5dd40af8cf20cc4057841b03c23a7c35340af866219e40f1841b03c227d406e80a51a7e010c0578cbb234a00f233dc85919cd19e620d91008cb33cbc0e08e50827704ec80a4613839a072c73341c9839214ea2aed1810aba15ae4be91728abb14541ef8212839315740d7865907d20f9c2b586790c2600b442592910fda) (ReplayFast.packedGroup 6 0x8c0b14653a4be16e48c246318c62030a31cc6391e1e03ec7434639822a381200fc82d003e209a300ca8f145a4fa40a545ef8b72442c92f818706b517ae10489a11659172e14a843b08ae10a22b1c66d05a645542b140d18c3603422e1c75127d5168e39e865c8b3f143c1ca85a5038901d603a80c28b0f151466143d58b4640042c383d48b3347ac91a4587a0021e1c3c6900c884733cc2118ca11d5515ee0f081dfa3c6077c528456b83b6383c01e455d9b5213e209cc139027a14c227cc0c30e56134427c453183aa161a10dc21b0a42024c0914513839606ec71344ff8e4a030a276c1bf237e3d5a011c023003a03ba1e5c3cb0a26030a25fc599018511fe29889fa831700b40c5437b86f619bc0c5445fa4424aa41864441897e030a157d1f7055e3ae41568ed6855f0aac1578f9a884703fc07c8dea872b14441ca80c287e3147c765852d1d990db627c80c2831712340c586932305062e220847f06da0fc422f86012826062c0488da7084603a21b6c36d08fe2714126436d86da126c246821306420b6c1338a8f0aba1f8c276883109fe062419f44ff891a157419083fd1fae1ddc21644ed85b612340c483fd067e3f6a24dc693091911fe67a917286db12341b69227076245ca1b6c3fb06d911de24d80c288b7024c35542018e9e0802201c639018504c609885ee833f067c65189e5130a36121c3c337046e11fa0cec5b921e9033e0f086851986065c0ce8833019d0c4e189909b0ff2429a189c7ff0fea4272180c7510b3a42ea16fca4d013a2d9a152c997148d09c632986a0801314ec004834e83571cec4d340c3835613b40618b9b0cde1a1c35084ed0186210c5cd40c384e22e0c2768847054a2cac0618b971f6e187c5ca42a583ce06aa061c1ab09da1a0c1388b83142247bc2d780c309d909c623485c312fe13b40d5868721a62dd42248a53101e439419383df08de23a485b8a1324fe2e42132c66d0b522362111c3b7012d07be40a8a5e83bf081452341a3896e454425a40db8b6e1842050c0a10772036c0ef868900da24ac414813d0345077e0ef83b900da09c423283f901b609d41329241225a068c01189ad054a04ac0f780b5260a4834087866d007a1da453a865904461e4c161c1cb1d110a961dc826501421a2413a83b722f6183c1ca8511035509960ef83b901420fe406d827525860edc37b860f072a144420192c283bf036c05086890772077c22d885104e247bc13281e11eca4b0c24683b70602099c37b8477197d09961dc845b10a201b489781a303c609941db8301243a20fa132c12b0d4d077e06d83b9080106068c080ab22d9036e050868904ea0ee403683d7244e036c13883ff07fa0604307926122f60edc09581ef246a48dc9828a050cbe1dac0ef81030fea096615282de83bf29545288a4703be297c5278a59149a295c3a683870d02145c2e58a9283df04ac8b94181872a144491381aa81b7489c8998f9119ca0e540d540a1a44209d4288856b077205b405081ab260a1a141248265029647bc5ba83d70fc607bc5c188d311d6234485b83d708924394237897f064e1f541fe80da81430ee40d5892b0b3e0ee42f5816d07ae09243f181ef0356099416182670d1a078446988eb04e2119427f82450af61124193935508de096421583130142060227fc1e100da0ffc23b8ca509fe44ea31fc465272d15ae13a839487c70a8c3a783251a2907c60f8824c86270c4c089811520050c4e72b81191d1d0bde5478266852f15ac8c042318b560f8a02dc43f067208c42328313052a016c4d689f5061a0a5c12d82f6878b19a44c3887124fd0bde17b83c48c7749ec03392c28b830254214448f88ca1b3c24744238846333206fc0df0b8218de0f8861d84ce12322e0c0df12fa46022d3c36d2305135614384d504fd164e8a091428b0f383401e4555837238621f1c6510eca04aa19ac3f3066a34fc9de848487ab401c3c1900886f719bc016434984822652175c70325150b1637182348483227c02590bc83431dac0b281a083f7067c887412997e6084a04ec09d033104262e9867481b72a0454c9097153d02ae06d8241098207ec055805f250204a4378844b03321d3c21892c3085a030406b87770f8a42d445d88bd0b0a163c85b88ed04ca1ae44ab8109039109060fd86f112e210b2100c44b05161a8c57841d3887e0b4c58382ce815702ac02f802d03a60f5401e41d383f64a0405580db035e074c31d805f0392063c44e843126ba1d3426041d381b6119c055928103f6017c01681e112fa00f40e9843f069229920e9c431113a0934260834f063e112c3a683e326b9036e02f85148157017c01682c5067202c434684670156017c94092c301b6035c1758587005a1fcc19c87390e6634d4015868b21e6164c338820081570ce4058812d25020ce40c7805f005a169c1328a15058a074c25880ab0e1604720e9c339016207ec94085a708ce09942c2824d085a1ddc175853b2586035c0c784310cce18742aa859b0e821704345821306f636441a740aba50205ec23380b106724a8c0e986af04ca02ac120811c8b83017c016884b1f3205da175c0250111074e05885a70d5d017e22c802d0d1a4a0493d92c30de2017c49583c9283225f40a281d307e621044df833d0876241c17587d303f618fc2e086290c6d18fe3a7831d0106))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe47c387ff1f0a20147bb871f01b638b47bd850f072a007c39b875e836f13647c34109836e0422112c5d3036e136a0ebc08d23ba1b3407441bf8b12295a0aec2f7091903fe3418cc281b7089427386270be603fc2ab80db1e8e17ec7bd85071c5a075c1bb8f7710063e1498290df02ba21f206dc0db1c5903fe2f984f70c4e18a401e85a5000a148c30f85f3037e3d1c2fd8f7b0a0a38b47bc8055006a127447e886f00f203fc0888ef2837f189c314803d0b4a19b42f981bf1f0a200c7bb83bd23ca069a0dfc70d0b4a1e9437380610d0a4c1428d869d21be1d4c41881be89cf089431486270c3e17cc27385cd007a129433885570e1a15bc7a385591eee200c7c28755229515be11284e70c5200f429186270c3e17342528f791c5a00d424e88fd10de17ec02a8f7b00f2141c3ae4559a2d60ef46a985e68aaf17cc27bcf8724de17e47a38ec31ef5139e1128e2d0be6007c7bd870f09ce49bc75e8f4689cf089471685f301b60ddc0ec42258be63dfc3fc87ff100a3e1c7c28f7725820a020dfce2d1f061c342f981bf1ef617ec00f8f47039600f41128f790a12156400285571d6d089601a805906c201f47c288650f4a03b439e87f0837f3e0c38685050a0e4884954911d09b23de40028f7104fe3bcc18880511e8e15bc11282ed037e2b921bbc01f1ef60ddc4608f7886ef036c7a38055003e3dec387822483af036c7a38055003e3dec2828f790e1e075c112c1af07ee0d848a58f8481b7007c26c8f7a803f13ac06d801f1ef206bc1128f470bf60ddc2738f85098a14243ff8f7e898b016400286a5022a13148db800089cf007c7bc84e7044a036c94f81d889cf0754112c0db003e3de402c84bd035e08942848f7f0baa1bf4273859f1e4e00c403e8865236613243b085f31eee45ac96087131ee213dc7c144e7844a007c7bc850925aa3dfa112c1af000a139c0e88f77022a000411288031f09139e00280db1e4e00c47c488311f060454273422581b6363c00f8f79044a21948d980ed00b21cf467085f306ee1314352473d87320f2439e476187ae007c7bc84bd0a123dfc2ea87ff0b4a46347c2475d822a00122eacf7f0baa20147bb45d59efe0ddc2f980db05024b0496a437781b6007c7bc8059035e0ddc7bb85d50a1220147bf45d59f1212f41ca86e9098a241449284db1006171c3a38f84898b132438092c486ef3e2406d801f1ef201640d7875f1f0a1d74262802d06ee19ca262c1af00b2007c7bc80db0ebe3e1424684c50baa3c9c0258115020e03ec0028eb727323bca262c4db0ffe24847bf91b30a1213142ca80048ebb12f43ae475f897a1bcc3a3875d8b8e136c49091b309921bf43848f7f1ee2142429547478f4a1d1c88840db803e3de402c81af1f0e17e41e3890512121ff43fa87f9124a21bc7bb8f851efe136c28485c7000a036c2d8c5b10eb3045424645b181e200b403c876b00620e1479340db803e3de47c381af0ff23dfc28485f9078e24244378f89097a036c54780f10001036e34180da803f12f40d784990a1616c42d5801f1f0e17e41e389050ffa3e244928f77151e136c30b85d303a23c9a00fc4bd0932143c38685b1006a01640d7872906c201f47c2886510d61e948d9892500c21d6426484db0e02171c7c190df0e6619bc418801e8eb317cc2fd87f11e8e0fdc3aac3c904fd16c601a8059035e16c447e886f00f91d1e0c587d68b630ebc7c284bd0932143c285803500b206bc03e886523660f1c7c385b11f12148c351849d0db6171c9598f808b6316c401690df21ae21f239ed1631ee11cde2d2803c8e6303ac074806722691c6e016884b1f1119d6596820914a918f6122848c8b1b13fc2c790aa891319d424441259d920492295c27507290a762d084ff0ecd05ae320863d1a51039e2c48b86804f00b4312833901ce009c3a7816a804f039c19c802702d70cf429540278e360a743338339086e205c4b090c301ce0cf405580270b19039e055833902d61d3c38d8469067210dc055829d0cce205c4b080e7218602ac2c88725891210b238dc33304990a7614e84b0804f1224013429d867a0a7486b8180886f10dc0cc44f780ca1c0407691b308121ddc27b4717a58e1c5c4d245e58f4a179238bc71304491be621d839c869b19a41a646f197122cc41048a588dbf1b7c104899f171d1b7e52c87b914bd1b6636c84e509be414236cd04509de41ba35cc66b232119363a889aa817302e45c742718c9a09c2357c4e91fbd17d6104859089b7136c2fa46ab89b61cda24ec4db09391a8e26d91b48993136c264400189b6000227bc4db2399131626d84c4818713dc06144f589ea030a2c7c58f018518be31780c28b43168406144f389e6030a27ec4fd0185189e31380c289d713ac06144e989d2030a272c4e50185138e27180c289c3138406144df89be030a26ec4dd0185140628080c289f713ec061445fa282117a154c3fd05510c161fe8304870f0fe41c3457b8cd2261a241c8430905021e2348086886710cc8604037815a00da244c31d09110bae0d7857a80bb0174175469386721cc2345c6090f3d0f061e080aa88231a24208437b86f63bf2125c437049513c622484f08c8b004448f445d8dd20e320bac01d08b9047606181751f420472277c4ef0185160e36c86248aff160c322857e8ceb4f042af4163832a) (q (ReplayFast.packedGroup 6 0x5a433582850cba29ec2dd87f102260434034420b81e201340db8791022a0c5c0fe846713664b0c34381e11222257c40690f70126087c335865d0b76076c105827b191e044c0868df50ffe37c210fc04d036e045418b80f10f22076c961868708ce03c4406809303fa49ec45c891103060784087820b047609ec8aa850f0aba19fc2d7420b88ce1a1c4d9906112560a0416986e517c64b5c50286f719c21d8a0fec68703c20634a088c171ab644241fe81fd02d207520fec66b0b72492422d865c83bb0c845a941b78d62045209dc4410afd0456026811522320c9c19082c8822b013419083250c6901360268109864a0c9c28a9119033103ce33586bb095617a410585ec809b03cc154831708c6503c026829508be08b42568687140a03c41498a2d04724304070906103c2044c17289b30212338490c85210ec614a4169866b2392013c34d8ea48213118c4d98113095a08e434381e1062e0df437b83b702c24e8c36780470a161a6c32e91990b76013c74085f9027503ce18b8463281e013414a845f045a08e434381fd20c203c417280f310b243ec3f884d505021eac3d281d10a56269427c85af138e34d2079c04d08c626cc18b940f052a117c116823905261a1c0fe90c120c203c437b83b7235635e414081d117c6437492d85ed1a6a16bc36c804f864e3102026d1d5009e1a1c02680db940a189a03cc4df1ce901a63b28ded0bf237da027c0f1062e013a026d1d501e20c5c026804f945a2a3c6b6404d81e202ec18b810f0226043407880bb045a16bc343846303fa0aa4027804d009215ac13d850f1be213643fc8df6809f044c08680f1017608b42d7868708c607f42f9831700d2074402785030a1237b41408df10bf209743ff8df722d637d2034d0c101c208b400a8c9f0be6418434381e103b6254413f86bb255201a46f685f91bee33849e880bf0a4246c2032c5450a41015602a84fd09de392202ace4d01863f82018c01f043e00c413a807901b6019427580c31ff201547d98fdf0dce1c1c9b294551ff63b047fa90cf0d7a03cc7f982af0dba08cc397850d11361f7c49b406580f218bc71e8e4b1cae276c3fa8e491cb23954374936528aa433c6f48e530d7a019472880f38a9a4a32032c70900ca087c36e82330e5e226c07689910fbe095206dc0790e1a036c72584df245e392206dc70d09d6030c9178fde80f301e472684eb1fdd01e627284fd1c9501567fb87f51ff100c6387801f04ea00c471e91d71c9213bc02086e31c9a4d9c6fe872b0dca1b9c7288e550fea395c72c80551062394a02ac21f0e06017439788a70942077497e403184ea030c01891d71f6100c602a80c309fa1c3c201801f043e475c7f093671df61cac86786e51fd21fd47f580791d7e20c401840798e1e433c7f487f51fd61cac3728fe526ce35a413a862f0806189c03c80db007a0a8458c85450c0a159206dcefb07fa20c47f383110e060174176872f0942077460840798c161c3c39586b7219e195c03c803d07fe0fdc3f8888b113e1b1a03cc5872195015606191d71fd900c6079886710ca4534076823300ba403200fce2d003e140427e84eb01863dfc0028f7b1ef21c3c917401f806238b40e5801e806338b402a805700b23d1c7b88f7b00623ddc13a8f7f0ff206da018ce2d00ae3dc402c8f7b0e3a01547a388030ffa3e148b78f86803f38b40848f7f05b23e1c3fe87f51eee3e14018801f00f23de42848505094a00147bd83c7121221bc2d84079803e148c01882d91f0e1fd47c287fd1eee38b401a80db000a0454078802d00f2219c48c849d0b8e1dac1fc871a81b70b647c387fd1eee04247bf80db1c5a141c7bd827505623dc208ac031091a0454716401f806204247bf8e2d007a007c7bd8507000a1d640848f7f1c5a007c7bd85051ef2141c00283771e8e00d401882d91f0e1fd47c287fd1eee036c078802d00f221ac49284db044a171c8468f2680630b647c38f8902123dfc06d8e2d0062171c26d8921124e46cc43783c71ef6141428382f71ef2001401e803506ee01e450780f1151d00c60848f7f05b23e2406d80311ef61c3c28285071ef2001417b803d06ee0d9c54792a902550dde716803505b23e1c3fe8f7701b6074479385d3022a136c8bb807885ef38b40848f7f0a0a3de401a82d91f0e1ff47bb852304ea01f47b8886710ca1c1c48c80ed093a00a412a85d31e8e0e6479381d1026a102c42a403185b23e1c71684bd003e0f1c01e89090b4a21bc28584a705b23e1c3fa8f851f121ff47bb80db1c5a01f4000803101e23c9c547838523fe185a16cce2d05ee3dec00f803d02123dfc06d82d90dd2142425284c50e8e17347c287b90f7e14e40c5856c85b338b417b8f7b003e00f40848f7f01b63de4285803506c2169403e8f850e521d1c43585c705b10bde0848f7f01b638b428285071ef200d41b0807d1f0a21ac373892509b6171c1de90de85b3249426d41098ffe3e143fc8f87100a3ddc17b82d91e8e3e2406d8e2d06ee140c7bc80350daa04248be8f2710ce0e1448c919522fe1a8c7c085c70a461b4c3b58eb7103a010c273802d091a180407d84cd03ae3bca273c0430b5635140b443778ffe3e143fc8f87100a3ddc3d2871f01b638b41e5929d0de63c9c018807d10d6249426d85c706ed0ef6982874686ef1d1c98287d085ef) (ReplayFast.packedGroup 6 0xc8c312818b069e0dfc476894911ce233c48983d9068600b4246844909a600e416d846500be4df43a183a90b361f743f087df0d1221043b6842d0bea0de42ca92c30e961d140608cfd0afe229c204405f801214540038625005a123448585f480730e6400380090c4a00b424685150646062c1a7837f11ce233c1ec842f0546093419f828b0412164402f8a351ac61004485937d0072346a02fc0090a2a0d3c1bf88e7119e0f641cc8d670802242c004851526fa347c01cc18d0b35001e004851507be1d3c00485150646203c4048449085e134c9aa867711ce23a43218669113a1a5c86188b5216e204c02f80af049a14f414589ed05de00e400382f10dc202141a387710eea24dc43b8245014502be3d980090a2a11249aa88ed1292239c467832305b602cc3b68797048a123427f8cc9015d02ce16d80090a2a11249aa88e7119e324c31e80af878216442cd81791a5d017e00485150e9e1124191838309a6002428a805f085e1d3c224935511d242dc40987b311da252419186770d2e22741a780af0eda1e6421685950b1e123443f83c122d902be057840f0512134c004851500be0934224935511ce203c004851508920914425848d017e0ed423280270b2208542cd40af89a6002428a83230e9e11249aa88ed129235fc21788e9216e204c45a88e70cee190c3208809057213c400382b500720d1c37080af0dc2134c11a889b126e1dbc21640af9afe121c49b92f680bf0c8c3a7844926aa23b44a48d7f085e23a485b8813116a19dc321864111ce202429e8201051627b401c80070dc20d1c11a889b126e1dc424f40098012017c19b819880bf02bc004833d091a099c23d83b10c4a037c126400980be084c2f8834f01a214ec1ed80092786189421a8343015e093422780ab0b220434094819908761eec059828905220a3c0cb919f12c2259c4b488cf119625241d48bd906de0b7417487df028e050c3cb8723044102ce02f82130be20d3c068853b015e09349e18625001202ac08685910cc610d41a18809089e21d444780b2825300240558663278618942f8834f086a017c1098343101202bc126844f0516238c4b68d7281a300242f8834f278602bc1269119033202ac0b74009891a4f0c31280af049a034429d80090d4d03462f8834f278618943dd805f04260f7488c83ff07c60662059c55f085902be02f82131e3a0d3c1a180b301a202bc4b388cb07ba1eec1b78129038614ea094c0b301a202bc4b388cb00be084c78e834f06860dbc0a091a681a302cc21a812881670b6c1ac93c30c4902be0ae8199052a3e9c88c843b05b60d642eb84c101660d3c3dd891b18ae14fc8cf80af0e82065c03f80d10d4e0d4c46240b3a232115c02d8373135a1a9c05988c482bb35cc094cf1d069d0026314815d085a286400484c080bf0ddc02f837d0499017e094805f126a123422a83f303021c140cc4197804e1d043a682d5016213020c0c05f08aa05bc4df834e82df0a2c18e86250e9e16442298663068a22ec392412980be18942c88663073211a429d911907ea06643a7812901e2009c19a93a5049a0d3c229831d0516092c1a28fd51c8e22ec3b48953043a030444b922505de03b43ba8c9882531894246826703e2123488c819901bf288c216405f885a017c4be848d0a7604a4422862502de037c1f39331069d05be1ac83371446066206fc12900be123434683f303c205bc06f830282df2114312842d049a051419087771fae20c448381ab13c244c41a7412980be1872086c21302de1642072c6c508d627da004c68d08ce002448882931e3a489c14989790a76119c346800912220b6c1ac8c192586075c059927b1282506424681e1069e18940cc8129064a1d3c25886590a96330a004d2270302489c246868d08ce07844bc82e301ca0024661892f021a16cc08740e5a4f6065ca0c92272586123413381e106b211e416d80e51a1e07ea171c979091a119c312842d17ca0d645118bed03310436913848d0d1a119c0f082db052625e41ac810d198642cc0044293a44e4602086c51b05b6489c246846712f20d6485982db06b21b34253941903c2002466484810b96335c0cc86250e9e3b12004c76b001205943398eb1021a3cc206dc8b910be1d5a067c0cf007a14ec346846724f64b0c91880db17c6437450b84af141225042f640db8a7600f4336920f0d1a1a7c91880db03c20b8c2a080ff05250b8e29d803d0cda483c346923101b6033c171840128320a4a171c68d0a7600f4918866d241e036c067862709fe28b490d83e1203a030c73040db8d9214ea067c03d0a76081c346803d0a76033c17180db1459033e34681e11986033c10388330b7a32f21bec3350c6d0de6192869086ef00b424d42f385e60ddc2ad42f385e600f2171c84705c600f21bbc53b0c4e178c01e43118a821782157c4eb055d0bde27584df1c910bb627a86ae85b3105444442c9913a2722158c9990331046608081191c050aa674c84f51ced0a4e3138a2c850b368c15e425da17a3b744d2422da0a641c42718e8e844b09d41124065811e0192112c27b152d087e0268d948417011c9cc41fd81e206de33a8b84822b2cbc1048b8680d30de40b4404d822a4184343804d03c203c418b81b70f2207f45168467258649ec4958183182e24444af88b9101a43dc049820b03a2))) (q (ReplayFast.packedGroup 6 0x1ee013803d0076188c1fb868500f6250c24990c90ad64d5c35292c9019a021c2d5812480f7009c421803d0076188c0a380a3019a118434283f706660efc2b5807b011605140a88d0108ba035c73188031d3901ee013856b019a028c19e85ab23fa1dac62088a3015e05a48458e9d1dce09cc13c804b1fa23eb482f805700f5051e043803c824b028c0a140e7a08613ac738408ba2f24044420403b828e0f5c013803d00320ce418b81250d06056c2d591fd246a197c33787690236039c01d827d07fa1dac84a8309089a05e201dc317067200640a383d7004e04940ad85ab007a48d432f866f0236039c01c803b03161da434191fd01e21c7c67283cb072a4e9c266808b031d00ee473896108de205c01d418f832e1e1c6e38dcb1d363eac7e780010dae00cc37f818e832f42246d78e891b66097c0028fc70df6000436b818f80ae219c432914d01da24ec11a81c7075a0952073c12502b6009c2d592350cde046c19c87690cbe0cf40788b8f032e039c3c3818f1d11039e19c8437102e25a44a4833d062e1e740738b84832f00f40a38125004e056c2d592350cde046c19c876903163a6c078818f800221a444c821c8317009c2d592350cde0ce4352864f0b6e1a0c19e883901b220c40c3861109960ccc0bd877f07fa0d5439d857c82b7009c9ab815a8313271c40d869482f319dc0b7c8df16e1056e0138125028e00f419e83390ed209f41fe84450236002c0c0815102b605bc0c891430d661df41a484b282df1a0c0ea8615071a3ea49df85e1054e0254059415b8b72181c7d481d4824b051c01e8125004e0ce413e83fd010e056c26889c3234206049ab80a282b7009c9ab80cd0146054627f8e9309d641ca092c0270b56051c01e8019131604941d58150824b051c01385ab04fa0e5419c86b3223a4aa40924151a42a009a0a3c027007a006419c814702a216ac0ed81d9026a19540d6801b00ce35f20a8c147007a054400c81d90ad601bc3154151828e00f400c833903b215ac09a81ad0036056c764815082b7009c01e814706664d5c08d83390ed216142b5833d062e050c86a8be1010e2e3c0ad833d02de1ddc5a9416f867a2e1a0adc9651709051e0139357007a04a401381d90ad60ce43b48147277e1a942d58fa902864ddc0bc8ea0828f00f4199812906721da4005802703b215ac0c88683067a051c33590d523fa1aec0ad85b90cba11144148095054e289c329914305061acc1234147807a0ce43b483330252009c0ec81910ad6051c0b78fa902864ddc0c0c1791cde13d474941798186140482b416f86721da401e83330252020c01381d90ad6061c341801901e216ac2db88290c2205741e5827902de00044338865229a03b40bc835702d2228c009815082f305e49568f751f7e00cc1624179a03e0c547c6416f8ed21ff4731415da74e141414141478ad647cc30781430b5631b42858729009648520a1cfa901bd04a6013935702370ce4055410d8b82197206fc0d71cfa137c73740d7818613ac82040c1800a097c0208e6a815f07642b583cb026a3b6a00cc027040e02bc06b833900724b0c06083c108960c5c01e801907d2066423788e721861f145ce4019815e035c00c803c81af4b0c06b9227137a021c0ac93b080330ce40578039258603041e0831700321db41c8844b11ce430c91281988033180c93d86f709b2006413e83948033009c3019305023602bc19c80df003215aa06fc76907d2034628f847f07e102ce35a84af0a4100660258018815f180c013833d06720f0418b80af171e10dc5c387770916081c5c240afa60a009a055c1990ea219e2051c33d067202e202fc05f038206c4712405f8aaa3c8a01cc42f03310096012905509fa39da012c4ef01863a4200bcb31040a2e22004d3ab0259001e004803922da009402f8017000e066401380a30609017e0048017005a009401c8591069e31ec02f40258012005c016884b004a002428a8017005a189410980390b22081429d83df089a009c003819901563d447ee817907fa166c1a7826d0d121eec164925f202e02c46a892188157002428a818f0012145400b802d0c4a084c21680390b221a04102853b07be009c0038199051a021c2328689076a20f43b6877b01461f744b98d51047613042c181610a32258412481e912ed00960518017005a002401285150c4a10c421680390b221a040b682050a76113401380ab025a048c0c881870b5a03040f9888f0d1242dc6e984b10b720d6a055c0250012145400b8213085a00e42c882050a760f7c00381990b36021c1d287e308820a341b583fd23e24092012c16d002e10b401c85910d02002428a844d004e00b40518123004a03049ca8582814710b400b802d0c4a001c0cc80090a2a026405883c5098100e60558017891a00248c09173002e00241a785a70b3649ec0b6897d0426087c0938514802f12340049181000e06240cc4007800e084c0048515052e005c12692810b2200e400480a3069e001c1098297002e09ac126401781460d3c003821307de028c1a7818b0156164401380090a2a0c644258fdd0392005c8618724802f028c1a7818b0c4a1d3c0048515085e22cc4b089ed1ba6204c11580170961028e05180090a2a00b405583508147002400382970425017e1ab80090a2a021c01cc2050a75001e0048515000e) (q (ReplayFast.packedGroup 6 0x4249b380af04ea09f437586e90dca1ca47178e6f1c020ab43c28e71229220c448390cb26ee18ec344805b1c42442c0f48bb8824b1ba473b8125007204249b380af0dd61ba47cb803322a622841e98f0d03960532092c6e90dca418a084c1290dd2042473487290dca1bac057812520823e3c019915311420f4c02b8e690226072c03b4129815e1b943748109026239bc3738e7302521e1473888310fea39d2098c72909d504a608486e91cee412437286e90212418c08486eb0dd23e5c39486e9015e0424092803322a6226c07684091ba20b6c4839064824b09d47dd84eb1c7d042639480c3015e1bac37286e70da204247188e811cfa046e02091e7114223ec2e880550945042639484de809f1ca402740558e5200e4027c523007616ba01cc6eb004e1ba40608005015e09d413e86e50dce1ca43688119023601540928e8922a6174445088fb0946148c01d8039091a1e140848e8b007a0fac02741258186046e08c904d1cd63ef48a982ad1136228407683d31ba2413c1f58f0709860534383863120a6135c2764119823239ac275903c8233030c26f8e78820b049482640fd9f7a138c7e040a98152413a057c27d0dd61ca401840758b6600b442583ff07f219cc0ba85ec80bf222c808405b85b23cd202ac0c31d19013e03a81191c9900e601d852304ea09f401386eb0dca1ca42d7800500720a8c684803f113603b4027805500be016c4838f3505b2449c909405fa46a432a02ac6e900a9013e394802704fa00ec01c852f1a12148c2d786b30cd6449c8a180a70e52148c01d85af0dce1ba4359827d1a12449c8a186d90dd6009c00282a3007e226c07682750dca016c4838f35087e0b645428fc3009d016e02d8e791c824c64745405b89c602a46e88fc080731bac29185af08ee1ba437286e70d66016c01c85350a4616bc53a805f0176056a053ce4d09c63fba02fc397228633a4082405b9ffe3a2409290cb072e450c44f8f1119d203f42038a728077029c057805f0dca1ca423b80270d6600ec3a6868507fa0fbc37386e506f609f401386eb0dd21ca408d82c11a12370c02d89071082216444f90fd1662322461981630c8d046e3a8874d0a461acc35b8c0717de227c32687f109a21f8c11640a7815e148c02f83fd007a0fe437386e506f61ca423b86e902361d343a88b8f02521a6c34c80a7180e17b40af8144814f0ff41f7827d0dd61ba437286e70582342405680a71b86098c21f805b2596168c4838ee31082227c42c41298dca1bac13e86e706f60fe43a68b8f0a460ff401e86b506f60e3c0a28299215d046e05787290dce1b9437484770262432c50a936726ee227c0a38b30815f1ca402f83f90dce1b941bd852304fa009c375884b0b5a148c8478dbb200a1d3433081f905821e8a02fc0070dd6009c02f800502361ca423b86e90dca1b9c341889f0252049436c85350e9a056c0ae80af008605940b481d11939057619d8c52815f02bc1b484e31c2904a602f872904fa1acc6a0405f8236148c094815d00bd051e0a381e9018638920a3c0c31c0d017e39485ad0dca1ba437386b3113e450c9bb8d9d00be051a0aec7290a460cec08d84770dd21b9c3a6815c828f075401e41298dca1b9c09485230236051c3a6872908ee1ba4373815d82ba227c5d8415d8e5216b20a3c6e50e5204c208dc147023500ee01d8124828f1b9c3728129807200b208dc6e50e52046c8658130824b41ac2718e88823704940a384010a4600f4094846102361d3421e415b9bde138c76a41458a4605120a3c1250e521b9486581310e9a021c5c741318186137c73e41298a46009c372872910964f143a68624824b148c39483ff007a05dc1f9867a82371a1435a86b3222e49ec1e18840807709f46a04027800e1bac01d86b30e521b94374802702361a4c09280190b1e16145c3819906461d3c7f284dd1a823fca092c03b04ca046e394858f097e2e7201dc7290b1e12fc2d08aa10e52168424685850dd21b94324866d0d3e1232013c7290b1e1684013848d005a11f2013c7290b1e12fc2d085850dd21b9437386b3004e00ec32485df2556158432d851d154e213c1bd8f4302622a0c8a18aa50f7e1b6201dc6e50dce00e455140278e52163c25f85850dd21b94373803b259e009a01dc7291086163c5d5403990864b3a013cc810c92287200cc019007600e4013833d01af2e2c1028b32804f00ec00c833d0672009c06b8125025219b434d8769023612541614145840a03720a1c38d0bc204ee35980b30036450a094c0270d061a7c2d5840300750496013884301af035c01386a50076006419e80270b5618c400b40d7a77e009a057cf3906d241ba054c4e309e641b201cc019067a02bc59480af00760fa40548019062e2cdc01c8b310cce477c22581248073009c342801901522cdc19c81990e9e00e401d83e923fa13fc06b894f10c20afc092c3331645035e00c83170f3a163c59740af8076081405740cd8b1e04ea057c33d015e0ccc5a940af867a0ce40cc803b02e212245c340a9a6ae009a051c58924aa23943ce403b804e0dc401d407b86da463c0a8403b807601ec013803d0c460fdc86493b121b243540ac80af0b56028c33780cd02363ab4a0a803d07ee07140ae83c9015102be31190d927620e941fb90d5067204a47d4836d0f6e050a051c341004d) (ReplayFast.packedGroup 6 0xcce9078006864b1cc4003431d91e2001a18cc40b000d0c562b1800684e309c4003430986ba001a182c69d000d090612080068347068c00343038692001a118c231000d0bde4f5800685e30d9c00342ef8906001a174c4c7000d0b8e2cc800685c316dc00342dd8746001a16cc943000d0b5634780068593194400342c59462001a08fc11f000d0b0e2198006858347bc0034207840e001a15cc9b3000d0ad62b28006855b262400342a78aa2001a150c983000d0a665028006852f339c0034293944e001a148d1c3000d0a3e44f8006851b3ebc003428ba17a001a144d135000d09de415800684db4554003426b9f6e001a134d235000d099e982800684cb4fc4003426386c6001a12fc8d9000d09569df800684a742940034251a6ae001a127d20d000d093674f8006849748dc0034245a462001a11dd1eb000d08d68f28006845b1f5400341338266001a113d189000d08963418006844319ac003421f9086001a10ec687000d086e4248006842b16ac00342138b52001a100c5a5000d07ee352800683f31a8400341f38d3e001a0f8c69b000d07a634c800683af19bc00341c98cda001a0e3c50109ea39220e0c33b0f5d06e639a821a83631a1400341ab8c7e001a0c7c0070d0a063a0cbc371000d063e23280f48317001c1b8803c82f3340460d41779e6617e479641638a1e0db20afc1cd0396387a0aec227000d056e38a8153a286006413b414d829a0bdc7ef414d85ee030c72541478022498a0a2d08109d63a9a07ec01901f904a62808ff0824b140427d8e4c8237393c27e8ffc82271404061905a821b13f427284ef1cd10426501819324c21fbc0a940b39f5212dc05985e0820b001487d4101820236b42808cae820313f427d8cb081fb011c09640f5800a285a078c1df0079030637a9218815f3fec2708fec81530cac11240a78bba427a03ac10d0b45017621c83f917da08dc77b81210019016e3dc8a6880ab150402585e11c65014e1078b84809f0c8420440418e1600ce002872a804f0064096402594aa1d3452f400d866e3c7a002c02700661ba4394800524c21b94082827300aa0094006822d10621e140548e8a801b009c01986e70dd21ca400292610db200343fb8040800b0094019800d004e1bac37486e70e52016c483883105b600140208053009e08b444d83a10e0e0942002c05b120e0b6c01288310dd6009c0198005001a1ba437387290d661b441cb90cb22864ddc06085f300a201d402e88a7115622b48a6892d07a608d4057902b1ea640b438387a1074e1f9202ec24f04a61c1c816839f1eb9016e37580270066001400686e90dce1ca435986d1014e0e5c9bb80c100b603c407a805d1e0a3c4c8e08ef081eb030c720405d80ba030c74540f19f7a413c02e8f0680b7229c8a6823500b6229c8a68235115a0f4c05780c31cbd02be1b28e8d188e3c52053c0270dd21ca408c40759f723f243fb8fca80b7448c80d4055814e3f82012c0330e520092029c0fd1c81013e00280c10db24dc4020d01b2042138c72f40258dd2009201dc4151dd100e6423800680671ca401992610e521b9c374800f001a014c00686e90e5200e472d84df1cb900e639486e70dd2200c00740338072003437486e70e521acc81180190b6600cc8659377113e0764201862f148100ce359800d0e52408c00c85af0a4600e437586e90dce1b44019800f0da200ec02040338066016402b803b1f7500ce007803b09d6072c80c8f8f00662b5c9b8403b818600ec00740398e52003437486e70d6600e41cb800f0d660e5c07885af0dd61ba40278053818613ac4019018809f1acc1cb85230da200ec020c8031cb500ee26f85d11c62441472e40398e52003437486e7007200ec02080c310063c0a020c8031bfd00ee78580c31c1100e639480f10b6616bc336800d0dd21b9437386b501ea03ec01c8e65001e37d465b87fd219601944458ea2807316cc2d7866d0d6a189c40187f50c0232a46f58e5b1cce019426f888b1cb900b601684eb01864122016ce8509be39da007c00f1ce6137c740400f89d6030c822400d8e521b9c37286eb04ea0424029805b001a4ddc02a86d1018638d47218e251d3a01042e884a311ea03b402e80291d36020c4188ea0801b016c0298109015e09d437387290da20404016804123ce226c450826911f6030c865937700aa17cc25185d10c623914714924b05c20034007402d807200b402d805302121bac37486e70e524d9c0618e370ba2432c9bb889f1c3a48fc0f48b30805b013c057805b0202014c08480390dd61ba437387290da21234016803b10960ffc08980c31c6e01d48a441138082479c45088fb0946171c150404f8226014c01c80af0dd61b9c3688e3b1d4a01048f385d1114223ec02784a28227044c029405b80a6016c089c7290185016e029803902124d9c05786eb0dca1b9c3688dfb1c0e046c7044053815e016c089805b007204249b380af04ea1bac37486e50e52014c77a8f091df2015c09481b926ee3bba029c05b00a6049405782750dd61ba437281451f263efc01981cb19f201dc82e8865106203b404187070985051608487290d66450c05786eb0dd2016c02981cb02521b9c7ca810900de3d240f4810900de049401c93670dd21b9c39490cb00ea227c91f81318c5e2cc2094c03315ae454a02dc1250072)))) (q (q (ReplayFast.packedGroup 6 0x28e0c483cb0b5e06240e0811d014604ec1a440a38032350405141898e823e2c6e08619231e077c2988015002207d41068019023a0704140800322860ee40c4806d198d08362d781f59b8207be110824e83bf18642b5418983e207a44e3818921e904ee3a080190006070408e81e903720d1c0ef806d02c615cc4e386190dde20942ec84d5050214c41dc813a83bf00641cb92610ae2048a0e3c1c71fc6030c72741d394960c9c5a941bf9cd217e473a417f83863cf42808e1a828f00f4316851282772f4c200411d838200ca080c101028e451a080c119138616e411282210202197409d84b7071a004408e41199f4212cc25a86b301020e52086c10d023101e60ef817e805f00bc385870d0d7a1acc00c807704a206fc13e827900f207640f78a2d044a0a4c0c681d3001e03d477b820c83df07640ed81350b5e17cc15381e90dee03d42c084211dee19540b483110fea003a0dfc2510e1a0b8401081be83a738cc02581da837f1c2c38686bd0d66093c13e827903621bdc07a8581044207640ed80791dee0bf20a2c0e7018639fa03cd0dd21aa368a03bc70d052d00be017870d00ee01e47414077837e01dc01793650e1a37dc0f481450a9a020c0e982791c71074e11582b3033214dc53d414588ba074a03bc70d028900be0df87110e1a030c2758fc5208e015c9b28ed904f23e740178107039601dc433914d0466020c2a6861903a709f42b541bf837e1c3427284fd1d0506fe386907109d63a3a0dbc11514ad06760e4833282ab092c12a85b90b5e150415a41038b2a16745ce40c1804a040c0db406380c61322051c0c109f6028a060c0c109ca13bc81f40c1a096137c83440a389d213d481e406982aa0674266870f1bc6092c011826903f6193c0518db104de183c1fe93b1047a09e411b8c4f280608fc39f829f107201a2051c2250aea067414c82dd02aa378c01180a31f2211941fe81d904e608c44e68c4f0c1e173c05d829b0446333a051c0a3062e27f2051c02302aa0674282826903ae089491389fd0032197c14c871f07fa076430781bf0182028c52a8a57004a16243fe9028814707f408a81070146040e3a685eb171d030604180250206030408387651dc106fe0e987fd010639d40df8e8e83a7396c7318e5f037f14b40608a54833b05540acc70f006505569d8815905c2053c28580b6829f1ba41714121a8561cfa08ec221067204040098d98804f089401340b7844a00cc0828fa481671bb488840378b720cd2013c2210339008e13481fb03ae0724059811d0f5e00cc01383fd0045009e0fd826903ae072408e824b016600dc3d780330a16188c0fa8769072608940ec84d9016e45ec013850b03b2136488484cd04d207240eb824b05ba03ac9028939029e048452a414f88461ff40814121950a295c2c490910ffa40aa05bc187058e2504209804311460b2c05b827f1dee50847c8411d84d2092c0598037079503960df8a54818306dc2c58114816707540ed818d0142030405983950c1e092c1348fa301fa07242a381d70cbe1da4377824b101637049d381fb0e8223dc072847b08762002072c24b072a4e9c1eb8ccf287e111c18b80e502061fe431c40e594a219dc52f40b38182092c1348fa301fa202c0e48dc1274e076c1eb81d70cbe0b84112871f0a0a18443b487dd04fa074c1ff80b28183076c0ea80a1031a061c6ae82690392075c32f824b0e820f2c372839302421da43d787630e56142c1ff83fd04f6262c362860f091e333c20a8801013208a407580c1041a0962060ca5514a22a14043c1ef12d2243c92a8a56804709a40eb82250532008c3b4403780963e8a011c1d105e2363c3ee883104d2075c125865f07ae00e45e2927b0fce20d40118edf006e010c1e5898b021e1c7c043402383ae197c32783d702d23e8c1e5898b0e3e1b944ac8275091e039401182cd025602ce0878087950a294444181ee80b71b7c02d86f080e70b24046812a80e318bc378401d8362022a004c009003a0752004c06d00e200640e8807305c20f2c07e8339001101ce036807103a2135c03783fd003249848a183a505021acc11281870c0e3e2c0a78181066a505c0398247002608bc32e81d7015501ce00c814f047208a4015812301260d1c189407180323aea00ec06d003207641fe83ff003a1afc35987190e3a0e34140818100920cec3e98071051e021c5c7874d0c4e319a038c24302d2089409c8614803b01b48a181d907fa01b400c801d002201c41408f8b09a205a4112828f24be0cec060406d80320e540b18f8b050e0a041fe83f707fe0d140a8806d1f520e340e880b302aa1adc3598491010e1fc405c82d3007608a40398907011306c4420406d872a058c00c8f8b05020a1c1fb834507fa0754044801902c63e2c140806d023a19540d684b502720ce208ec06d02c600640d1804702460edc12e811d06a705443c7878506a341d42758e9484bb088412e82930b7209444b7434580321d048c781c1138e18640dc8003002a004476f9133250209740d6822522e102ce0eb80191f524e3c5ee804b0bb60d1420d81e901661974049808f02450d3e83b84df20b50a1638c8284869309443b4400791aa001a1a3d1b1000d0d16967800686831c5c00340f381e6001a19ec4e7000d0ce635c8006866b4b1c00340ff81fe001a12ec25d000d) (q (ReplayFast.packedGroup 6 0xc082820106620cdc3b4800d017603ac0a581b100720b640558eaf00bd00860068331023d003606f800d00ee00ca006c0df05d2003411090d7049616e4283850902f200843d2828e801b003402ec003058100361ff80df03b2061c0c9819103b60c64174800d0ed201747d3833702d232e48d5400d83b2061c0ed831905d203e421d805d04c2003207cc0f90c960cca07cc31901760ba406f82c10a0e008486f831905d20ca401c822704ca121430680ab1d5e2a1485140df87fe037a073c16f0f761aa206fc1d901be058c307829681bf07640ed813501be0396110833281bf012c01c849681af0064118801481a72e1c1078a56818b06c414c40b7879604041ca40498b7202dc02440c386ea0592057c3950a16012c0a740ad8176010c00c80730179029628b81b68137026c2ce80e48137040c52a4049879608040428037010216e411082250cba150c0ba804880f30cfc3c881c6809300dc14783cb02c6498400191430e321df404d82630fb6012403c819f08020a0a040c28f0f8e16e411081570f9e20cc1128201016e058c040865d010b021428080c31b25021665884f51955020628d851d00c2133c015405f8c3e296202ac5ff258500be001801907ee4a52014c05509d60154014802f09fa41aa02ac029005e39f42728e88805f00a40a8802901be00bca2a8003020a0a5c37b8078805f00a402f802f03d20202017c02900be4d940058033005e01540ed827b055e0b4c0cc408189d641ea02fc02901be02142a0805f02a24d946f98e7d0006041413e827b0102394418a8e3505560662042c02902a2037c73e80031f420414040c22101060a4c2fc860080bf398c0e6802902a2037c001805f031e020496180c51c0d020600180eb043a119c1e7405f8052037c0a8800b03b606c402ac05508b900a6014849902b20602014c08509fe020405280ad24c23f340e4800b002a13f4841854100be020c01483a50c0217f47b04029801617cc112865d0c0e3d841d38029115648e40d987f51e764e3c84a40ad814a021400590cb228e004471980ff0a82092a052c4ff02b2415a042c0810016021404784fd2099023e00185ae810b270c112808f0346004c0089143045e1acc25991710605020627f8e6f1d261ba43878085010212da042c70f0dd2002c865914724c20e5c0088e431c0e12e407f85410a923a246f980f90aee02140698e9a80bf07242a0805e811f050c7d44015802a065c00181ef023101b60e4824e805b16e47714015802a000c0ac810c802b000c1e54009836207e2001c0030426085400c8123015a002400a814d005a028c06b401580da000c10982150032023c197812f0d7a2bac0324009815a085400c80090d661ba4377808f01cd002605680030032048c0368213042a0e3425b8013002a0044052811300ca270c05780090065044e575822f28161af479490cf01cf0d4c06c40af842614c4056806d0442085400c811d0316069410e81f9014605fc09d8150815b085402080e7000600640918213042a02b418582811f16058a056c0e7000600640918213042a241c0b18f8b096e44dc00880ad032901b610a80af008201b410981c1042a00cc057406d815e044c10a821300da12cc06b8215042601b425980190299044e001801926ce048a057c215042601b42598019038e04a408980af042a084c03684b301ce06043c2905901863a52094c215042601b425981628227084c0e0808f042a084c03684b301460d3c057c215042601b425980190252028c0e08139011e02bc3c481128273084c19d88f68253085409481810f1e085400c80e705d904a610a801902521e043c784f51fcd04a610a818082274194270907c80db1acc1098215011e00cc03684030315039e001821502b5036606c84eb0251036672584e91c9d02b610e8281050e07b4899408f800608540a9407ba2e2209a032c22504424562004c0030032048c10981c10e1a1c3c10a81b114f61bdc153818f05ae065410f92630156037a001c215000601ec1128009219607a40164009800607a40044003800607c403d821500ca0564016406583e2002603d821502260aa2001c00300ca1af403d8215001200cc0b1400980ca1af435a8213274600640dc808f00f6085411784d100de0aec87d8181038e04e4004803c8007000c056821500660064385870f00f6053406bc0df0f0a051426f80e68007035c0c580ad000601ec10a80190302071c0b180d9074a45e409cc7850a25036610a807b02c649841098139031600642dc86070a62010c0b3815f0a620e0414040d7815a084c10a8008815b085410980a303f1000e00c865d00061d0432e81f90676078c21081e503c201ec1098215015a00ac05e803901ea058c03781eb011603640048146815b02b400c8003042602aa03dd365042a084c9d5801903be4e3435a80650d66011c0c4807b0f1e085410993650032077c9d5938d0d6a019408e818b039639ec65881c30376385c71185e1026a087411281e9034e069406b91bb02e9077e9c686b500ca1acc4128f8b2756450c4e1822504aa16e41a3841b084e0b4476441898442077c6b78e4f09d606247f841df8442140465384e91c9606268a189c300de0894445925e82771db41a987811fe213ac727411d8426085403640d781ae110431040a38072028c01982510f5d) (ReplayFast.packedGroup 6 0x20c41af80f9095e1bd40b19261130a0a0c14084ff22520f5c18b8807221a256a081c1b1018a03bc08281c92022058c0f98541015245c2077c0c501de041408140ef818a404414780ef095e0d7a081c0c50006058c054810182aa03f63138a5a81f70a5412d832b061d03e60018f1681e7067407940f782c602a40ff40f380062942077c0ad00cd03b60d8824480230044079405f80be49ea040c081006d03ae0068b8881af00e45444063801a2e12027c2210bcd00fe0d882b9171e25a44878b870af602642ce86690e9a4cfc05b82a312ce232c468852301c60cac2cb8b7316c60d0c3dd83dd277600fc44d80ed2366013c3b69272809f1d344a3891511a2167406b87990f2a34dc2bf804f0e4213fc33e80630751037e5c389151226243485b894501d62e1c5a980b70eee037c5c740eb88ca03ac0cc82b9171e15ec69d80990b2e2d8a075c6ad06022e3c3b6821f02b9037e0eb8913128a1674180819908860a8410f81dd1a6249aa06bc74d0b3a243c4a480f70af502e60018523013602dc93f896d10c2035c05c896881af10c45ac820f1b1600f44be8b7881731d344a487670e3e243c23386690a464cfc24c820f007a503c06d8162816f2e1c50c8b52816b000c2918b2924fe25a44878b2f0af6286404c82a50b2e2c8a016c28b051e12ac28187db005902ce3198bb101662e7c1ab80e70e9a19a41f3876b016a2dec0e19314816b0fcc49f8769206502ce3e0814906ae1dac006816500723d1200dc01b02e605c459340b18a0e0562057c1bb0035029e93d800314aa0c9c4be818d16ee049c516407d9d4617e4740405d800629641078b88808f0d4427485011cfd00c600180ea805f15348dc4019808e1fea00bc0030b5e02da00ac03104fd000e017818b002a000c02e81b1045a18cc00b4015840e49ec961802f007a000c00c8015025a036c4a090fd039601f40eb8769005e00f405581c31c3101f60018234802b000c034801505aa081c07e8eac805b00b49004067802a00241294051945a00d600682f2803714c401a8f6300a23d7c00d8163038a1ffc7b640359c5601447af80030b5e019c0e5803d001a01447af85091eb200d42838f5b00b2000c139827d04f201f47a78f551e9a219c0e786e3229a0b6c8b091ae80cf38ac0288f5f000616bc2848f59006a141c7ad805900ce3da43808727014e02bc03e8f6d10ca46cc1e384c91ede17cc3d287f10362124a057c0511ebe141c7ad80590a120d847ac40679ea238ac05380511ebe14247ac80350a0e3d6c02c836100fa3db44338865123245348d983c71ede019c7b386db23ce032c35186ab1e9a3c9429a85c707160cf475a40a7839638aa021c0431f3e02d2028c58503f5006e7158501000638ac100850301623d647b7801b03ae088429881cb01723ad40838a550a6a3d9c000886712320ebc0598f6c80370b140588f6f0e3238ac2818f59040234cc88e801b00a21ffc1738f6d1e4a1e9405380af017b06c432e40b983f638ac2808003040202c47b787ff1eda20148938d451eaa447c1c28255114502c628387f91ec502be873940b1ed21e047b340ad844a0c1203cc01500f102a605684e9015102b665884eb1b4102a62808cac80cf1ccc03340a1945a09dc0a5409782f606c42df409388622e02010c201004101ce23d81f880d7049408d40698a160432033c6ed0bc9017e37b92c3017e1a2c04981f1244500be001824f0392017c1e58067274e005400c82c9072a202c06b943f005e0f52033c00303dd017e00181ef00be0754001801500320b2403381970159019e0338003002a017c0ea80190592010c09580b102223ab2033c01500320b2402f81d50086000c03981fb0256035c913831900460bc405780bd106201ac05480ee80bf0064001801500e604ac06b82c9001a2504050806700be09a418c8023030e01a464181d7045203f412b876b012e310405c8e9d1f5a417c7e88f4100ae1b8c06540978ed6039c00c80ab03320c8c807405f8006005400c82c90256065c08891c88013072400440218392097a006c05f001a006404b847b01be07ea006c097004200340ec83a500320e5406fc19d0b5d025e01c802101be0e541008163012e435c1fd93e7274e463477b40978612006404b897d0512252c22c826b0306024407c8d2b182d03e601080df072a08040b184bb02d21adc0ed8d0302f9025e138802101be0e541008163003203e41fa86f9073a076c0ec80bb0832012c0c2819b012e0cc407540f98042037c0b1800d052e216419983ab0475037e06f81fb0522140c07c80fb0a620a5c1fd800d223e06c416c8d9c81ff1b146aa40fb88e211d41fa83fb0612003401081d100de136488e86bf1a0610a4048894b035a04f419a94170625024600c809105f20c9207cc0df001a488401081db03b204d403784d9223a03e40d682f704d60a1207cc455079a105c1ce40df801a4884010847b03b6076409a806f09b2037c0e48201046a0f2c32281ad094a1b040b440df801a11ec0ec806f223a1af435f84d903b604d423c84730436488401080df079607a40f880f9035a07844a58aeb0cba171486b86bb08d6379207cc0210d821df415e40df88f6076400c809b09b2008428190268043008414b40779cae041c07d8ec71e02010c8f040218042017e01c8d6c804300844ee897d0582))) (q (ReplayFast.packedGroup 6 0x28c047874d2105000601b807f08ca017401581e7006a0034062806300de1db402c821f171e02043a6866903320a54071832b225203ec0528b7301a20234035845100ca165c4cf8b631022275c85b8000814b0174028802b006a0314031800d00fe1194037876d00b2087c5c78081033206ac07182e506562dcc42c8ce101a2040c4408b6280ff017401b803500ba00dc04e802b0eee0034037807e813b2ac40068b52806b00f455b8319006901fe0628062802b089c3b68133007200ac02d8015033201143b480a501e62e92037c02b00b61a0405c91bc8057017455e800d03ce03da00ac06f052e10ec67f832d084a0344063801500fd001e14985b90442001c2668061020a00aa04ac517013a035201fc02f08620252000c03f000102e606f8000816f02e400040b5816e0002050c0b50001000e00180a080a3000c02840778002000c03b40438006010a039c1b100e504160d881208183000c060405380a60002081c2170001040614e800081fb07f400040f98006082a07ac1b101e90136026800081ef04540004075836201d2079c5c30001027604e800081e3000c16f40ef83620f42074c1b105b1032600180c881af265c00040d588da0002069c00312bd034617d80008197000c6a140c78006351205dc003182d02c60018a2c8153000c65e40a5a43e000204fc1b1022d026e76280008133043c0004095a0f20002046c00319d5022e0d88a7a810f06c446140819332000203ec003198901ee0d8942a80f3478c0004071a4060002037c1b1230d01ae001914480bb080c000405b818e000202cc1b1107d011600180ba8083041c000403b800603a201bc209000100ce1078000805f0c9c00040258b2a000200bc321000100563d68d4a8027000c000820f01a6014c1588b8e801706c479b85110d160d1a002c1b12586119c02a90ad15d5000600080e501ae000c0008133007200340d0400180062944002800b000200f4234800f8c660172002c0030016000401e80050c52296a002c1b1001616e400280070fd61842003c4cb0e1e005a002c0030016000401e846905d6094400381b1000600140058001007a0fa4548843101aa25b443082bf14ee25a44878a550cd21d342dc8221151a0adc24c806508ca00dc147813700ea0e2407f820515d64b0c53140078016094400080270b72088401e83e9178a1fbc032804508c2486c3b693a30e722bd414985210efe004c04a8007001e000c0058a5501624d6c068400f8c26072c3fc8e60800f06c4001800b0136000401e8a5507760ecc1868075062e10ac4b28014800b09440058001007a00143198006800b000c224800503320c8c0078a5e800b06c4001800b08d20014516802503c2009c2dc8221089200bc0078317063e1974525829508c642fc3668aeb130203fc120402f8006297a012c00308d2002c00080f0802b0814534400f8006002c000803d07d20d3452a400780062962002c00b000218a401e4001800600044be800b14aa293c224800724f6489c07c8a5f02da296c93f80050fc6258404f8a4c8003000c0058a5508d2094452f927f12da21844b388cb12c2233c33480f90002291c226800f149a36041f287bb13920c1c0cc831703a611940718a4f0686436c98a93bb145a050411581d502da1d0c1d487dd04920584667400f800611a4523844d001629541288a5f01f2435c3788005149e15d452d80a503510016001800b14aa49fc4b6886100020f7c6c593551496165c0cc4001800611a400081e700090006001800108d2001604c800b14aa094452f83c5036d0006001800f001602ec6a29127035e001c93d92c3244e119c4a091e10032023400a8a5b004a0a5419580db00d2058c0478275000a004418788f70ed62a14017883100fa00044348899043100be001800b14aa428c7a2907f20ce3a943a48059019500960d880031981003e00783fd03b24b0c00ac94103b5003e001800b14aa435c23486f10cca0264128802500b6021a005c1b10532000c0798469001e0054005806d00660664017828f0102103401d8028801706c40e481f3000600542a681010006003c0cc80f308d20054019800b00771d3c52f4033836207241568267043e00cc2a6854100f500ce177802f8066432c0c7802e806706c40b1807908ca022a00ac0f3002a49ec081402f80061e4419f814c802b000c07e81b101e611a40078199064600bc0e48015020a182407b8394802b000c079800f03320c8c23480150082036469092c3020500560d8800301e6003c0cc832308d245ec19f80d9029a00cc9c58711002900be00181b10392136403793770c0e450c47f841110820cfc210806b0cba15040e3400f8006031400780f308d203bc50a8070801f06c400180ef018a0c7401d802f01ea06d420e8569150a003c0d881c92716379c29b854d03e500be0d8800301e603bc06281c902c64e2c05483950a9a15042a7802f0cba14dc086403b81de031401d81630362000c07980c501de00ec03681c904da15342a0854f005e14dc054865d021b040c961927b0d16210417f8907182e12e2081c00308d201c201dc1b101ea09ec13e8415083e0b3c01d8de70aa601a2077c003018a03bc07e80498362000c14985ef221623fc024884108420552077c1b10006040c3f780f3063a031407781050f661f740e481f9106a) (q (ReplayFast.packedGroup 6 0x3400b80030fba00542c2846701121db405887e304a22dcc0498b8112ca2dda001c00f0002000c86b80050012004c0fd8831138a007a004c0190002003c00190d7000a49ec0c193d119c2003c000801b138a1cb2002c00f0002000c86b927b030618ec233929101120054964801b0b8a00440bd4003800e003c0068001002e18ec1288467016200740028089002a189c3b692c90b0a006c01085b500121c7c1c994550f36020c4a480230016000c03e40238a6a01040df400b99b23b6466e8ed10bee14cc29388e080130034000800903e2015496182510a1e03e404f800b004601043ff8eec80471ffc751400b9dca010474b4005801a00140478012800b001c000801904a2216490c927b02da02c4002870d0fe21eac01280230c3e002a00dc0090002003c006801a804b07bc284804e8047003c00380b10c3e03aa005c019002e2dec1088b6a800b0004004800f001a49ec00e80db000a002c41182510042008c0008007016e2e3a011c0070002006400b802124f605b412880b716e208445c04021801a001c007800124f605b45c280a716cd007e0068009000218ec96180db017600ec02f8eac803b0064000825104d64a446da8ce10e5a34ac000801704d6039c80b401b83e2001405e4011800e000400c800f0162189c93d81832586094441180e1000621649e890d70021000e000800700320034007801700060b6c05886270c3e4b0c2338089076e0bfc7da80771cae05dc2b3805703b6402c284827b1fd6042c00f4019801e25f40004017801e0134000400f801a000c01e400d84a20004003806d040200349138627016100360008003019e003403682010c5d00360018abe80130784000c00700022ca4003800104a22cdc40f802f0012148c2eb896d10c200345918b2f0142025459280e3001d00360008251166e1fa4004c001165a07241288b37001200344a3894f216e21840fb8b31049e000c000802f155a080401a90d702122c94007c37f164d0036000800d08ca2cbc012802f04a22cdc007806d0402040427f874f0f3606643b69128801f03140018001001a11945978025005e2ab41288b37020213fc01a80f50e821e6c08484110c361db45938397035611241ef81630d9627542578b30801b0004597802500622c8c064800f0b1a080403888310019003e0018001004a094459b8aad128a251c48990b702d624040fb8b2521ae2cc2004c00100122cb2006c001001a187c00781ef1661003e00185f30026003c00ac013046a031411092c324f618ec37b813f03060e540348ead0032012c04c827d03b500360018051002a489c001800c802b000c02880150eda000c003800100260c64133803d0356008c060803101923c4200ac0070002004c18c8267165203f401f8b368027000c009824b0069004e00081310006099c317862700a2489c0678abe801f031401e400d80da00f2003c003001a067401e40038002003c001801d0442004a001c007051a001c001801b035e003c7068015019604cc00b400f801e00560628402801f001c09980150166008421c843b008a003a010c021000e0cdc0018e0f000e04cc00a80b3008a0fe40074021849a001a00ec003000e01cc707401b800e0fcc7078003800e00e400140178ed202ac04d4003800606bc0748164800703a400b801d070a000c00383ed080606bc677915f0512006c0108006803b03a4013838b000e10e464b8017035e33bc9038029008600ac099801c80570a442014029800e231c2bc87b5066e1d6a013c0070872325c00b8403035e09dc1c380e919de010c9038291003b000406b80dd0ed23acc6f981bd1d9d005e20180e9000e10e40d78cef002e007464b8893225900760d78cef000e10e41f6912d03c2252c22c92d90122030a00bc0ad015d00560728006802718cc598400f800e0bdc3b587690a4a03c40738ee6800f0054961800f0806004c255801d000e005c10f8015058600cc02980b5171d004e00a800f000e486c06d840313fe005400780072436036c00e8017043e100c23381e1035e143c045927b0026038c06980bb012e0e6c01380608027007400b821f0025009e3ed80ff0bd9007600780ed0805001e007840301da003c00a8221035e001c23392c3010e2bac6708054800f005c0078403002a06bc00381ef03c2019410f802d258603fc5754007802a003c00b821f0806001c009401781d2003a00ac1af00f1001e233843f03c208842dc921b004e0194077807510c60d2c00a801d095612a400b8006803b16e419a8137051d005e0f08065095612a4054831b0d8500560f08467087e088403a80bf25224e8c03d85c90681000601b800109fe00ac012805d00b6005404e84530eee005c3cd8945128e22348618913216e157c17a80cd0afe05b42028051097a019c2488039043e2e246e98b8e802b00dc02e801d005200f4031801500dd00a601b800100ba00a455b803900cd00a600e8001006e13fc015805d00b600340048029106200d4024862f171100d631380508053119407a81ab1e362614023401d8002119407a80370056009402e876d044e06ac0ae8ab7043e2e3c01a801d0e9e1e140cc8295065603ec2c980d8803b000407a802b004a017402c8029039203d42a68543003a058c042888a803b03d400e816280b313fc84186270046014201ac4ff00c6) (ReplayFast.packedGroup 0 0x60004913800e8007000400780070032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43259 : (runProg 6 (evenMask 217) (s43259,get4 s43259 0) p43259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h44 h56 h60 h64 h68 h78 h80 h84 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s43259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3067 60),Z7663,(R u1 Z3 1)⟩,⟨Z776,Z4364,Z776,Z776⟩,⟨(R Z1462 u124 124),Z5475,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2209,(R Z6738 u68 68),Z2209,Z2209⟩⟩,⟨⟨(R Z167 u20 20),Z3385,(R Z7796 u64 64),(R Z167 u20 20)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4828,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1655 u80 80),(R Z5794 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2397 45),(R Z6853 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3644,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1186,(R Z5004 u103 103),Z1186,Z1186⟩,⟨(R u44 Z1838 44),Z6178,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2587 49),Z7116,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z537,Z4013,Z537,Z537⟩,⟨Z1347,(R (R Z5136 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2001,Z6502,Z2001,Z2001⟩,⟨(R u56 Z2841 56),Z7507,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3198,Z7697,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2246 44),(R Z6769 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z268 u14 14),Z3495,Z7846,(R Z268 u14 14)⟩,⟨Z1091,(R Z4868 u103 103),Z1091,Z1091⟩,⟨Z1736,(R Z5966 u68 68),Z1736,Z1736⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6877 u64 64) u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z395,Z3725,Z395,Z395⟩,⟨(R u56 Z1211 56),(R (R Z5058 u14 14) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z1920 u103 103),Z6250,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7166 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z558,(R (R Z4124 u14 14) u78 78),Z558,Z558⟩,⟨Z1369,(R (R Z5159 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u56 Z2049 56),Z6578,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u49 Z2895 49),Z7541,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3263 u125 125) 127),Z7736,(R u1 Z45 1)⟩,⟨Z926,Z4744,Z926,Z926⟩,⟨(R u93 Z1533 93),Z5601,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),(R Z6810 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z300,Z3543,Z300,Z300⟩,⟨Z1133,(R (R Z4915 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1771,Z6038,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6973,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z459,Z3806,Z459,Z459⟩,⟨Z1254,(R (R Z5092 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1951,Z6378,Z1951,Z1951⟩,⟨Z2734,Z7284,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4154 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1401,Z5223,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z6662,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z7597,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,Z7761,(R u1 Z102 1)⟩,⟨(R u84 Z971 84),Z4770,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5700,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2331 45),(R Z6833 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z340,Z3595,Z340,Z340⟩,⟨Z1154,Z4969,Z1154,Z1154⟩,⟨Z1821,Z6102,Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z7014,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3873,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1318,(R (R Z5113 u14 14) u78 78),Z1318,Z1318⟩,⟨Z1973,(R Z6446 u64 64),Z1973,Z1973⟩,⟨Z2780,Z7383,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4182 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1423 60),Z5432,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2180,Z6702,Z2180,Z2180⟩,⟨(R u60 Z3008 60),Z7644,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u45 (R u29 Z3115 29) 45),Z7674,(R u1 Z7 1)⟩,⟨(R u16 Z785 16),Z4436,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1472 29),Z5494,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2231,(R Z6745 u68 68),Z2231,Z2231⟩⟩,⟨⟨(R u1 Z206 1),Z3422,Z7808,(R u1 Z206 1)⟩,⟨Z1042,Z4836,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6858 u68 68),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z365,Z3651,Z365,Z365⟩,⟨Z1192,Z5014,Z1192,Z1192⟩,⟨Z1856,Z6194,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z7132,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z543,Z4023,Z543,Z543⟩,⟨Z1352,(R (R Z5141 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u56 Z2033 56),Z6518,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2847 56),(R Z7511 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3206 u125 125),Z7707,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4630 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5552,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6776 u68 68),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z277,Z3501,Z277,Z277⟩,⟨Z1106,Z4887,Z1106,Z1106⟩,⟨Z1752,(R Z5986 u68 68),Z1752,Z1752⟩,⟨(R u49 Z2490 49),Z6889,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3733,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1222 u20 20),(R (R Z5062 u14 14) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R u84 Z2670 84),Z7207,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z562,(R (R Z4134 u14 14) u78 78),Z562,Z562⟩,⟨Z1381,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1381,Z1381⟩,⟨Z2071,Z6594,Z2071,Z2071⟩,⟨(R u113 Z2928 113),(R Z7545 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3306,(R Z7740 u64 64),(R u65 Z69 65)⟩,⟨Z936,(R (R Z4753 u14 14) u78 78),Z936,Z936⟩,⟨(R u29 Z1554 29),Z5615,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),(R Z6819 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z310,Z3564,Z310,Z310⟩,⟨Z1138,Z4924,Z1138,Z1138⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z6981 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨(R u93 Z1281 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,⟨(R u56 Z2746 56),Z7310,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1406,Z5245,Z1406,Z1406⟩,⟨(R u44 Z2138 44),Z6674,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2989,Z7609,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3353,Z7770,(R u65 Z126 65)⟩,⟨Z988,Z4782,Z988,Z988⟩,⟨Z1606,(R Z5727 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2337 45),(R Z6839 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3615,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1161,Z4977,Z1161,Z1161⟩,⟨(R u44 Z1826 44),Z6122,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2551 113),Z7029,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3877,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1327,Z1327⟩,⟨Z1982,Z6454,Z1982,Z1982⟩,⟨(R Z2784 u120 120),(R Z7394 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 Z729 16),Z4196,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u60 Z1432 60),Z5438,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2184 u108 108),(R Z6719 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3038 127),Z7649,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3179 u64 64),Z7680,(R u65 Z19 65)⟩,⟨(R u16 Z795 16),Z4534,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1481 29),Z5514,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2236 u108 108),(R Z6754 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3463,Z7815,(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),Z4847,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5899,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2444 16),(R (R Z6862 u64 64) u68 68),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z369,Z3677,Z369,Z369⟩,⟨Z1197,Z5022,Z1197,Z1197⟩,⟨(R (R Z1869 u68 68) u108 108),Z6214,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2605 113),Z7147,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,(R (R Z4052 u14 14) u78 78),Z547,Z547⟩,⟨Z1356,(R (R Z5148 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u56 Z2038 56),Z6538,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2856 56),Z7523,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3242 127),Z7721,(R u1 Z37 1)⟩,⟨(R Z904 u20 20),Z4734,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1504 29),Z5567,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2257 44),(R Z6797 u68 68),(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z289,Z3517,Z289,Z289⟩,⟨Z1112,(R (R Z4907 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1756,(R Z6006 u68 68),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6914,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1232 84),(R (R Z5066 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1940,Z6286,Z1940,Z1940⟩,⟨Z2705,Z7235,Z2705,Z2705⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4142 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1385,(R (R Z5176 u14 14) u78 78),Z1385,Z1385⟩,⟨(R (R Z2080 u103 103) u120 120),Z6610,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2942 u125 125),Z7568,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z7745,Z88⟩,⟨(R Z958 u20 20),(R (R Z4757 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1565 29),Z5633,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),(R Z6824 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z320,Z3574,Z320,Z320⟩,⟨Z1143,(R Z4929 u103 103),Z1143,Z1143⟩,⟨(R Z1812 u103 103),Z6078,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z6999,Z2522,Z2522⟩⟩,⟨⟨(R Z485 u14 14),Z3835,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1293 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1964,Z6410,Z1964,Z1964⟩,⟨(R u56 Z2750 56),(R Z7342 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z594,(R (R Z4164 u14 14) u78 78),Z594,Z594⟩,⟨Z1410,Z5283,Z1410,Z1410⟩,⟨(R u44 Z2150 44),Z6682,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2993 u124 124),Z7624,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3366,Z7774,(R u65 Z130 65)⟩,⟨(R u84 Z1020 84),Z4804,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1637,Z5745,Z1637,Z1637⟩,⟨(R u109 Z2360 109),(R Z6844 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z353,Z3619,Z353,Z353⟩,⟨Z1170,Z4984,Z1170,Z1170⟩,⟨Z1830,Z6138,Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z7060,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,⟨Z1333,(R (R Z5125 u14 14) u78 78),Z1333,Z1333⟩,⟨Z1989,Z6474,Z1989,Z1989⟩,⟨(R u56 Z2791 56),Z7489,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z742,Z4316,Z742,Z742⟩,⟨Z1442,Z5455,Z1442,Z1442⟩,⟨(R Z2188 u108 108),(R Z6725 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3049 u124 124),Z7654,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3183,Z7688,(R u65 Z23 65)⟩,⟨(R u16 (R Z799 u14 14) 16),(R Z4559 u103 103),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u93 Z1486 93),(R Z5524 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2240 u108 108),(R Z6759 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z247,Z3471,Z7840,Z247⟩,⟨(R u93 Z1077 93),Z4861,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z5939,Z1712,Z1712⟩,⟨Z2469,(R (R Z6873 u64 64) u68 68),Z2469,Z2469⟩⟩,⟨⟨(R u16 Z373 16),Z3684,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1203,Z5036,Z1203,Z1203⟩,⟨(R u45 Z1886 45),Z6242,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2615 113),(R Z7151 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z554,Z4094,Z554,Z554⟩,⟨Z1360,(R (R Z5152 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u56 Z2042 56),Z6558,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7531,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3246 127),Z7730,(R u1 Z41 1)⟩,⟨(R u84 Z921 84),Z4740,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1527 93),Z5579,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6804 u68 68),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z296,Z3536,Z296,Z296⟩,⟨Z1119,(R (R Z4911 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1762,(R Z6022 u68 68),Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1239 84),(R (R Z5088 u14 14) u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1946,Z6358,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z7257,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4148 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1394,Z5212,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z6622,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2958 60),Z7580,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,Z7755,(R u1 Z92 1)⟩,⟨(R u84 Z967 84),(R (R Z4761 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1582 93),Z5666,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),(R (R Z6828 u64 64) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z329,Z3589,Z329,Z329⟩,⟨Z1147,Z4957,Z1147,Z1147⟩,⟨(R Z1817 u103 103),Z6093,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),Z7007,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z3861,Z499,Z499⟩,⟨Z1309,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1309,Z1309⟩,⟨Z1969,Z6430,Z1969,Z1969⟩,⟨Z2770,(R Z7361 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4169 u14 14) u78 78),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1414,Z5418,Z1414,Z1414⟩,⟨Z2170,(R Z6687 u64 64),Z2170,Z2170⟩,⟨Z2997,Z7640,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z163,Z3373,Z7789,Z163⟩,⟨(R u84 Z1028 84),Z4815,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1647,Z5769,Z1647,Z1647⟩,⟨(R u45 Z2384 45),(R Z6848 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z357,Z3635,Z357,Z357⟩,⟨Z1177,Z4997,Z1177,Z1177⟩,⟨Z1834,Z6158,Z1834,Z1834⟩,⟨Z2575,Z7097,Z2575,Z2575⟩⟩,⟨⟨Z531,Z3983,Z531,Z531⟩,⟨Z1341,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1341,Z1341⟩,⟨Z1996,(R Z6489 u64 64),Z1996,Z1996⟩,⟨Z2803,Z7502,Z2803,Z2803⟩⟩,⟨⟨(R Z771 u80 80),Z4336,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u84 Z1450 84),Z5468,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2197 44),(R (R Z6730 u64 64) u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7658,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 (R u44 Z3068 44) 60),Z7665,(R u1 Z4 1)⟩,⟨(R u16 Z782 16),Z4378,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1468 29),Z5476,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,(R Z6740 u68 68),Z2215,Z2215⟩⟩,⟨⟨Z194,Z3405,Z7803,Z194⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4830 u103 103),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1656 u80 80),Z5796,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2409 109),(R Z6854 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3645,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1187,Z5005,Z1187,Z1187⟩,⟨Z1845,Z6182,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z7118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z539,Z4015,Z539,Z539⟩,⟨Z1348,(R (R Z5138 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2002,Z6510,Z2002,Z2002⟩,⟨(R u56 Z2843 56),Z7508,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3199,Z7702,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2247 44),(R Z6773 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R Z269 u14 14),Z3496,(R Z7847 u64 64),(R Z269 u14 14)⟩,⟨Z1095,Z4874,Z1095,Z1095⟩,⟨Z1737,(R Z5974 u68 68),Z1737,Z1737⟩,⟨(R Z2485 u80 80),(R Z6881 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3726,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u56 Z1216 56),(R (R Z5059 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1924,Z6254,Z1924,Z1924⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7183,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z559,(R (R Z4130 u14 14) u78 78),Z559,Z559⟩,⟨Z1374,(R (R Z5160 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u56 Z2050 56),Z6582,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2916,Z7542,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3293 127),Z7737,(R u65 Z66 65)⟩,⟨Z927,Z4745,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5603,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2301 45),(R Z6813 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z304,Z3547,Z304,Z304⟩,⟨Z1134,(R (R Z4916 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1772,Z6046,Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6974,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z462,Z3823,Z462,Z462⟩,⟨(R u29 Z1255 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,Z6382,Z1953,Z1953⟩,⟨(R u56 Z2736 56),Z7285,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4155 u14 14) u78 78),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1402,Z5229,Z1402,Z1402⟩,⟨(R u109 Z2128 109),Z6666,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,Z7599,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,(R Z7762 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z972 84),Z4772,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1593 93),Z5712,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2332 45),(R Z6834 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z343,Z3596,Z343,Z343⟩,⟨Z1155,Z4970,Z1155,Z1155⟩,⟨Z1822,Z6106,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z7015 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3874,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,(R (R Z5116 u14 14) u78 78),Z1321,Z1321⟩,⟨Z1974,Z6449,Z1974,Z1974⟩,⟨(R Z2781 u120 120),(R Z7387 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4183 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1425,Z5434,Z1425,Z1425⟩,⟨Z2181,(R Z6706 u64 64),Z2181,Z2181⟩,⟨(R u60 Z3009 60),Z7646,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3124 29) 45),Z7676,(R u1 Z8 1)⟩,⟨(R u16 Z786 16),Z4518,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1473 29),Z5497,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,(R Z6746 u68 68),Z2232,Z2232⟩⟩,⟨⟨Z218,Z3427,Z7809,Z218⟩,⟨(R u29 Z1044 29),Z4840,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R Z6859 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z366,Z3671,Z366,Z366⟩,⟨Z1193,Z5016,Z1193,Z1193⟩,⟨(R (R Z1866 u68 68) u108 108),Z6198,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2602 113),Z7134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z544,Z4027,Z544,Z544⟩,⟨Z1353,(R (R Z5142 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2034,Z6522,Z2034,Z2034⟩,⟨(R u56 Z2850 56),Z7514,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3207 u125 125),Z7709,(R u65 Z34 65)⟩,⟨Z883,(R Z4632 u103 103),Z883,Z883⟩,⟨Z1500,Z5553,Z1500,Z1500⟩,⟨(R u44 Z2253 44),(R (R Z6778 u64 64) u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z283,Z3503,Z283,Z283⟩,⟨Z1107,Z4889,Z1107,Z1107⟩,⟨Z1753,(R Z5990 u68 68),Z1753,Z1753⟩,⟨(R u49 Z2493 49),Z6890,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3735,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u84 Z1228 84),(R (R Z5063 u14 14) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1935,Z6274,Z1935,Z1935⟩,⟨(R (R Z2675 u120 120) u124 124),Z7227,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z563,(R (R Z4135 u14 14) u78 78),Z563,Z563⟩,⟨Z1382,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1382,Z1382⟩,⟨Z2074,(R Z6598 u64 64),Z2074,Z2074⟩,⟨(R u113 Z2933 113),Z7557,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3316 u120 120) u124 124),Z7742,(R u65 Z70 65)⟩,⟨Z953,(R (R Z4754 u14 14) u78 78),Z953,Z953⟩,⟨(R u29 Z1555 29),Z5623,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),(R Z6820 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z314,Z3566,Z314,Z314⟩,⟨Z1140,Z4925,Z1140,Z1140⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨(R u113 Z2518 113),Z6982,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z479,Z3830,Z479,Z479⟩,⟨(R u93 Z1286 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,(R Z6398 u64 64),Z1960,Z1960⟩,⟨(R u56 Z2747 56),Z7312,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1407,Z5256,Z1407,Z1407⟩,⟨(R u44 Z2140 44),Z6675,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2990,Z7610,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3355,Z7771,(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),Z4799,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u16 Z1620 16),Z5733,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2356 109),(R Z6840 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z350 u103 103),Z3616,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1165,Z4979,Z1165,Z1165⟩,⟨(R u44 Z1827 44),Z6126,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2552 113),(R Z7030 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3878,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1328,(R (R Z5120 u14 14) u78 78),Z1328,Z1328⟩,⟨Z1983,Z6458,Z1983,Z1983⟩,⟨(R Z2786 u120 120),Z7395,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4210,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1434 u20 20),Z5441,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2185 u108 108),(R Z6720 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3042 127),Z7650,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3180 u64 64),(R Z7681 u64 64),(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z4546,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1483 29),Z5515,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2237 u108 108),(R Z6755 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,Z7833,(R u65 Z233 65)⟩,⟨Z1065,Z4849,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5907,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6869 u68 68),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩⟩,⟨⟨(R u16 Z370 16),Z3680,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1198,Z5027,Z1198,Z1198⟩,⟨(R (R Z1870 u68 68) u108 108),Z6218,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2612 113),Z7148,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,Z4067,Z548,Z548⟩,⟨Z1357,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1357,Z1357⟩,⟨Z2039,Z6546,Z2039,Z2039⟩,⟨(R u56 Z2859 56),Z7526,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3243 127),Z7724,(R u1 Z38 1)⟩,⟨(R Z906 u20 20),Z4736,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1505 29),Z5570,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6798 u68 68),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z292,Z3527,Z292,Z292⟩,⟨Z1114,(R (R Z4908 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1759,(R Z6010 u68 68),Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6927,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z429,Z3756,Z429,Z429⟩,⟨(R u84 Z1233 84),(R (R Z5067 u14 14) u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1941,(R Z6290 u64 64),Z1941,Z1941⟩,⟨(R u113 Z2708 113),Z7236,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,(R (R Z4143 u14 14) u78 78),Z567,Z567⟩,⟨Z1389,(R (R Z5178 u14 14) u78 78),Z1389,Z1389⟩,⟨(R (R Z2081 u103 103) u120 120),Z6611,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2946,Z7569,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,Z7746,(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R (R Z4758 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1567 29),Z5636,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),(R Z6825 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z321,Z3575,Z321,Z321⟩,⟨Z1144,Z4935,Z1144,Z1144⟩,⟨(R Z1813 u103 103),Z6082,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),(R Z7000 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R u93 Z1299 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,Z6414,Z1966,Z1966⟩,⟨Z2754,Z7345,Z2754,Z2754⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4166 u14 14) u78 78),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1411,(R Z5286 u103 103),Z1411,Z1411⟩,⟨(R u44 Z2151 44),Z6683,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2994 u124 124),Z7625,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3368,Z7782,(R Z139 u68 68)⟩,⟨(R u84 Z1022 84),Z4806,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1641,Z5754,Z1641,Z1641⟩,⟨(R u109 Z2361 109),(R Z6845 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z354,Z3620,Z354,Z354⟩,⟨Z1171,Z4986,Z1171,Z1171⟩,⟨Z1831,Z6146,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z7083,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z522,(R (R Z3978 u14 14) u78 78),Z522,Z522⟩,⟨Z1335,(R (R Z5127 u14 14) u78 78),Z1335,Z1335⟩,⟨Z1990,Z6478,Z1990,Z1990⟩,⟨(R u56 Z2793 56),Z7493,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z750,Z4326,Z750,Z750⟩,⟨(R u84 Z1444 84),Z5458,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,(R Z6726 u68 68),Z2189,Z2189⟩,⟨(R u60 Z3054 60),Z7655,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3195,Z7689,(R u65 Z24 65)⟩,⟨(R u16 Z802 16),(R Z4560 u103 103),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,(R Z6760 u68 68),Z2241,Z2241⟩⟩,⟨⟨Z257,Z3488,(R Z7841 u64 64),Z257⟩,⟨(R u93 Z1082 93),Z4862,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,(R Z5954 u68 68),Z1723,Z1723⟩,⟨Z2475,(R Z6874 u68 68),Z2475,Z2475⟩⟩,⟨⟨Z382,Z3686,Z382,Z382⟩,⟨Z1204,Z5037,Z1204,Z1204⟩,⟨(R u109 Z1905 109),Z6245,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z7159,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,(R (R Z4121 u14 14) u78 78),Z555,Z555⟩,⟨Z1362,(R (R Z5155 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u56 Z2044 56),Z6562,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7534,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R Z3258 u125 125) 127),(R Z7731 u64 64),(R u1 Z42 1)⟩,⟨(R u84 Z922 84),Z4741,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1528 93),Z5587,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2264 44),(R (R Z6805 u64 64) u68 68),(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R Z297 u78 78),Z3538,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1121,(R (R Z4912 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1763,(R (R Z6026 u64 64) u68 68),Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z6951,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1241,(R (R Z5089 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1947,Z6362,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z7278,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4149 u14 14) u78 78),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨(R u109 Z2115 109),(R Z6626 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2959 60),Z7588,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3331,(R Z7758 u64 64),(R u1 Z99 1)⟩,⟨(R u84 Z968 84),(R (R Z4762 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5667,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2326 109),(R Z6829 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z331,Z3591,Z331,Z331⟩,⟨Z1148,Z4961,Z1148,Z1148⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z7008 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3864,Z500,Z500⟩,⟨Z1311,(R (R Z5108 u14 14) u78 78),Z1311,Z1311⟩,⟨Z1970,Z6434,Z1970,Z1970⟩,⟨Z2777,(R Z7369 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4170 u14 14) u78 78),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1416,Z5419,Z1416,Z1416⟩,⟨Z2171,Z6690,Z2171,Z2171⟩,⟨(R Z2998 u124 124),Z7641,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3375,(R Z7790 u64 64),(R Z164 u20 20)⟩,⟨(R u84 Z1030 84),Z4816,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1650,Z5772,Z1650,Z1650⟩,⟨(R u45 Z2386 45),(R Z6850 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3639,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1180,Z5000,Z1180,Z1180⟩,⟨(R u44 Z1835 44),Z6162,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2576 49),Z7108,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z533,Z3990,Z533,Z533⟩,⟨Z1342,(R (R Z5131 u14 14) u78 78),Z1342,Z1342⟩,⟨Z1998,(R Z6490 u64 64),Z1998,Z1998⟩,⟨(R u127 Z2828 127),Z7503,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4338 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1451,Z5471,Z1451,Z1451⟩,⟨(R u44 Z2198 44),(R Z6734 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z3061 60),(R Z7659 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 (R u44 Z3072 44) 60),(R Z7666 u64 64),(R u1 Z5 1)⟩,⟨(R u16 Z783 16),Z4384,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1470 29),Z5479,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,(R Z6742 u68 68),Z2229,Z2229⟩⟩,⟨⟨(R u1 Z195 1),Z3410,Z7804,(R u1 Z195 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4831,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R Z1657 u80 80),Z5809,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6855 u64 64) u68 68),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z363,Z3647,Z363,Z363⟩,⟨Z1190,Z5007,Z1190,Z1190⟩,⟨Z1847,Z6186,Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z7120,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z541,(R Z4019 u103 103),Z541,Z541⟩,⟨Z1349,(R (R Z5139 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u56 Z2844 56),Z7509,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3202,Z7703,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5545,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6774 u68 68),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z270,Z3498,(R Z7848 u64 64),Z270⟩,⟨Z1096,(R Z4876 u103 103),Z1096,Z1096⟩,⟨Z1749,(R Z5978 u68 68),Z1749,Z1749⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6882 u64 64) u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3729,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u56 Z1217 56),(R (R Z5060 u14 14) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1925,Z6258,Z1925,Z1925⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7187 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z560,(R (R Z4131 u14 14) u78 78),Z560,Z560⟩,⟨Z1377,(R (R Z5163 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2067,Z6586,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7543,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3294 127),Z7738,(R u65 Z67 65)⟩,⟨Z928,Z4749,Z928,Z928⟩,⟨(R Z1552 u78 78),Z5606,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2303 45),(R Z6815 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z308,Z3550,Z308,Z308⟩,⟨Z1135,(R (R Z4919 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨(R u113 Z2515 113),Z6977,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z469,Z3826,Z469,Z469⟩,⟨(R u29 Z1260 29),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1954,Z6386,Z1954,Z1954⟩,⟨(R u56 Z2738 56),(R Z7291 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z579,(R (R Z4156 u14 14) u78 78),Z579,Z579⟩,⟨Z1403,Z5230,Z1403,Z1403⟩,⟨Z2133,(R Z6670 u64 64),Z2133,Z2133⟩,⟨Z2979,Z7603,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,(R Z7765 u64 64),(R u1 Z104 1)⟩,⟨Z979,Z4775,Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5717 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2334 45),(R Z6836 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z347,Z3613,Z347,Z347⟩,⟨Z1158,(R Z4971 u103 103),Z1158,Z1158⟩,⟨(R u44 Z1823 44),Z6114,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2549 113),Z7025,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3875,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,(R (R Z5117 u14 14) u78 78),Z1322,Z1322⟩,⟨Z1975,Z6450,Z1975,Z1975⟩,⟨(R Z2782 u120 120),Z7390,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4184 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1426 60),Z5436,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2182,(R Z6710 u64 64),Z2182,Z2182⟩,⟨(R Z3025 u63 63),Z7647,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 (R u29 Z3125 29) 45),Z7678,(R u1 Z12 1)⟩,⟨(R u16 Z787 16),Z4519,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1474 29),Z5501,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,(R Z6748 u68 68),Z2233,Z2233⟩⟩,⟨⟨(R u65 Z221 65),Z3460,Z7810,(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),(R Z4841 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5830 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6860 u68 68),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u16 Z367 16),Z3672,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1195,Z5019,Z1195,Z1195⟩,⟨(R Z1867 u68 68),Z6202,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2603 113),(R Z7136 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,(R (R Z4050 u14 14) u78 78),Z545,Z545⟩,⟨Z1354,(R (R Z5143 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2035,(R Z6530 u64 64),Z2035,Z2035⟩,⟨(R u56 Z2852 56),Z7517,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z35,(R Z3208 u125 125),Z7710,Z35⟩,⟨Z900,Z4654,Z900,Z900⟩,⟨(R u29 Z1501 29),(R Z5560 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6794 u68 68),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨Z285,Z3505,Z285,Z285⟩,⟨Z1108,(R (R Z4904 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1754,(R Z5994 u68 68),Z1754,Z1754⟩,⟨(R u49 Z2494 49),Z6893,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3738,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1229,(R (R Z5064 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨Z2681,Z7229,Z2681,Z2681⟩⟩,⟨⟨Z564,(R (R Z4136 u14 14) u78 78),Z564,Z564⟩,⟨Z1383,(R (R Z5172 u14 14) u78 78),Z1383,Z1383⟩,⟨(R (R Z2077 u103 103) u120 120),Z6606,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z7558,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,Z7743,(R u65 Z71 65)⟩,⟨Z954,(R (R Z4755 u14 14) u78 78),Z954,Z954⟩,⟨(R u29 Z1556 29),(R Z5627 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),(R Z6821 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z315,Z3568,Z315,Z315⟩,⟨Z1141,Z4927,Z1141,Z1141⟩,⟨Z1800,Z6066,Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z6984,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3831,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1287 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z6402,Z1962,Z1962⟩,⟨(R u56 Z2748 56),(R Z7319 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4162 u14 14) u78 78),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1408,Z5263,Z1408,Z1408⟩,⟨Z2145,Z6678,Z2145,Z2145⟩,⟨Z2991,Z7618,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3357,Z7772,(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),Z4801,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u16 Z1623 16),Z5736,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2357 109),(R Z6842 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3617,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨Z1828,Z6130,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z7034,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1329,(R (R Z5121 u14 14) u78 78),Z1329,Z1329⟩,⟨Z1984,Z6462,Z1984,Z1984⟩,⟨Z2787,(R Z7396 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z733 16),(R Z4222 u103 103),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1440,Z5443,Z1440,Z1440⟩,⟨(R Z2186 u108 108),(R Z6722 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3043 127),(R Z7651 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3181 u64 64),Z7685,(R u65 Z21 65)⟩,⟨(R u16 Z797 16),Z4555,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1484 93),Z5516,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2238 u108 108),(R Z6756 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3467,Z7834,(R u65 Z239 65)⟩,⟨(R u93 Z1070 93),Z4854,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5915,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2450 16),(R Z6870 u68 68),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u16 Z371 16),Z3682,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1199,(R Z5031 u103 103),Z1199,Z1199⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z7149,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z550,Z4087,Z550,Z550⟩,⟨Z1358,(R (R Z5150 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u56 Z2040 56),Z6550,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7528,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3244 127),Z7725,(R u1 Z39 1)⟩,⟨(R Z907 u20 20),Z4737,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1507 29),Z5572,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6801 u68 68),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3528,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1117,(R (R Z4909 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1760,(R Z6014 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R Z6931 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,(R (R Z5068 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7248,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,(R (R Z4146 u14 14) u78 78),Z568,Z568⟩,⟨Z1390,(R (R Z5181 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨(R u60 Z2950 60),Z7576,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R Z7747 u64 64),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),(R (R Z4759 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),(R Z6826 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z323,Z3577,Z323,Z323⟩,⟨Z1145,Z4955,Z1145,Z1145⟩,⟨(R Z1814 u103 103),Z6086,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),Z7001,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z489,Z3855,Z489,Z489⟩,⟨Z1304,(R (R Z5105 u14 14) u78 78),Z1304,Z1304⟩,⟨Z1967,Z6418,Z1967,Z1967⟩,⟨Z2768,(R Z7352 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4167 u14 14) u78 78),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1412,(R Z5290 u103 103),Z1412,Z1412⟩,⟨(R u44 Z2152 44),(R Z6685 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2995 u124 124),Z7638,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z3370,Z7783,Z159⟩,⟨(R u84 Z1024 84),Z4811,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1643,(R Z5761 u103 103),Z1643,Z1643⟩,⟨(R u109 Z2363 109),(R Z6846 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3632,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1172,Z4991,Z1172,Z1172⟩,⟨(R u44 Z1832 44),Z6150,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2557 113),Z7085,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z524,(R (R Z3979 u14 14) u78 78),Z524,Z524⟩,⟨Z1336,(R (R Z5128 u14 14) u78 78),Z1336,Z1336⟩,⟨Z1994,Z6482,Z1994,Z1994⟩,⟨(R u56 Z2794 56),Z7496,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z767,Z4332,Z767,Z767⟩,⟨Z1445,Z5459,Z1445,Z1445⟩,⟨(R u44 Z2191 44),(R Z6728 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7656,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3196,Z7691,(R u65 Z25 65)⟩,⟨(R u16 (R Z803 u14 14) 16),Z4584,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2244 44),(R Z6765 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z263,Z3489,(R Z7842 u64 64),Z263⟩,⟨(R u93 Z1083 93),Z4863,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,(R Z5958 u68 68),Z1734,Z1734⟩,⟨(R Z2482 u108 108),(R Z6875 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z383,Z3688,Z383,Z383⟩,⟨(R u56 Z1205 56),Z5042,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z1906 109),Z6246,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z7163,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,(R (R Z4122 u14 14) u78 78),Z556,Z556⟩,⟨Z1365,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1365,Z1365⟩,⟨(R u56 Z2046 56),(R Z6566 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7537,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3260 u125 125) 127),Z7733,(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z4742,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),(R Z6806 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3540,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1125,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1125,Z1125⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6971,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1244 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1948,Z6366,Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z7279,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z573,(R (R Z4151 u14 14) u78 78),Z573,Z573⟩,⟨Z1396,Z5215,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z6654,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2961 60),Z7589,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,Z7759,(R u1 Z100 1)⟩,⟨(R u84 Z969 84),(R (R Z4763 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1590 93),Z5670,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6830 u68 68),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z332,Z3593,Z332,Z332⟩,⟨Z1149,Z4964,Z1149,Z1149⟩,⟨Z1819,Z6095,Z1819,Z1819⟩,⟨(R u49 Z2529 49),Z7011,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨Z1315,(R (R Z5109 u14 14) u78 78),Z1315,Z1315⟩,⟨Z1971,Z6438,Z1971,Z1971⟩,⟨Z2778,Z7375,Z2778,Z2778⟩⟩,⟨⟨Z618,(R (R Z4171 u14 14) u78 78),Z618,Z618⟩,⟨(R u60 Z1417 60),Z5420,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2172,Z6694,Z2172,Z2172⟩,⟨Z2999,(R Z7642 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3382,(R Z7793 u64 64),(R Z165 u20 20)⟩,⟨(R u84 Z1033 84),Z4817,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1653 u80 80),Z5774,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2393 45),(R Z6851 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z359,Z3641,Z359,Z359⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨(R u44 Z1836 44),(R Z6166 u64 64),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2578 49),Z7110,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z534,Z3996,Z534,Z534⟩,⟨Z1343,(R (R Z5132 u14 14) u78 78),Z1343,Z1343⟩,⟨Z1999,Z6494,Z1999,Z1999⟩,⟨(R u127 Z2831 127),Z7504,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4340 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u84 Z1453 84),(R Z5473 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2199 44),(R Z6736 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7661,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u60 Z3074 60) u64 64),Z7673,(R u1 Z6 1)⟩,⟨(R u16 Z784 16),(R Z4392 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1471 29),Z5492,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,(R Z6743 u68 68),Z2230,Z2230⟩⟩,⟨⟨(R u1 Z200 1),Z3413,Z7806,(R u1 Z200 1)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4833,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1658 u80 80),(R Z5818 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2412 109),(R Z6857 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3649,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1191,Z5010,Z1191,Z1191⟩,⟨Z1850,Z6190,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z7129,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,(R Z4020 u103 103),Z542,Z542⟩,⟨Z1350,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1350,Z1350⟩,⟨Z2032,Z6515,Z2032,Z2032⟩,⟨(R u56 Z2846 56),Z7510,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3205 u125 125),Z7706,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),Z5546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6775 u68 68),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨Z276,Z3500,(R Z7852 u64 64),Z276⟩,⟨Z1101,(R Z4881 u103 103),Z1101,Z1101⟩,⟨Z1751,(R Z5982 u68 68),Z1751,Z1751⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6883 u64 64) u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z402 u68 68),Z3732,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u56 Z1221 56),(R (R Z5061 u14 14) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1930,Z6262,Z1930,Z1930⟩,⟨(R u84 Z2664 84),Z7203,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z561,(R (R Z4132 u14 14) u78 78),Z561,Z561⟩,⟨Z1380,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1380,Z1380⟩,⟨Z2069,Z6590,Z2069,Z2069⟩,⟨(R u113 Z2927 113),Z7544,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3300 127),Z7739,(R u65 Z68 65)⟩,⟨Z934,(R (R Z4751 u14 14) u78 78),Z934,Z934⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R u45 Z2312 45),(R Z6818 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z309,Z3563,Z309,Z309⟩,⟨Z1137,Z4923,Z1137,Z1137⟩,⟨Z1788,Z6054,Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z6980,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,⟨(R u29 Z1267 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1956,Z6390,Z1956,Z1956⟩,⟨Z2742,Z7308,Z2742,Z2742⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1404,Z5240,Z1404,Z1404⟩,⟨Z2136,Z6673,Z2136,Z2136⟩,⟨Z2982,Z7607,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3352,(R Z7767 u64 64),(R u65 Z125 65)⟩,⟨Z980,Z4778,Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5719,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2335 45),(R Z6837 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3614,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1160,Z4974,Z1160,Z1160⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u113 Z2550 113),Z7028,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,Z3876,Z509,Z509⟩,⟨Z1323,(R (R Z5118 u14 14) u78 78),Z1323,Z1323⟩,⟨Z1976,Z6451,Z1976,Z1976⟩,⟨(R Z2783 u120 120),(R Z7391 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z724,Z4194,Z724,Z724⟩,⟨(R u60 Z1429 60),Z5437,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2183 u108 108),(R Z6713 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3037 127),Z7648,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,Z7679,(R u1 Z18 1)⟩,⟨(R u16 Z794 16),(R Z4522 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1477 29),Z5510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,(R Z6753 u68 68),Z2235,Z2235⟩⟩,⟨⟨(R u65 Z227 65),Z3462,(R Z7811 u64 64),(R u65 Z227 65)⟩,⟨(R u29 Z1056 29),Z4844,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5845,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R Z6861 u68 68),Z2435,Z2435⟩⟩,⟨⟨(R u16 Z368 16),Z3675,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1196,(R Z5021 u103 103),Z1196,Z1196⟩,⟨(R (R Z1868 u68 68) u108 108),Z6210,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2604 113),Z7146,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,(R (R Z4051 u14 14) u78 78),Z546,Z546⟩,⟨Z1355,(R (R Z5146 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u56 Z2036 56),Z6534,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2853 56),Z7522,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3209 u125 125),Z7720,(R u1 Z36 1)⟩,⟨Z901,(R (R Z4733 u14 14) u78 78),Z901,Z901⟩,⟨(R u29 Z1502 29),Z5566,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6796 u68 68),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨Z286,Z3506,Z286,Z286⟩,⟨Z1111,(R (R Z4906 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1755,(R Z5998 u68 68),Z1755,Z1755⟩,⟨(R u49 Z2497 49),Z6896,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z406,Z3739,Z406,Z406⟩,⟨Z1230,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1230,Z1230⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z7233,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z565,(R (R Z4138 u14 14) u78 78),Z565,Z565⟩,⟨Z1384,(R (R Z5173 u14 14) u78 78),Z1384,Z1384⟩,⟨(R (R Z2079 u103 103) u120 120),Z6609,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z7559,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3318,Z7744,(R Z87 u68 68)⟩,⟨(R Z957 u20 20),(R (R Z4756 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),Z5632,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),(R Z6823 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z318,Z3572,Z318,Z318⟩,⟨Z1142,Z4928,Z1142,Z1142⟩,⟨Z1811,Z6070,Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6987,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z483,Z3832,Z483,Z483⟩,⟨(R u93 Z1292 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,⟨(R u56 Z2749 56),(R Z7331 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4163 u14 14) u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1409,(R Z5277 u103 103),Z1409,Z1409⟩,⟨(R u44 Z2147 44),Z6681,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2992,Z7623,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3359,Z7773,(R u65 Z129 65)⟩,⟨(R u84 Z1019 84),Z4802,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1628 u64 64),Z5738,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2358 109),(R Z6843 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3618,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1169,(R Z4983 u103 103),Z1169,Z1169⟩,⟨(R u44 Z1829 44),Z6134,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2554 113),Z7058,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,⟨Z1330,(R (R Z5122 u14 14) u78 78),Z1330,Z1330⟩,⟨Z1987,Z6470,Z1987,Z1987⟩,⟨(R u56 Z2790 56),(R Z7397 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z741,Z4314,Z741,Z741⟩,⟨(R u84 Z1441 84),Z5452,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2187,(R Z6723 u68 68),Z2187,Z2187⟩,⟨(R u127 Z3044 127),Z7652,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3182 u64 64),(R Z7686 u64 64),(R u65 Z22 65)⟩,⟨(R u16 (R Z798 u14 14) 16),Z4556,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u93 Z1485 93),Z5522,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2239 u108 108),(R Z6758 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z244,Z3469,Z7835,Z244⟩,⟨(R u93 Z1076 93),(R Z4860 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5935,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6872 u68 68),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z372,Z3683,Z372,Z372⟩,⟨Z1201,(R Z5034 u103 103),Z1201,Z1201⟩,⟨(R u45 Z1873 45),Z6238,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z7150,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,(R Z4091 u103 103),Z551,Z551⟩,⟨Z1359,(R (R Z5151 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2041,Z6554,Z2041,Z2041⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7530 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3245 127),(R Z7726 u64 64),(R u1 Z40 1)⟩,⟨(R u84 Z920 84),Z4739,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1509 29),Z5575,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6803 u68 68),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3531,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1118,(R (R Z4910 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1761,(R Z6018 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6947,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1238 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1945,Z6354,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z7249,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4147 u14 14) u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1391,(R (R Z5185 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z6618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,(R Z7577 u64 64),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,Z7754,(R u1 Z91 1)⟩,⟨Z962,(R (R (R Z4760 u14 14) u78 78) u103 103),Z962,Z962⟩,⟨(R u93 Z1581 93),Z5658,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),(R Z6827 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z328,Z3585,Z328,Z328⟩,⟨Z1146,Z4956,Z1146,Z1146⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z7004,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z495,Z3860,Z495,Z495⟩,⟨Z1307,(R (R Z5106 u14 14) u78 78),Z1307,Z1307⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨Z2769,Z7354,Z2769,Z2769⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4168 u14 14) u78 78),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1413,Z5296,Z1413,Z1413⟩,⟨Z2156,(R Z6686 u64 64),Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z7639,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3372,(R Z7786 u64 64),(R Z162 u20 20)⟩,⟨(R u84 Z1026 84),Z4814,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1645,(R Z5762 u103 103),Z1645,Z1645⟩,⟨(R u45 Z2383 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z356,Z3633,Z356,Z356⟩,⟨Z1173,(R Z4994 u103 103),Z1173,Z1173⟩,⟨(R u44 Z1833 44),Z6154,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2558 113),Z7087,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z528,(R (R Z3980 u14 14) u78 78),Z528,Z528⟩,⟨Z1337,(R (R Z5129 u14 14) u78 78),Z1337,Z1337⟩,⟨Z1995,Z6486,Z1995,Z1995⟩,⟨(R u56 Z2797 56),Z7501,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z768,Z4334,Z768,Z768⟩,⟨(R u84 Z1447 84),Z5464,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2194 44),(R Z6729 u68 68),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u60 Z3056 60),Z7657,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3197,Z7692,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6768 u68 68),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨Z266,Z3491,Z7844,Z266⟩,⟨(R u93 Z1088 93),Z4866,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,(R Z5962 u68 68),Z1735,Z1735⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6876 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z389,Z3719,Z389,Z389⟩,⟨(R u56 Z1210 56),Z5049,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1917 109),Z6247,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z7165,Z2628,Z2628⟩⟩,⟨⟨Z557,(R (R Z4123 u14 14) u78 78),Z557,Z557⟩,⟨Z1368,(R (R Z5158 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u56 Z2047 56),Z6570,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2893,Z7540,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3261 u125 125) 127),Z7735,(R u1 Z44 1)⟩,⟨(R u84 Z924 84),(R Z4743 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1531 93),Z5596,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),(R Z6808 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3542,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1131,(R (R Z4914 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1770,Z6034,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6972,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z455,Z3803,Z455,Z455⟩,⟨(R Z1251 u120 120),(R (R Z5091 u14 14) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1950,Z6370,Z1950,Z1950⟩,⟨(R Z2731 u125 125),Z7280,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4152 u14 14) u78 78),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),Z7592,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,Z7760,(R u1 Z101 1)⟩,⟨(R u84 Z970 84),(R (R Z4766 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1591 93),(R Z5682 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,(R Z6831 u68 68),Z2329,Z2329⟩⟩,⟨⟨Z334,Z3594,Z334,Z334⟩,⟨Z1153,Z4968,Z1153,Z1153⟩,⟨(R u44 Z1820 44),(R Z6098 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2530 49),Z7012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,Z3868,Z505,Z505⟩,⟨Z1316,(R (R Z5110 u14 14) u78 78),Z1316,Z1316⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨Z2779,(R Z7376 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4172 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1420 60),Z5426,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2179,(R Z6698 u64 64),Z2179,Z2179⟩,⟨(R u60 Z3003 60),Z7643,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3384,(R Z7795 u64 64),(R Z166 u20 20)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R Z4818 u103 103),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1654,(R Z5791 u103 103),Z1654,Z1654⟩,⟨(R u45 Z2395 45),(R Z6852 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z360,Z3642,Z360,Z360⟩,⟨Z1184,Z5003,Z1184,Z1184⟩,⟨Z1837,Z6170,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7115,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z536,Z4012,Z536,Z536⟩,⟨Z1345,(R (R Z5133 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2000,Z6498,Z2000,Z2000⟩,⟨(R (R Z2836 u103 103) u120 120),Z7506,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4342,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u84 Z1456 84),Z5474,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2204,(R Z6737 u68 68),Z2204,Z2204⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7662,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43259 ok43259)
