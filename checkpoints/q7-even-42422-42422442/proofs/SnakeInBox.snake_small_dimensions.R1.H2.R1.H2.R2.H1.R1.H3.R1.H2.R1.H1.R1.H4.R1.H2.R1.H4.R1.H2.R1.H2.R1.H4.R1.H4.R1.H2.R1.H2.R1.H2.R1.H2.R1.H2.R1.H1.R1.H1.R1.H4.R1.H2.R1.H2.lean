import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s23389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 57349) (lf 57349)) (node (lf 352291) (lf 7379562416274619760686) (lf 352291) (lf 352291)) (node (lf 140750441922744) (lf 129751499767816) (lf 140750441922744) (lf 140750441922744)) (lf 860201)) (node (node (lf 79790579942186610048679940) (lf 94567664025616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 698140414741495816) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 108862791794726) (lf 59929625468997) (lf 59929625468997)) (lf 974905)) (node (node (lf 7527046286980775231620) (lf 8264898035527627112476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 368657) (lf 891797948303196180) (lf 368657) (lf 368657)) (node (lf 135804653068487) (lf 1153052362329145452) (lf 135804653068487) (lf 135804653068487)) (lf 3211559)) (node (node (lf 47830836371475) (lf 6641602578033813061672) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655833) (lf 891813891691561016) (lf 3825655833) (lf 3825655833)) (lf 1826975) (lf 878297594512916496))) (node (node (node (lf 1335443) (lf 963882483530252364) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 8264961099116549947444) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758963909) (lf 9076689871766028861448) (lf 13758963909) (lf 13758963909)) (lf 8389501005)) (node (node (lf 110512261111941) (lf 9298059812248247402512) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154485291) (lf 1130534357481406472) (lf 3154485291) (lf 3154485291)) (node (lf 1958091) (lf 129755660517446) (lf 1958091) (lf 1958091)) (lf 1153060609606975708)) (node (node (lf 10671480971) (lf 98966515908636) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 11141341222) (lf 31339638464533) (lf 31339638464533)) (lf 598041) (lf 3506497)) (node (node (lf 118209782210711) (lf 8265006128515753967656) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 1130533261996294212) (lf 106115288703129) (lf 106115288703129)) (lf 1892547) (lf 900827138058944536))) (node (node (node (lf 13221568645) (lf 7379382255796850196496) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 117659958689846) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 129751902421006) (lf 15503909063) (lf 15503909063)) (lf 16040943791)) (node (node (lf 11476787339) (lf 7084306412609045069848) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 891797947766325260) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843401) (lf 8560036937906308562980) (lf 1843401) (lf 1843401)) (lf 3350935)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 16510050422) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1728715) (lf 3539277)) (node (node (lf 828746454143238280) (lf 7084360466799689891884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1130537660177088582) (lf 1400987) (lf 1400987)) (lf 6778560549) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (node (lf 3825541159) (lf 112163608428616) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 17181081620) (lf 15638012103) (lf 15638012103)) (lf 139104664461493)) (node (node (lf 112710479093899) (lf 7896107267041817853976) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 1130511268139532302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832672917) (lf 1153051259327840312) (lf 14832672917) (lf 14832672917)) (lf 3375389)) (node (node (lf 10537312403) (lf 98966650126366) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 140748495478820) (lf 135802102669463) (lf 135802102669463)) (lf 15101304989) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 109962706092076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 1130538762373087342) (lf 4362592287) (lf 4362592287)) (lf 7986798663) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 105564793733166) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 17180983304) (lf 581699) (lf 581699)) (lf 128108541542600)) (node (node (lf 79791760605869320014209030) (lf 7895990169053459496976) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160359) (lf 747682759421771784) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124496039062568972) (lf 17181229094) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 860217)) (node (node (lf 81604190059559036492267526) (lf 6715389547731715719196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532497) (lf 140747421474836) (lf 532497) (lf 532497)) (lf 1108007568553951382) (lf 3162411)) (node (node (lf 118207768879251) (lf 7895981175048344272936) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 1071957876786708536) (lf 3825639449) (lf 3825639449)) (lf 17248821469) (lf 900827137522073616))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 7896107282434980642868) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 1153052355618258952) (lf 13758931077) (lf 13758931077)) (lf 139104127639725)) (node (node (lf 110512261243017) (lf 117657408552976) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772000427) (lf 1130538755527983112) (lf 15772000427) (lf 15772000427)) (node (lf 1630351) (lf 135255500439656) (lf 1630351) (lf 1630351)) (lf 17249042656)) (node (node (lf 11745353871) (lf 7527136358968959959068) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 13154607172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 778315) (lf 3195205)) (node (node (lf 1253401) (lf 8265060171711282511912) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 1130537660042870852) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925283) (lf 10939990040))) (node (node (node (lf 11074183301) (lf 6198808649475800924176) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 9298059838636526469184) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 17181032462) (lf 4899528773) (lf 4899528773)) (lf 909417)) (node (node (lf 42333143932939) (lf 6420241640352802766872) (lf 42333143932939) (lf 42333143932939)) (node (lf 129753983254668) (lf 1062934733606715404) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758963857) (lf 1153051257985663012) (lf 13758963857) (lf 13758963857)) (lf 3211529)) (node (node (lf 14161191059) (lf 6420223629252828135454) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 747687708499165220) (lf 65424767508519) (lf 65424767508519)) (lf 1663131) (lf 3318163)) (node (node (lf 101165338640520) (lf 7084369473998944649260) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 1071984265065775208) (lf 4362575917) (lf 4362575917)) (lf 15638241445) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 7379454313390888255504) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 138551887888456) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495625) (lf 108861718052886) (lf 13490495625) (lf 13490495625)) (lf 2023543)) (node (node (lf 112709673787525) (lf 112160387203096) (lf 112709673787525) (lf 112709673787525)) (node (lf 385069) (lf 1062934733740933134) (lf 385069) (lf 385069)) (node (lf 134155184259220) (lf 8707755023276515573828) (lf 134155184259220) (lf 134155184259220)) (lf 3490077)) (node (node (lf 10537345173) (lf 8265006123018195828766) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 1130511269750145062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980353229) (lf 3416479)) (node (node (lf 990878240020267148) (lf 9298122878036193493036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 7305550239107557474312) (lf 12953575607) (lf 12953575607)) (lf 16577798375) (lf 900827139401121836)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 8265060175009817395246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 1153022668803866632) (lf 1630403) (lf 1630403)) (lf 128108541313192)) (node (node (lf 110510650499207) (lf 7084369458605781860368) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 882790748243132424) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480331) (lf 17181376568) (lf 15906480331) (lf 15906480331)) (lf 2056427)) (node (node (lf 96216999387275) (lf 9297933718055750565916) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 747682760361295894) (lf 12282405043) (lf 12282405043)) (lf 6510272585) (lf 3424565)) (node (node (lf 100615582834823) (lf 7379481348182792060968) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825541145) (lf 1130538758749208632) (lf 3825541145) (lf 3825541145)) (lf 106994141370981130044981282) (lf 10939924496))) (node (node (node (lf 2483134469) (lf 16912769148) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 8265105214304626065460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 129751768203276) (lf 56630687899719) (lf 56630687899719)) (lf 139104127393965)) (node (node (lf 7379454317793297612932) (lf 85772107743256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 698139315498287116) (lf 1417261) (lf 1417261)) (node (lf 13624729743) (lf 135255768875116) (lf 13624729743) (lf 13624729743)) (lf 17248813248)) (node (node (lf 1140973581) (lf 105563585773596) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573461) (lf 15570526312) (lf 134702322573461) (lf 134702322573461)) (lf 1810643) (lf 3162439)) (node (node (lf 1677910025) (lf 9298167911833444024360) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 140750642700356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1876069) (lf 878294296783290396))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 9298077853035035983936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528713) (lf 1153029266276384782) (lf 4899528713) (lf 4899528713)) (lf 16577880243)) (node (node (lf 42333143932933) (lf 7084333434206809341976) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468943) (lf 140747891376140) (lf 7449468943) (lf 7449468943)) (node (lf 1990867) (lf 1153029267886997542) (lf 1990867) (lf 1990867)) (lf 3195149)) (node (node (lf 15944596496403) (lf 92369580261406) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 1130512369127571492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389402717) (lf 3490145)) (node (node (lf 253979) (lf 7527136367765052981292) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 140754334580840) (lf 4094074909) (lf 4094074909)) (lf 16443547845) (lf 783718705078321192))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (node (lf 7046766629) (lf 138552156323916) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 7305658333195195957270) (lf 1663051) (lf 1663051)) (lf 135805928259766)) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461201) (lf 1130537656418992142) (lf 4362461201) (lf 4362461201)) (node (lf 1761367) (lf 1153052359644790852) (lf 1761367) (lf 1761367)) (lf 3440927)) (node (node (lf 10537312389) (lf 109961766567966) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1130531060959739942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338135) (lf 3539325)) (node (node (lf 10551960982613777399830) (lf 138550008840236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 6124994647185017716744) (lf 12819292319) (lf 12819292319)) (lf 16040911047) (lf 11544059948)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 9298167915131978907694) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336097181701) (lf 1153029265873731592) (lf 42336097181701) (lf 42336097181701)) (lf 15906726091)) (node (node (lf 84122371432581) (lf 7527136352371890192400) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044928033423917192) (lf 1044920334828765192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480269) (lf 130855037943876) (lf 15906480269) (lf 15906480269)) (lf 14020088513050138345532)) (node (node (lf 9731956871) (lf 7527055294175667142684) (lf 9731956871) (lf 9731956871)) (node (lf 16308953267) (lf 1044920335768289302) (lf 16308953267) (lf 16308953267)) (lf 5839069209) (lf 3391803)) (node (node (lf 118208171532435) (lf 8264952085320225423400) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719529) (lf 1130512371275055172) (lf 106115288719529) (lf 106115288719529)) (lf 1876163) (lf 878296495538143256))) (node (node (node (lf 4630814725) (lf 5829855753602429288464) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 9298023804341949300790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 82472901722126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1135037413930401964)) (node (node (lf 1006739467) (lf 7379409281792660979736) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 747682759690207244) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 135256305746036) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3195139)) (node (node (lf 9731956877) (lf 8265060165114212745244) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 15973179502) (lf 134702322458773) (lf 134702322458773)) (lf 1827027) (lf 3342663)) (node (node (lf 84122774184073) (lf 7527055302971760164908) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 1130533262130511942) (lf 2056383) (lf 2056383)) (lf 7315693637) (lf 918841536836894748))) (node (node (node (lf 4764803079) (lf 7084261372214724771856) (lf 4764803079) (lf 4764803079)) (node (lf 2751782949) (lf 9298167925027583557696) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 1153052356020912142) (lf 57729259970569) (lf 57729259970569)) (lf 8389566517)) (node (node (lf 86321394720907) (lf 98966247473176) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 738675560569667598) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 1153052357631524902) (lf 16309182611) (lf 16309182611)) (lf 3211535)) (node (node (lf 10182836931263069331460) (lf 94568603549726) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015777091751) (lf 1071946881670430756) (lf 105015777091751) (lf 105015777091751)) (lf 8389369885) (lf 3285391)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1130537662727225452) (lf 8389107741) (lf 8389107741)) (lf 7047274567) (lf 900827139132686376))) (node (node (node (lf 13356032135) (lf 7379472327789397770256) (lf 13356032135) (lf 13356032135)) (node (lf 3825541129) (lf 85221278965768) (lf 3825541129) (lf 3825541129)) (node (lf 1925323) (lf 127554355527716) (lf 1925323) (lf 1925323)) (lf 7986913385)) (node (node (lf 6346382602072256233604) (lf 7379409283991684235292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020234769) (lf 738675560972320788) (lf 3020234769) (lf 3020234769)) (node (lf 65426780905495) (lf 1153052359779008582) (lf 65426780905495) (lf 65426780905495)) (lf 3227941)) (node (node (lf 1237015) (lf 9298167906335885885470) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1130538757541249062) (lf 3825655861) (lf 3825655861)) (lf 1843423) (lf 756694357259911184)) (node (node (lf 999903581552459926) (lf 7527091332868290822190) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 101164197019656) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959) (lf 819750800632234030))))) (node (node (node (node (node (lf 155653) (lf 13087653934) (lf 155653) (lf 155653)) (node (lf 417827) (lf 7527136368864564609070) (lf 417827) (lf 417827)) (node (lf 17181450430) (lf 130851011411976) (lf 17181450430) (lf 17181450430)) (lf 7047028777)) (node (node (lf 79791760533807327459983364) (lf 7084333429808762830864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 10402988040) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 127554489745446) (lf 59928551661581) (lf 59928551661581)) (lf 958569)) (node (node (lf 7527046286980976582788) (lf 92369446043676) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362412049) (lf 1130512368053829652) (lf 4362412049) (lf 4362412049)) (node (lf 135804116066455) (lf 1153055660864077932) (lf 135804116066455) (lf 135804116066455)) (lf 3227943)) (node (node (lf 47832447049751) (lf 6715389554328785485864) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 1130512370469748792) (lf 35737953542169) (lf 35737953542169)) (lf 1843297) (lf 810737552788455440))) (node (node (node (lf 7158066364012550996100) (lf 1135019267223158860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 100067638165556) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369576645) (lf 1153030365385375752) (lf 15369576645) (lf 15369576645)) (lf 8389500973)) (node (node (lf 92919001391241) (lf 109960827043856) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 1098963530357309448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663119) (lf 135253218738246) (lf 1663119) (lf 1663119)) (lf 1153060609606910172)) (node (node (lf 11745222795) (lf 7084369465202851627036) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 16845684774) (lf 64325255864357) (lf 64325255864357)) (lf 1549291054145536024) (lf 3522881)) (node (node (lf 6715326495144419672198) (lf 7896107275837910876200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973658265) (lf 1071964473856475204) (lf 101716973658265) (lf 101716973658265)) (lf 1892515) (lf 918841536568459288))) (node (node (node (lf 10000375941) (lf 7526956208386795044880) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 9298167919530025418806) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 130851414065166) (lf 14430036103) (lf 14430036103)) (lf 16040911023)) (node (node (lf 13624270987) (lf 7379454317788934766616) (lf 13624270987) (lf 13624270987)) (node (lf 95119165653132) (lf 1130512367516958732) (lf 95119165653132) (lf 95119165653132)) (node (lf 1646737) (lf 8560118002699601379364) (lf 1646737) (lf 1646737)) (lf 3514795)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 16846340214) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2056403) (lf 3211609)) (node (node (lf 84122707067016) (lf 7527082324569524437036) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056363) (lf 1107994370387132486) (lf 2056363) (lf 2056363)) (lf 15906709733) (lf 783715955963707422))) (node (node (node (lf 4764917767) (lf 6346436645261274316816) (lf 4764917767) (lf 4764917767)) (node (lf 2751782921) (lf 117661166649416) (lf 2751782921) (lf 2751782921)) (node (lf 13490512009) (lf 1153056754470141972) (lf 13490512009) (lf 13490512009)) (lf 16980549813)) (node (node (lf 112711552835723) (lf 8265042148516679974936) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485289) (lf 891797947900542990) (lf 3154485289) (lf 3154485289)) (node (lf 16443285653) (lf 1153052358839484472) (lf 16443285653) (lf 16443285653)) (lf 3391773)) (node (node (lf 12147925139) (lf 9297978755151535980574) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 828753601303609382) (lf 135801968418983) (lf 135801968418983)) (lf 1810637) (lf 3219847)) (node (node (lf 86321998758028) (lf 8265060173910305767468) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228309039) (lf 140754334695542) (lf 4228309039) (lf 4228309039)) (lf 7986798631) (lf 783720904101576748)))) (node (node (node (node (lf 1138821) (lf 12080144436) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 7527172397661583638574) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7305649318299359805448) (lf 614467) (lf 614467)) (lf 128108541542568)) (node (node (lf 79791760605869320014209028) (lf 9297942718657935556624) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447402121) (lf 1130494775062216712) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601153036) (lf 127555697705016) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1024123)) (node (node (lf 9961448974183116652550) (lf 7084324429206577840156) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215908652483279650832) (lf 10403102742) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 1108003719927611542) (lf 3244337)) (node (node (lf 87421443301511) (lf 8264916056523206393896) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953443865) (lf 1130534360702631992) (lf 35737953443865) (lf 35737953443865)) (lf 140752589668572) (lf 918841536031588368))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 109963242962996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543813) (lf 1153056753664835592) (lf 15369543813) (lf 15369543813)) (lf 130307900154029)) (node (node (lf 6198790635083801870468) (lf 123154966773776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 140747891343368) (lf 11745452171) (lf 11745452171)) (node (lf 1958111) (lf 17181769832) (lf 1958111) (lf 1958111)) (lf 17249042624)) (node (node (lf 6420178585566483398790) (lf 7896071240443822080028) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 16845930564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1007711) (lf 3227973)) (node (node (lf 13745439023113) (lf 112161460944936) (lf 13745439023113) (lf 13745439023113)) (node (lf 833265998702641304) (lf 1107993270875504708) (lf 833265998702641304) (lf 833265998702641304)) (lf 1990851) (lf 10201096216))) (node (node (node (lf 13221666949) (lf 6346382602065745772560) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 109964048269376) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1153011674090078222) (lf 57729259987013) (lf 57729259987013)) (lf 893033)) (node (node (lf 24740957921293) (lf 7895981166252251250712) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1071941932861472780) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 1153052357497307172) (lf 15101141137) (lf 15101141137)) (lf 3227913)) (node (node (lf 12013723795) (lf 7084306415907579953182) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 828752501791981604) (lf 65424767508503) (lf 65424767508503)) (lf 9224371956932425629850) (lf 3375457)) (node (node (lf 101165338624136) (lf 9297978762848117375020) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575901) (lf 1099005862830047336) (lf 4362575901) (lf 4362575901)) (lf 16443613413) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 7527028265980833103888) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 117661435084876) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 127553416003606) (lf 128106595131529) (lf 128106595131529)) (lf 7986667575)) (node (node (lf 95118293082253) (lf 9298122867041077215256) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461225) (lf 1071941932995690510) (lf 4362461225) (lf 4362461225)) (node (lf 134154513055892) (lf 1153030369411907652) (lf 134154513055892) (lf 134154513055892)) (lf 3522845)) (node (node (lf 99516071190661) (lf 9298023791147809767454) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 891803996086911014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738461) (lf 3441021)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1152999579059339272) (lf 12953575599) (lf 12953575599)) (lf 15638257863) (lf 918828892922937388)))) (node (node (node (node (lf 1138823) (lf 900827140743299136) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 112161863598126) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 7305793433487435923464) (lf 1663171) (lf 1663171)) (lf 128108407095464)) (node (node (lf 92919001325703) (lf 9297978747454954586128) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 1130511267736879112) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980237) (lf 108864805060676) (lf 13758980237) (lf 13758980237)) (lf 2072701)) (node (node (lf 9731956875) (lf 94568469331996) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 1130494776001740822) (lf 12148170899) (lf 12148170899)) (lf 794711) (lf 3359031)) (node (node (lf 118207768879239) (lf 8264925063722461151272) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 140749837656120) (lf 106115288719541) (lf 106115288719541)) (lf 1892581) (lf 9664225296))) (node (node (node (lf 4630618117) (lf 16912449603) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 135249326424076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1135037413930598604)) (node (node (lf 7379454317793767399558) (lf 6198817661073102192664) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020201997) (lf 10403020812) (lf 3020201997) (lf 3020201997)) (node (lf 16040681615) (lf 17181802604) (lf 16040681615) (lf 16040681615)) (lf 141304157438144)) (node (node (lf 1140973577) (lf 8265042150715703230492) (lf 1140973577) (lf 1140973577)) (node (lf 101716973625493) (lf 16846225512) (lf 101716973625493) (lf 101716973625493)) (lf 1810635) (lf 3211591)) (node (node (lf 31337759285257) (lf 123156577386536) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 1044943975603830854) (lf 1564851) (lf 1564851)) (lf 7852597349) (lf 774708756574732316))) (node (node (node (lf 1006706695) (lf 6198817656675055681552) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 112163071557696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 1153030365788028942) (lf 57729259986953) (lf 57729259986953)) (lf 16309182643)) (node (node (lf 42334217805837) (lf 95667712540696) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841409253391) (lf 698139315632504846) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 1153049059096592422) (lf 1728659) (lf 1728659)) (lf 3244301)) (node (node (lf 29139004497941) (lf 6420241643651337650206) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 1044925283906158628) (lf 101717107957927) (lf 101717107957927)) (lf 6510321693) (lf 3514795)) (node (node (lf 1286299) (lf 7896071249239915102252) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 1071986464089030764) (lf 8389107765) (lf 8389107765)) (lf 16443547813) (lf 819747494782369827))) (node (node (node (lf 13355835527) (lf 6420241635954756255760) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 9298167937122211463254) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679563) (lf 1153052356557783062) (lf 1679563) (lf 1679563)) (lf 135805928128694)) (node (node (lf 112710479093893) (lf 138548666662936) (lf 112710479093893) (lf 112710479093893)) (node (lf 532527) (lf 1107970730014720014) (lf 532527) (lf 532527)) (node (lf 7986667591) (lf 1153055658179723332) (lf 7986667591) (lf 7986667591)) (lf 3522847)) (node (node (lf 12147990677) (lf 112160789856286) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 1062940781927301158) (lf 1515577) (lf 1515577)) (lf 6510338079) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 8264952088618760306734) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 7305586267904576503816) (lf 12819226783) (lf 12819226783)) (lf 16040911015) (lf 11543273516)))) (node (node (node (node (lf 1204363) (lf 13423108168) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 123156980039726) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 8560181037701221892104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726059)) (node (node (lf 92918464454789) (lf 9298023783451228373008) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 1130531058946473992) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886822541) (lf 135253084520516) (lf 130305886822541) (lf 130305886822541)) (lf 114852565098911132447113276)) (node (node (lf 96217938927759) (lf 8264925057125391384604) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308920467) (lf 1130534358420930582) (lf 16308920467) (lf 16308920467)) (lf 712729) (lf 3350935)) (node (node (lf 118209782145171) (lf 7896026211044618059816) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 1044942876092203076) (lf 106115288719513) (lf 106115288719513)) (lf 1876131) (lf 783715955561054232))) (node (node (node (lf 9463472261) (lf 6198790635077291409424) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 105565330604086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504384708614) (lf 1153003977508569102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9298226494919463764140)) (node (node (lf 9597722763) (lf 7895918115857467949080) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 828747552983023628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679561) (lf 17181868148) (lf 1679561) (lf 1679561)) (lf 3219847)) (node (node (lf 9731956873) (lf 9298077833243826683932) (lf 9731956873) (lf 9731956873)) (node (lf 828761849185206420) (lf 16846274670) (lf 828761849185206420) (lf 828761849185206420)) (lf 1827019) (lf 3391821)) (node (node (lf 101715094462613) (lf 7895990184446622285868) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 1071965573368102982) (lf 1466539) (lf 1466539)) (lf 7315693605) (lf 1135014318951071772))) (node (node (node (lf 1543626759) (lf 7379409277394614468624) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174565) (lf 123158187999296) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 1153056754067488782) (lf 7047028745) (lf 7047028745)) (lf 16980549875)) (node (node (lf 95117487743115) (lf 7084369463003828371480) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 747682759824424974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443400389) (lf 1153029269094957112) (lf 16443400389) (lf 16443400389)) (lf 3244303)) (node (node (lf 86321931657363) (lf 7084333437505344225310) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505339063) (lf 1130534359360454692) (lf 135802505339063) (lf 135802505339063)) (lf 1843421) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 7527172396562072010796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 1099009161364930670) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 918826693899681832))) (node (node (node (lf 7305658333200028598407) (lf 7527046280379342618640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897705) (lf 698134917183275016) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 135250937036836) (lf 1663115) (lf 1663115)) (lf 974965)) (node (node (lf 7526974222789667537028) (lf 7526983236581629083676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 368681) (lf 1130504671472320532) (lf 368681) (lf 368681)) (node (lf 135804116164807) (lf 1153056757825585222) (lf 135804116164807) (lf 135804116164807)) (lf 3309861)) (node (node (lf 30238650343447) (lf 123155906297886) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 140754334040102) (lf 35737953558553) (lf 35737953558553)) (lf 15101321375) (lf 878294295977984016)) (node (node (lf 999903581552459918) (lf 7896026214343152943150) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744825) (lf 107761266884616) (lf 141300197744825) (lf 141300197744825)) (lf 9076870068535266164902) (lf 900827139535339566))))) (node (node (node (node (node (lf 90119) (lf 900827139937992756) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 7896071250339426730030) (lf 1351843) (lf 1351843)) (node (lf 17181450424) (lf 134149546344456) (lf 17181450424) (lf 17181450424)) (lf 128108608430249)) (node (node (lf 79791760605864921497911300) (lf 7379481334988652527632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 16845438984) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153092) (lf 130853024677926) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7852597305)) (node (node (lf 1171471) (lf 6420241642551826022428) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 1044920335634071572) (lf 532521) (lf 532521)) (node (lf 1108007568553951430) (lf 1153055660998295662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309863)) (node (node (lf 87421443301523) (lf 7084324435803647606824) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 1044936279022436408) (lf 4362543157) (lf 4362543157)) (lf 193520556818524) (lf 878300893047848976))) (node (node (node (lf 1089541) (lf 13690830915) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8265006135112823734324) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 1153049057083326472) (lf 13490495621) (lf 13490495621)) (lf 7315497005)) (node (node (lf 110511187435657) (lf 9298077826646756917264) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745468587) (lf 1130537656016338952) (lf 11745468587) (lf 11745468587)) (node (lf 1827015) (lf 17181491270) (lf 1827015) (lf 1827015)) (lf 1139548161054703836)) (node (node (lf 10671480967) (lf 100066027552796) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 12349300792) (lf 64324987297813) (lf 64324987297813)) (lf 778333) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 8265042157312772997160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288604825) (lf 1130534361507938372) (lf 106115288604825) (lf 106115288604825)) (lf 1990891) (lf 963853888912908312))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 123157516910646) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 134149948997646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407344877742)) (node (node (lf 7453250302387237781643) (lf 8264898033328603856920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129753983303844) (lf 1044920335097200652) (lf 129753983303844) (lf 129753983303844)) (node (lf 1843345) (lf 1153022670682914852) (lf 1843345) (lf 1843345)) (lf 3547567)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 2097307) (lf 1499191) (lf 1499191)) (lf 1728667) (lf 3359067)) (node (node (lf 101165338640532) (lf 8264952087519248678956) (lf 101165338640532) (lf 101165338640532)) (node (lf 1126004372394033306) (lf 1130538759688732742) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16443580645) (lf 918841536971112478))) (node (node (node (lf 4765048839) (lf 6420223621556246741008) (lf 4765048839) (lf 4765048839)) (node (lf 7046766631) (lf 9298167929425630068808) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147913) (lf 91269531746326) (lf 128106595147913) (lf 128106595147913)) (lf 16443547829)) (node (node (lf 86321394720901) (lf 109961363914776) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461229) (lf 1130512367651176462) (lf 4362461229) (lf 4362461229)) (node (lf 134155184259268) (lf 1153056756886061112) (lf 134155184259268) (lf 134155184259268)) (lf 3440925)) (node (node (lf 86321931657349) (lf 100066161770526) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 1130504672680280102) (lf 135801968418967) (lf 135801968418967)) (lf 2072797) (lf 3375485)) (node (node (lf 120956816408724) (lf 9298077842039919706156) (lf 120956816408724) (lf 120956816408724)) (node (lf 4228309023) (lf 76974940848136) (lf 4228309023) (lf 4228309023)) (lf 6912794663) (lf 878297596391964716)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7896107279136445759534) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7305658325498614562824) (lf 680003) (lf 680003)) (lf 1049465172316979368)) (node (node (lf 84122371432583) (lf 95667175669776) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 828747552714588168) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601103884) (lf 134152767569976) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2072827)) (node (node (lf 9961448981879765196806) (lf 7527046286976412385308) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3691421747) (lf 10067337238) (lf 3691421747) (lf 3691421747)) (lf 1108007568553853078) (lf 3375413)) (node (node (lf 100615985504407) (lf 9297933724652820332584) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543145) (lf 1098979474550980664) (lf 4362543145) (lf 4362543145)) (lf 843877) (lf 1008913528579162128))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 8265060178308352278580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 78074720927756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104127590573)) (node (node (lf 7379382255801213173892) (lf 138548129792016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 140754333794312) (lf 15772016811) (lf 15772016811)) (node (lf 1958031) (lf 130857722298476) (lf 1958031) (lf 1958031)) (lf 141304157438144)) (node (node (lf 1187857) (lf 8265006121918684200988) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 13288824902) (lf 101716973740197) (lf 101716973740197)) (lf 104576584825608356753915930) (lf 3293509)) (node (node (lf 1677910037) (lf 8265105207707556298792) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495894168) (lf 1130538759554515012) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990819) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 6641530507245635469328) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 7896125303430559924288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 1153012773601722382) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691)) (node (node (lf 42333143965709) (lf 8264916047727113371672) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 1098963530625744908) (lf 3154436111) (lf 3154436111)) (node (lf 123158994157712) (lf 8560118003799113007142) (lf 123158994157712) (lf 123158994157712)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 7379454321087469649950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 882795697320525860) (lf 65424633159703) (lf 65424633159703)) (lf 1810525) (lf 3408225)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 1130537662458789992) (lf 8389140541) (lf 8389140541)) (lf 15906676933) (lf 774711505823563816))) (node (node (node (lf 13355786375) (lf 7895963147455695224848) (lf 13355786375) (lf 13355786375)) (node (lf 3825541157) (lf 9298167931624653324364) (lf 3825541157) (lf 3825541157)) (node (lf 15638012041) (lf 135249997512726) (lf 15638012041) (lf 15638012041)) (lf 135805189939383)) (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154452497) (lf 1130534357884059662) (lf 3154452497) (lf 3154452497)) (node (lf 1098999269451923604) (lf 1153049061109858372) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3359007)) (node (node (lf 10268876933) (lf 105563719991326) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 1130512369261789222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980353181) (lf 3473789)) (node (node (lf 10551816850382935736334) (lf 9298167914032467279916) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 81372987424776) (lf 12953575583) (lf 12953575583)) (lf 15638257831) (lf 918841537910636588)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 8265105211006091182126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8560172030501967134728) (lf 1728707) (lf 1728707)) (lf 1925227)) (node (node (lf 110511187370119) (lf 100065222246416) (lf 110511187370119) (lf 110511187370119)) (node (lf 828755251310133384) (lf 891797947497889800) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480325) (lf 127556503011396) (lf 15906480325) (lf 15906480325)) (lf 14020088513050675347548)) (node (node (lf 87420906365063) (lf 7084333436405832597532) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 1130504671606538262) (lf 16308936883) (lf 16308936883)) (lf 6510272537) (lf 3424567)) (node (node (lf 118209782161559) (lf 95668786282536) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974313) (lf 140754334187576) (lf 101717107974313) (lf 101717107974313)) (lf 1925349) (lf 13087408144))) (node (node (node (lf 2483200005) (lf 16913031292) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 9298167918430513791028) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 17181016076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1135037413930598572)) (node (node (lf 7379454317793767399556) (lf 6641539518842936737816) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315234853) (lf 16845471756) (lf 7315234853) (lf 7315234853)) (node (lf 14966907023) (lf 135255903092846) (lf 14966907023) (lf 14966907023)) (lf 3162371)) (node (node (lf 1140957193) (lf 9298059818845317169180) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 15838961772) (lf 134702591025317) (lf 134702591025317)) (lf 2056413) (lf 3227975)) (node (node (lf 1677893641) (lf 7084333445201925619756) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 1130531063107223622) (lf 1564843) (lf 1564843)) (lf 7047258181) (lf 878296495806578716))) (node (node (node (lf 1543577607) (lf 6346391609265000529936) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 9298122889031309770816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 8781695092272004923406) (lf 7047028805) (lf 7047028805)) (lf 9224480056519836713138)) (node (node (lf 80999653353768227677749252) (lf 6715425574329711493144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 698140415144149006) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 8781713119864653971494) (lf 16309215443) (lf 16309215443)) (lf 3293453)) (node (node (lf 10182836931263069331474) (lf 7084324430306089467934) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 1130531060825522212) (lf 101717107957911) (lf 101717107957911)) (lf 8389369933) (lf 3539297)) (node (node (lf 1302683) (lf 8265006130714777223212) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1130534364192292972) (lf 4094009373) (lf 4094009373)) (lf 15369543845) (lf 878307491728326696))) (node (node (node (lf 11208417415) (lf 6641602564839673528336) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 123159664394326) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 91270471270436) (lf 15772262603) (lf 15772262603)) (lf 1112522164304265398)) (node (node (lf 112711552835717) (lf 6346391615862070296604) (lf 112711552835717) (lf 112711552835717)) (node (lf 385041) (lf 698140415546802196) (lf 385041) (lf 385041)) (node (lf 5839052823) (lf 1153049061244076102) (lf 5839052823) (lf 5839052823)) (lf 3178789)) (node (node (lf 12147925125) (lf 8265105202209998159902) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 1071947981182058534) (lf 35737953558581) (lf 35737953558581)) (lf 6376054815) (lf 878285499884830736)) (node (node (lf 855771350710796430) (lf 98967723868206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864796144030826654) (lf 90169080578056) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577781959) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 13422362691) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 138550143057966) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940559313576148996) (lf 8707754990291166740488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9224444023324234301610)) (node (node (lf 92919001325701) (lf 105562780467216) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 1062934733338279944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854107422429315212) (lf 17181474884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304224719085)) (node (node (lf 10671497359) (lf 95667980976156) (lf 10671497359) (lf 10671497359)) (node (lf 8929043885775664726162) (lf 11007123492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 794697) (lf 3375425)) (node (node (lf 100615985488007) (lf 8264961092519480180776) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107875993) (lf 1130531062973005892) (lf 101717107875993) (lf 101717107875993)) (lf 1925351) (lf 810731500307120152))) (node (node (node (lf 10000343173) (lf 6420151563962208682000) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 109963377180726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 91268994875406) (lf 14430052551) (lf 14430052551)) (lf 1135037413527748780)) (node (node (lf 11476770955) (lf 86871619387416) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 882790748511567884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843405) (lf 17181884534) (lf 1843405) (lf 1843405)) (lf 3260675)) (node (node (lf 9731940489) (lf 112160655638556) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296319140) (lf 16375832692) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2056415) (lf 3457357)) (node (node (lf 101715094462601) (lf 8264925065921484406828) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 1130534361642156102) (lf 1466523) (lf 1466523)) (lf 7852564549) (lf 10940022812))) (node (node (node (lf 2617368583) (lf 7526983229984559317008) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 82473304375316) (lf 13490512069) (lf 13490512069)) (lf 139104664576181)) (node (node (lf 112709673787531) (lf 100065759117336) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 828747553117241358) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14161584277) (lf 1153030368606601272) (lf 14161584277) (lf 14161584277)) (lf 3195157)) (node (node (lf 99516071190675) (lf 8264925058224903012382) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 1098968479434702884) (lf 101717107859607) (lf 101717107859607)) (lf 15101305037) (lf 3252619)) (node (node (lf 10478164998020038606868) (lf 7896107278036934131756) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 1130537662861443182) (lf 4362592311) (lf 4362592311)) (lf 7449927751) (lf 918841537642201128))) (node (node (node (lf 1122313) (lf 8264916043329066860560) (lf 1122313) (lf 1122313)) (node (lf 7046766601) (lf 698136016694919176) (lf 7046766601) (lf 7046766601)) (node (lf 15772246155) (lf 17181212708) (lf 15772246155) (lf 15772246155)) (lf 7986913337)) (node (node (lf 7527046280383705464964) (lf 86871887822876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362444817) (lf 882790749048438804) (lf 4362444817) (lf 4362444817)) (node (lf 118211661586583) (lf 1153051262549065832) (lf 118211661586583) (lf 118211661586583)) (lf 3326245)) (node (node (lf 47830836387863) (lf 138549069316126) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 882806692436803640) (lf 4362543159) (lf 4362543159)) (lf 1827031) (lf 774708755769425936)) (node (node (lf 303139) (lf 8264961095818015064110) (lf 303139) (lf 303139)) (node (lf 12953567416) (lf 108860778528776) (lf 12953567416) (lf 12953567416)) (lf 1908841) (lf 918829986595848227))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530995081268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 8265006131814288850990) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 135249057988616) (lf 565315) (lf 565315)) (lf 128108474212521)) (node (node (lf 79791760605869319544422404) (lf 7527055287578597376016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 738675560167014408) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052438445024641036) (lf 135251071254566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 958521)) (node (node (lf 25840603766799) (lf 6641602571436743295004) (lf 25840603766799) (lf 25840603766799)) (node (lf 335889) (lf 1071941933398343700) (lf 335889) (lf 335889)) (node (lf 999917328870719638) (lf 1153056760509939822) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326247)) (node (node (lf 100615582834835) (lf 7527046293573482151976) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638497305) (lf 1130531062167699512) (lf 31339638497305) (lf 31339638497305)) (lf 17248821471) (lf 900809545336029200))) (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 1153051256106614792) (lf 15369609413) (lf 15369609413)) (lf 68726792233005)) (node (node (lf 110512261177481) (lf 112159850332176) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234443) (lf 1107970729612066824) (lf 11611234443) (lf 11611234443)) (node (lf 1958087) (lf 129757942218856) (lf 1958087) (lf 1958087)) (lf 141304224555201)) (node (node (lf 11745222791) (lf 7379562406379015110684) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 16845832248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 761931) (lf 3178821)) (node (node (lf 7896026202252887867526) (lf 109962437656616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992488) (lf 1098986071620747332) (lf 864792845495992488) (lf 864792845495992488)) (lf 1925315) (lf 963877532842246168))) (node (node (node (lf 13221601413) (lf 5829873768000938803216) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774343) (lf 7527172407557188288576) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 135249460641806) (lf 1646665) (lf 1646665)) (lf 909421)) (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 1130531059214909452) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101173961) (lf 1153029267752779812) (lf 15101173961) (lf 15101173961)) (lf 3178761)) (node (node (lf 12013707411) (lf 6346436652957855711262) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 2097403) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 3391835)) (node (node (lf 828746454143238280) (lf 98967589650476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1062977065811017832) (lf 4362575925) (lf 4362575925)) (lf 15638241477) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 7084306408210998558736) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 123158724870216) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012101) (lf 107762206408726) (lf 15638012101) (lf 15638012101)) (lf 1135041812513980596)) (node (node (lf 95117487743109) (lf 7896125281440327368728) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 1044920335231418382) (lf 3154485265) (lf 3154485265)) (node (lf 120960373522580) (lf 8560181070686570725444) (lf 120960373522580) (lf 120960373522580)) (lf 3473693)) (node (node (lf 99516339658901) (lf 7527136360068471586846) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 882796796832153638) (lf 135801968320663) (lf 135801968320663)) (lf 1810589) (lf 3391869)) (node (node (lf 120956816408716) (lf 112161729380396) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228243487) (lf 78074452492296) (lf 4228243487) (lf 4228243487)) (lf 16040927463) (lf 810742494416699427)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 109962840309806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1153012773199069192) (lf 1614019) (lf 1614019)) (lf 1049465172316979368)) (node (node (lf 92918464454791) (lf 98965710602256) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 1130504670667014152) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980293) (lf 135252279214136) (lf 13758980293) (lf 13758980293)) (lf 2056435)) (node (node (lf 87420906365067) (lf 7895981168451274506268) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717969971) (lf 738675561106538518) (lf 7717969971) (lf 7717969971)) (lf 9076798001593970114710) (lf 3391797)) (node (node (lf 118208171548823) (lf 7084333443002902364200) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 1130537659237564472) (lf 4362543129) (lf 4362543129)) (lf 843811) (lf 1134996725959720976))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 112162266251316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (lf 130307497500845)) (node (node (lf 7379454313395251101828) (lf 5829873772398985314328) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633859947400709554314) (lf 698136016963354636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681671) (lf 134156257230956) (lf 16040681671) (lf 16040681671)) (lf 141304157438144)) (node (node (lf 9346855575561) (lf 9298023790048298139676) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 16845946950) (lf 101716973740181) (lf 101716973740181)) (lf 1827037) (lf 3342661)) (node (node (lf 31337759301641) (lf 117659019165736) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845361676440) (lf 140750642962500) (lf 864792845361676440) (lf 864792845361676440)) (lf 8929278100447367282850) (lf 756694358065217564))) (node (node (node (lf 7231862348606289805445) (lf 7084252365015470014480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 8265060184905422045248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047028807) (lf 1153022669206519822) (lf 7047028807) (lf 7047028807)) (lf 16443662515)) (node (node (lf 42334217707533) (lf 94568200896536) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 1107970729880502284) (lf 7449468967) (lf 7449468967)) (node (lf 1761491) (lf 1153022670817132582) (lf 1761491) (lf 1761491)) (lf 3326217)) (node (node (lf 1220629) (lf 8264898036627138740254) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 891802896575283236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510321741) (lf 3473761)) (node (node (lf 237595) (lf 7379562415175108132908) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1108013062084804712) (lf 4094074925) (lf 4094074925)) (lf 15906676901) (lf 878296496611885096))) (node (node (node (lf 10134610055) (lf 9297915697060171284496) (lf 10134610055) (lf 10134610055)) (node (lf 2751766537) (lf 123158993305676) (lf 2751766537) (lf 2751766537)) (node (lf 1044945627757707400) (lf 17181098006) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805928259798)) (node (node (lf 112711552868493) (lf 9298167903037351002136) (lf 112711552868493) (lf 112711552868493)) (node (lf 385065) (lf 1098963530759962638) (lf 385065) (lf 385065)) (node (lf 134155184144532) (lf 1153051260133146692) (lf 134155184144532) (lf 134155184144532)) (lf 3408159)) (node (node (lf 12147957909) (lf 9298059819944828796958) (lf 12147957909) (lf 12147957909)) (node (lf 9076626847213796245654) (lf 1044926383417786406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 3506557)) (node (node (lf 10551960965571011592206) (lf 123156845821996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 82472499068936) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 1135014320024813612)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 117659421818926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8707745983091911983112) (lf 1613893) (lf 1613893)) (lf 16040960235)) (node (node (lf 110512261111943) (lf 7379562399781945344016) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 1130512367248523272) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758931085) (lf 129755526299716) (lf 13758931085) (lf 13758931085)) (lf 14020088513050675216444)) (node (node (lf 96216999387271) (lf 7379481341585722294300) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388627) (lf 891797948437413910) (lf 12282388627) (lf 12282388627)) (lf 712777) (lf 3359035)) (node (node (lf 100615985488019) (lf 7084360464600666636328) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 891820488761327684) (lf 101717107974297) (lf 101717107974297)) (lf 1990885) (lf 711652308504789016))) (node (node (node (lf 4630683653) (lf 5756068777307456864272) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 1153052355886694412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1067481769849749676)) (node (node (lf 1138699) (lf 6715326495137909162008) (lf 1138699) (lf 1138699)) (node (lf 7315234829) (lf 738675560435449868) (lf 7315234829) (lf 7315234829)) (node (lf 16040648847) (lf 17181818990) (lf 16040648847) (lf 16040648847)) (lf 3187075)) (node (node (lf 79724190736521) (lf 109961632350236) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 16846258284) (lf 134702591025301) (lf 134702591025301)) (lf 1810587) (lf 3293511)) (node (node (lf 3825410057) (lf 7379481350381815316524) (lf 3825410057) (lf 3825410057)) (node (lf 1564827) (lf 1062958374113345606) (lf 1564827) (lf 1564827)) (lf 7047258149) (lf 878297595318222876))) (node (node (node (lf 2617319431) (lf 6420178585559972954128) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 117660629778496) (lf 1384489) (lf 1384489)) (node (lf 4899512329) (lf 1153051256509267982) (lf 4899512329) (lf 4899512329)) (lf 2007157)) (node (node (lf 81000834017446539126980612) (lf 7084360455804573614104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 10403037198) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1153051258119880742) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 10182836929063844724740) (lf 7527046288075924013086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 1062939682415673380) (lf 135802102669491) (lf 135802102669491)) (lf 6241755165) (lf 3162467)) (node (node (lf 1269907) (lf 9298023798844391161900) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1099008061853302892) (lf 8389107757) (lf 8389107757)) (lf 1892455) (lf 900812295390167080))) (node (node (node (lf 13355901063) (lf 7084324422609508073488) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 138553498501216) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 101166076067876) (lf 13758980235) (lf 13758980235)) (lf 135805122822326)) (node (node (lf 112711552966797) (lf 7084261378811794538524) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362444841) (lf 10403086356) (lf 4362444841) (lf 4362444841)) (node (lf 7986667543) (lf 1153051260267364422) (lf 7986667543) (lf 7986667543)) (lf 3195173)) (node (node (lf 6641530511650192507012) (lf 117658348077086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 1098969578946330662) (lf 31339772813337) (lf 31339772813337)) (lf 15101321431) (lf 878287698908119056)) (node (node (lf 999886538786652302) (lf 7379517380278345973806) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 91268592222216) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 810743601377476654)))) (node (node (node (node (lf 1597579) (lf 13423370312) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 7084369478396991160372) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512599404548) (lf 8781541966586139164680) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1941613)) (node (node (lf 110511187370117) (lf 7896107262643771342864) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 1071941932593037320) (lf 1400875) (lf 1400875)) (node (lf 1663175) (lf 127556637229126) (lf 1663175) (lf 1663175)) (lf 141304224653533)) (node (node (lf 11745239183) (lf 8264952078723155656732) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 16845668388) (lf 1482805) (lf 1482805)) (lf 794649) (lf 3408193)) (node (node (lf 118208171532423) (lf 100066832859176) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 1062957274601717828) (lf 106115288703145) (lf 106115288703145)) (lf 1990887) (lf 900803493190197272))) (node (node (node (lf 11074084997) (lf 7084234350616960499728) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 8265105215404137693238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 108861181181966) (lf 118210990497927) (lf 118210990497927)) (lf 1957999)) (node (node (lf 13624254603) (lf 6641584554839210524696) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 1130511268005314572) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679505) (lf 6789149506826970382372) (lf 1679505) (lf 1679505)) (lf 3293443)) (node (node (lf 79724123619464) (lf 8265105201110486532124) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098979476296319124) (lf 16846323828) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1826971) (lf 3490125)) (node (node (lf 101715094446217) (lf 95669054717996) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 1098987171132375110) (lf 2056371) (lf 2056371)) (lf 7852564517) (lf 10469531676))) (node (node (node (lf 4764852231) (lf 9297870661063897497616) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 8265060189303468556360) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 135249863294996) (lf 128106595147973) (lf 128106595147973)) (lf 16980549861)) (node (node (lf 95118293049483) (lf 105563317338136) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 882790748645785614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482309) (lf 9003074058645175894072) (lf 16443482309) (lf 16443482309)) (lf 3277077)) (node (node (lf 10268876947) (lf 95668115193886) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 1107975678689460260) (lf 135802102669479) (lf 135802102669479)) (lf 16980386013) (lf 3449251)) (node (node (lf 10478164998020038606860) (lf 8265042159511796252716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1108016360619688046) (lf 4362592303) (lf 4362592303)) (lf 7449927719) (lf 11275624488))) (node (node (node (lf 22541666230281) (lf 9297933711458680799248) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 698139315229851656) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 101166210285606) (lf 1679437) (lf 1679437)) (lf 974953)) (node (node (lf 7527046286980976582794) (lf 6346436651858344083484) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532525) (lf 1130511268542185492) (lf 532525) (lf 532525)) (node (lf 135804116164759) (lf 1153056760107286632) (lf 135804116164759) (lf 135804116164759)) (lf 3162407)) (node (node (lf 30238650327059) (lf 6420241649148895789096) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 1130511270958104632) (lf 3825655849) (lf 3825655849)) (lf 14967038111) (lf 878296495001272336)) (node (node (lf 319523) (lf 100067235512366) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 127552476479496) (lf 140750441922744) (lf 140750441922744)) (lf 860233) (lf 918841538044854318))))))
set_option maxRecDepth 524288 in
private def p23389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d470c423f83fe08fa730c12f0109095603a820706ce095272fc5d9086d397601481b5010d396e09180229c0707fc7014e59880e16d420e4e578bb6385272ac0bf0a9538862fb8e209ca718642a54e518e52021a725c1bf1c9514066db808089f7140427d44b5896a152a281c41100ee140c2224e4f8ac613a2726c4730a951b5e3b086d69c9700f405847178ee61c5c1d84e1583fe098c70a4e498b860222723c6cf0e361ce421ac409086939161a38e169c1f01947078e169adb081c6b644ef837202c2275c4eb0a6213ba707ce0f0e0d390e2e28daa9c83179403284090702146c70b8e09087138fe08586db0e6938f62f4860a8a77150429d85049c7717b4145846b1c4538e62a085049c57103c0238e2a9c6f0cbc1e24e119c22021a045c1ff011538d632886709c6713c43394e318b42168c0114e2f86aa0f12716c409069a37f470b8e099c121cda715c49b085913ee27d854a9c53177421b4e2780b210da712c64f0789094e10382529c47171c3074dc783fe015c045c5e31b8d022630b863680030224000808a9c430d7c1294e1f8bca36c270ec4071c3136ce37186ee8e5336cc3944e1b805a380270cc02d0839385e0ff85e5047d365e2f68d969c2b0b3411e4e13868a13c433a4e118d9e383e38d87391b853836267850e9c1735bc399450d8a1a1c1a704c7490e091ade35b87269c0f17bc6a58e058b4a1912701c2cf0479380620385bd0839143638d8739086d142e28585390a1937fe32685d10b5d37f62f084f9087137ee04386cd8e921b321b8c5f500da11121b7c36f07660dc26fcc03b026e376a6fbc5c50c1d1d7638186db8eba1b6a6fac00d0012068a6f9c22102ea0d0a6f8c57d087a14126b6c0791ad937be23385c70c1109d613a8def18f209cc6454def84ee09fc63b427597fe2fe413a8bf487230e441c688d68c7b05140bb46398c7a165431c4ded8baa08ca26ec4dd0a9537ae30b86449bd302ec07c4de78c9a199a1adc12100450d5e1ad8357078937961f783689bc716b40114de18b2a19120f3c1d303cd08560fe8031057208520f3c56703cd377e05d812a9bbb15f42a54ddb817603f233bc68d0d5919ce339859f0ced374e0b08dd29bb3081c12ac5f704a9375e1f58d768e2b1d7c38a4dd58cd623726e9c5671a1d374616282c9054e03ea0fdc3f303f5373e338866f06ce141a6e6c0bb01f5372e0ec81d301f5372610482a7004536c602c8db09b8f0d2411f4dc587d60ff2398c6c70d6f1adc39884369b87179421bc409086d370602584e89b7f102403284389b7b0c441e24dbb87820b0a6dcc2070be616ba6dbc6ff0d8d36d604286f78dee36ce3b186c88e171d743854db1881210dc0428daf8e621d843634dad854a0b626d5c5e70c1536a60fe8d630431369e1e583f88837101c20d4433881210ca6d2c6f51b471d843984da19b42320c12c8c789b4309c41328c749b3f07f410a4d9d80d202b234ac68b0d29366e2f386089b33081c2f985af0032094a68ec6d30df1030615280c10255040e33186a081ff03fc00581028d770fc468e462783a20f940bd81f08a4f197c32d85ae891b0f5c313869883f307540fc44898912149c24646a38ad21a8a05ac205007e174c19a828d046102ce05a800901651ae600386bb0d71365e103835d0512094a6cac5b70429364e2538c4289bf133c28444db89b6137c2a54d9186320f126c7c40f040a01340114d8d899e152a36ec5630a9513f63b186dc894b127c25284fd0a952bb65768aeb0a95362e2ea804d08591cb63a4872c9acf1d8c37b46fd828e0f12360c6c10df903160ec80c48ddb359c3764d89843a008a379c4a9094e0b7a362c6f30b0a1b143aa4d7d9afa1bb26c3c5f704a5361610382549b07052c0d14d81828a068a6bfc56103cd35f63b9874a9af705c40b080229af3057c0b680229aef0a9416f41698ace05a26bac56309cd35a66b4858483f716040ea812903f535960e98d649ae7081c2fc82548e571cac369c75d0da51d660e981e68dbf1d6436f4d718d1a1a8a6b7c7630e5135b62fc82529ad71b8c3a64d698ece1d326b3c7730ec935760e98d5c9acb15ac0f34d638e5a1d2437d4d618ad212723a1c7290ec61d0a374c56b0dd1357e388875f0dc935762b681e69ab70a9469b4d598cb20f4c34b4d578c2e18d26aac7110ebe1daa6a9c2a505b535462f486089a9f0a94317821f0589184e2c986708c2318442c986129a9b1b0c3b74d4b8bde19c2697c3d51a5d35263b38d3b87a234ea6a3c3a507f935161d083fc81e703cc0f34d438412082c1e24d41854a0b1a69fc195038534f634686310d4934863458d209a771a2c2ac86590d2d348e1ee8d229a73349c1fc47098e3e1b8e3b486e285471adc38482a29a6f086c161470f8ed21c3a69ac413082a152a3c3c7890f0e008a699c429004534c61968d2a9a5f156431186989a5b0c44695c2a5078934a60e7855903b9349e3b3871e9a4b059c6874d23861a0d42690c5590d2d347e0b781ca9a3b07540c681f88eaf1bd437fc7610dfd1c8e36287228b231adc3ab85909a3705140114d1983aa07ea68bc4cf09d11d9e3b487669a2b1c74689c7730dd934461cf83fc8dd3074c07b81e68d871b0c37441e58ada05a60e9816903c9343e0e981e49a1b073c2a983cb03b9342e0e8857307c207c2684c0a90395) (q (ReplayFast.packedGroup 6 0x3dce10d8f6f1ee31a741624f6f84360cf27b6c4cf0a0d3dae0758d5c9ed303ac0f14f6780e2008a2bcc5790b153d9607782c69ec715ec35d4f4f87e63d3a7b0c15303b93d7e1dd82c49ebb0ff47adc3b505893d66294848a9eaf05cc6874f5587d6100a7a9c5611a1d3d462bb858a9e9f046c70a4f4d874a10127a5c5ed049d3d26245873b0dcd1c6e38d876e9e8f03ac3ac4f458b9a3d0e16182a90c653d06272804b1c813cfe1f4839307f931c612082d897e717241164bf187d20e6c200406198e20184032806317e101866388c0d00c22fca638c05500ae01646384daf80ae11442f280871b5e10e279ec5c11db53cee01f822e9e7309b476d4e7d88ca39f279bc0530266020279ac1b31db21bdc0004d1b80de346a799c5e504793cc676d81351b693cbe0a3831c9e5b01c47514f2b805604d46da8f049e5304d40004f278bce17243064e51805a06dc7288e009e4b17243054e8989e20d147444dfd80e237f2791c6c70dfe1d8a78ac0291e290c8619082109e4309bc2df832501023c7e37b82169def012477b4ead8b823ab278ec57f1a313c6e00482309e3317141448daa9e2f111c3044f1588ae1072789c64f06393c462ea804d1d753c3e1288d2d04a53c3603a835d04a53c2e02485d3067208c2784c5b51cd53c1e0998db09e0b16dc76d4f0387621c7c1fc4f01804e36c2730c02700a6398277fc45d0ed13bf62e384670ed13bee0268ebc8ed3011c3b44ef9805a36c275ec2851d7912d62e38ee6896312c425a4e038bbe380a77bc28f0b923bd619982309de7177c3b04eed86463bb2778c5c50c113bbe2e0841a9ddb16fc10b447588ea1872775c5df04793ba60438e6b9cd61b22307c5ed0c1d3b9e22f842c9dcb17e41284ee380a638a46d780829dc301ac0584edf8946377276ec05d1da93b6e01882b31b3d3b6601b8321042d3b5e0308347047d3b5605c81311bfd3b4e2e982309da30c441f7836c9d9f05bc68b4ecd83120532765c291007e01ac75e4ec98b9208ba6eec4cf1bb93b1e01c85c1083a0c84360c72f0d82085a762c0390b8239aa761c0650bca380a760c4d302993afe2e08d9f1ac6107275ec5ed0b923aee1298251046234b41174eb98baa08c244fc89f108205f442d4eb787fa3ad61da82c69d67010423480ae9d6317541174eaf80d206f4055499b807e08aa1b7c37306de0d1c4cd4ead80721072755c5db04d608f2754c5830d613a9e02b826b1cb93a962f28065059e1c1a751c2d70be636126fec2d71bf93a861cd83fc9d3f0fa41ff4e9d80be38a41688e3e9d370c4419d4e998b3a18ca74bc3ed08051cae2dc80b900660adc06b872b08353a562f38e938b86182a748c33709c93a3e2ad84e69d1b368c6e1475f8c2e1d7a745c16302993a2611f8e090871253646189a302fa2532743c2cd04793a1602085c7085937fe1668dfe9d0717a43074e81806e3802661c3471c1d3306145806b015d32fe6608cc304ca32fa705ce0b087139fe21685d109d139f60368d2e9cf711dc0624b51969e2d442a54e798b0207da35fc6bf0e0939ae6b7841c91c3144c28f88e08ebb017416685db0479043602e82cd047a1d740864e579c12385a722c05f1c591c1e3838dc29c83173421640d981b2008a716cdc30bca0b343834e158af634626ffc10b0eba08f2383c7390e0e08f2660c27b04c233026fec5f304a1373e01b841c9b2b1b7c00341a5834a069c1f885811a3135662fc84449a5f17ac2224d238bee373a3b9c5211c811da62078e788ec7014c72b476180ae38523afc40f1bfd1d6e0328e2c8ea710246fe475180ca39123a4c1fd1b291236345848c82071a3408141dd839e07720f6c1d103d907ce0e881f281e715ac079469b8d161a6a109c1fd042508660fe8218842307f4108421783fa085a0efc1cf03bd07860e781e083b7073c0ed441f880e107a3a3c3751a4507c60e881f083df07440f7423983fe08e221cc409087108f60ff823c847707fc11d47458d1634ba39fc68b1ab11a5e34586968877102421d46998d161a62392c4551cd51bae39286ea8e7b1d4c3a8471b8ea61cfa367c71b0d9d1afe3a486be8e6f1d2439b46d58e921b5239dc75b0e791c463af87108d7b1da435e43b18ed20ec238cc7690e7514b63b9852c8e271dcc38946d18ec61b4235ac7610d6914b63a2852c8d7b1d1c29643b18e320ec2003c6bd000d1ad635a80068d7f1afc0034e2980be38a270bc0651c2d0dc620883709bdb08146f642158b7608526e1c0651b851a8e34686a29aff074c6bf414d83ae053232ac68f0ca90abe10482ae84a3081c128424f840e093a0f1c1d303c507a60e981e8846708141194231840a08c2116c205045908be102822e849b081c126461d8d221872350c68d0d4111162088444863b082c18e422b840a08aa0fbc1d503ed07d60ea81f48d4b1a343524d2187b23482216c40f0859361e03a8d868a0717d42814d9780ea365a6b9c0791ae5362e2078d8a9a7b15a469e4e79892e10b273bc3bb076a0daa73ac4cf0a0939ce0c280229ce311ec2a54e6f88aa3962736c0b9021539ae01b8e589c5717347154d2d87de34b2383c71b0e0d39a61a983c49ccf17bc337450d8bb214326c3c20706ce361a732c20706be17dc1274e21840e3882270c31f02ad137627084dc9cc707fc16a823c883b101c20e4e19880e) (ReplayFast.packedGroup 6 0x1edc2f38135056e03440128285095a2b6405c8b570d921b4406b8b73890637bc5a64b5784f200940db8f3695d32ba4142828916952ba63db85e71e4a2ba2395c4830e552ba65a58e2116be3c6433d8b5c959300fc58e4a9d953a01340208a86953b2a4401f8b4c8fff0d746fa47ef826a00942a4853f0a6e15140db8f3701022b6402c84a916a11fae0ec81d51fbd1ede3238b388f6b17b412847b38e5a107a068c3c1058e075c0ec87b301a208146c78fe300461ed43db82b71fad1ede29b8549093a0f040e983b715922f4c3f582db16e60b3c3ff80d30f6d1fae1428649178d1ed659a83c1058e14dc2a481d903ae03446c7849d040a008c10687b3076e3f6416d8fe71fb503463d983c1058e075c1db81d91d9238b43f58ae905be0b6c103802301a23f5c20784831651034671681d30f6a2b245ab80cd01a21dfc3f78bc702763f741378a9c95d338b40eb81d903aa1f8c7ed8fe717a62d5c16782d100622dcc57482070256008c09685a10fde09445e382571fb93f9e3f187eb09063f9c2a481d70a7e07645cf82070046104425c4fe783ae07640ea812b09863fa4011859b085a3f9a7f4c40f1fcf191c5d14fdb95923f5e3238aca9c5b38b47eb8ac89d931ecc1e082c70a92075c1db853703b212742078023040e0b6c3f28b9f0fc638b47ed8ac89c5b0acc15b8b56973f2e7c16882cd16e92e7e2a4853f0a6e151456d82cf15d91f960ec81d5097e04aa3d9c3c1058e15240eb83b70a6e07643f28b9f095a0b6476487b3040a363c7f18023093a10447f38ab9155e2af4560805d1c5a112c2268ac5052229ea7f3c2b71fce1f8a3d9c3b707820b1c3f284ad05b22e7c2a481d70a6e07647ed82b70f661f8c011840f093a3f9e3f5848316ce0b3456f4fdb95722abc55b82cd056a1f8a3d9c3b707820b1c3f284ad05b22e7c15b87e31fce1ecc25f82f50ef91ece0e982b70f66166c3f58483019a1df4261842d1fb53f9e15b87e30b46166c17a877d1fcb130c3044ec98fca3b2415b82ef0fc53f8e0eb81d91fc53b2612b8ab904b2099455b8ec915893f8e11782050b32008a3f6c3e107f11fae0eb81d90fd61fb40114bd797ae09641378a8897af2d241318a86976f2edc138826516912ede5a9825916dd2e7e1e082c70fca075c0ec8b7317ae008c1028b5704b23f8c5cf84a7176e1794564820516ae0acc3e681d30f6600c42cd8fe50fd610b406684470efa36c40538a9c9fcb2b241028b57056612fc256877d02622ba27f1cb73040a2d5c12c8ac91e7a1bd437f8fe3094e2eda7f1c5e500ca3f8a5ebc3c1058e1f945b98ac9081e10445cf8bb7006617940328bd716ae0acc2e082591b3e1bd437f8fe39d0e12b45744bd796e610445db85e5081e2e7c0198599045e08cc12b8bd7178e0a4454e8135089a36c25ebc25716e610445db80650bca103c5cf844b17ae3f8c39b84369fc701942f281d903aa1c143ae823d15d20b2c7efc13b02552f5e2078b9f08222edc22585fd04ae2dcc0328033153a0a6c09a8335010a2f5c3648d6f1c011f962a481d70a6e07641038023081e10442cc849d0fca2b245cf8bb700663f7c5ab822f04ae0a0c1428a9d178e04d422c8fe18bb236c27efc40f173e00cc2cc85f303a60acc3f687b5019a1fbc5e38fdd04ae09bc306846d15393f762078b9f0b820acc0198411176e1f3c1458a9d089a3f723f7c77f08222edc2078b9f089609c43a487e90f9e1bec05386cd153a016404247e58a6e1524207849d1fb20ad43f68fdf0fca14dc2a4840f093a0ad43f68fdf157a00e42088ac10b7616642f986210fde1a9478c8dab1de22aec12b828b088e367c53d86fb00b206dc6fd4fdf856a16ec2cc8411081e17cc29b803109062e5c3258b9b0c421fbc3528dab1de2095c145844715223f7602c8f309fb316642078fd9056e1fb42418b4d045e0a147edc64b17353f6655b822f050a1f963258ac48fc7075c0ec87e50fc6008a7ebc2b5156d040e2b281029e2317e403c8f109fab0cd41164fd381a6077a7e8c241073a0a6a7e7c4150822141a7e6c5cd0b9613927e5c209040e0b627e4c56701761d627e3c5531ec13f166ae804305c13f0e0cc819f00453f0626784e68cc30aac16f465d8cba19842d74fbf87e215fc0d081f89f7b0fc40c681f49f7715fc0c781f69f7315fc0c781f8833b0fc40ce81f49f6f154c7d98fb59ad616127d9c3d50196077a7d8c56d1ae10b862b68d0e85bb0b841da82dc9f5f028c14e4fad848239de73b82da81db03b40f44f9f8abe3e7a7d5c3eb05b53ea62fb824e9f4f135c0a64fa587d6351a7d1c47b0189059e0b381e29f430fac6a24f9f8d4e35c2702c59f1c093e762aa8698866f0cdc3334f9b848609241d54d558ca23cba194cd5506513d462ad8f509f33090416d4d6581da3592246c55509193e5e30f86a4822711ec0894f9584923792750c3e91d413e4e1528f91823e0b627c7c6590ed53e361cc83fc9eef03ac0f1815b02ca02340518dc91eed3e1e0738f869f17086c19d4f898bda18227c3c0db0045044e08980c49f0b086c14a471b8e3612127c1c5611afe343c02180df02b6008a3b5c30d07a61daa7c0c7150de13dfe03882de9efb092408b82d89ef715847a34f7781d6078c16382c302ca3dda7bcc2c705863dde2e782308ed70cac388876b0d2d3dd61d280930391))) (q (ReplayFast.packedGroup 6 0x169c2d48023004a167431c82a301922f7c1e083b70d3a164422384610b7a185416d81cd0f021ecc3f18a7f16c2254c4c44a7f956e2d645a7813514f317746d84989836e00024a9cad10d92359c7488bae8fc71ecc55d8b8116fa2d2c02c85c11e611ece137827916951e06144860a8c2b07640ea84c3025516f62c884610a7e2f7c2a484b88b2300142e186370b3a1822151c5c3092a18dc2ce8dee81932f7c54f8a7b000a170c1e081d7076e076406486350c72169c2d4859d00460a8c2c88a8905b6177c3f28a7d017204c402e8dff04ae09845eb8fd5151916465ef80050b8629ec06486390c6a16740ec81d70b52169c01182a3097618340ec81d7000a170c31a85a90b4e008c2d28285009e05d4333430f9a3a035a151ca91061e11fc151828914fd0a8e2c88285054516465468aa30b7a00cc5438f390f661bea187ca91154616f454f83c1076e14dc2a28a8905b61f9453e805d0b222a245438bd71db61d5c70140c995222a7c2e183c1076e14dc2a280c9039a0b6c187828f1faa3bdc276430f8b86073454482cf151a2aac34e8aa3061e17a433e8aa6861f081429b8545061e164602484ec861f170c0eb81d900461f8c2d383010c6e1e04264860885470ef45f98fe300920cfa0e6c5ed177d032654f85c3150e3a7470c847f0c6e18540648d33150e3a7415982a3039a2aaa151c53f0a8a0a247108f0d154e2a0428484f713110736546869d0d0e2a8a064ca870b820acc0fe8407153e29e41e081cd03a60edc0ea8a8905b62f5c16785df1e7a254c4bf89050dea1be414a80cd01921bfc2c8870b06e60c2c151823b061e0f841e58f029d3b2a1c2eb85ed0bd62a245eb8a95059e019479e87570479386670c8d331e7938662e080330df61cb478b841a97bf00145ef8e9d1c313c162288457172d3a8e0158027156d3a762e180890bce12ec3044e9184de3cf270cc33716612f7e19b8bdf166134ce12b860a9a470f041db8bda97bf179c002861707820b0c2e783b70c160a145edc4ad17870b643224bbf850a182a19bc0050782075c0ec833717562bbc6c782c30fdd2bbe2538bbf08b2114c5774bbf952a112c5484bab8c922ce25c9c64917452e363248bba96ef2af43f7c5cd0fdd2d8609a8ab295eb02e40988e9c95e709c47824337800a0f040eb81d9177e0cdc54885cd1b1e0b0c3248a9f0c2e1a0c5518aab0d3a18d2577c4a7172d2b3e025863c8fdf1254044433784fa00141e081d703b21a24341867f066e363c1618acf0fde2b345c68b5d1e56192402b805317b62ddc577835f1d452b3e13e8acf16be3cac324805900a62f7c5e184b715e51fbe0ec81d71b1e09f42718bab17262b445b08af50fde3c125d5c69d17552bd60eb81d5035206c40da8af506c2068a5d5c5cd081e075c0ec86350c7216a469943378a6e15145be8ba7175e0cdc5d54bbf800a105c34486830cfe348c13e8bbe9a4714dc2a28a8d15462aac55383378b96193434e833709cd2efe33f8683005a3c2470c87270dfe368c3248f191fae3a445df80591d92146c0434bbf9a462efa7ebc057047a0bd40424f199e12192433f84170a6e15142ec85db09ca3a44691c53f0a8a2f0c5b5864d1a453c260168f089d93016421c4e91894e12a45658e6115d5390e30b8db89c63139c0eb81d30a6e151474881769c4717345e946b780661adc20e4de383ae07642d58de297a712542164b738d3a1392574c05904e62ba25abc26715d306dc0434a9d83ae07647184a7f897618324f2c7ef042900160028b3481a301540d58080800b034400287b78a8a14dc0a8c041007a139a002c0d10f6e00140a889e509062a444c38b5693cb00143db80d107820b1c0a88ae9094e2a5415b802516e62a74548804b14fe279437c86d3178e12b453e4bc7817204c406b4b738a9214dc20b8449093a276a574c0d10f6e00140a885490a6e2dcc20b8483093a2ba25b9ca9108ce2d5e3258a9895d303443db800507820b1c0a882b7095a29f4098813f10f527962dd820d056e085410c825717ae09c419285f3153237dc5514981965a112c598415194f6010401e864b158a05444f2472b8a6e151427341518bce11b4778400595661edc06880051302054432584ad15cd054602c8409026a0adc01280b90c961cac5cd804d00962d4c58281fd04de085437a86f90df61ad436986cd01aa0544040472b826a11343954981894e192c5d947ef8df61b3479440058fde09bc2dd8edb0df61b343db80d1004a129c0028f311cc201642568ae2800b001422885370a8a115c6e08b96800b09bc2dd8edb0df21b4c2f38135056e00942e2898101ae001478b8f30930300944c089878bce37ba4c0c4830b8a16ec2f3860904de111c2308f3100b22e5a3f7c7b701a2075c29b854503b21fbc4c089871b1e012427349e58a6e15142764987856e00941e082c70a6e2d2402b8ae90d4a2d744c385e700fa152429b89e51bde12724f2c9e51bde1964027817513852ba612b81350b8a261c2f38def0c122d3422385b908361ca404249878bce2dca4c0c7ef026a0adc03e87b707820b1c4c08bd710c6390c2f385490a6e1a944c68621130e12742648e22930326043db47ef8f6e03441e082c715d22d5c3f789818b9236aa3f7c5e704a20b2c13c8373026a0adc1de87ef0d96390c385833d06160e144c04b5795d2) (q (ReplayFast.packedGroup 6 0xcde13e833684f72a7c2f68a9d04ae170c3f58005001208c43ed8a8304f60cd477b85450a6e13a213dc26304f52a7e12b8e928fd701143f54a9d8fb62f5c12b85ed1d252a361e083b71cca3dfc7104a8789c61a0c5ae4a7d8fb62a0a13bcb1d04ee2cc24c0c1950389204e0dc80aa8fd7173c160822e8fb7204c590806b0fb6095c00287eb153d204e3ed82611649201624c8dca8ff717b43054137826e00123edc7db037e1cb439547eb85822a9a3edc7b70fb51dee0eb81d90ef51f6e39685370a8a38c2394c7291cb91f6613182cd035e0d1c79b8db70471125e02384971b951f561e081d303b203ec07f804505891f3e22684368f9b074c0ec80f9097e04023d8c13d007602ba3d0c1d703b2081c03c80228f0f170401c8db51b3d1df612e80848ef315641ec86988ee734541fc46f988b62cc2379c0791dc9165659882651641106e131827d16dd09ee13c8b62839b36540ab40c9836213d46d74033800a2acc098813515ae019c5414005800a0324019846d15661bcc09884ad15ad001600280c90e5a09ec01980a701420f040eb81d9039a008c10282c3150e1df20e6c0c90066118c002872d04f602a4053844704ae0f040e987750eee2acc59681cd0586106c069877e839b095c141828d16421dcc5924033800a0324396827b07820edc2ca80330586087c10e821b0c560814148828d153a378c2d78411039a0ff43ee81d703b21e1c4028813164a028c1c187a0839b0014064872d04f60f0401982c3043a2a7410f82051bc6165431585af08220a3414883b707fa1f74184881280670014064872d04f6075c1db81d9006608142e7803f05060a4411980230822073468887dd10260bf43f441cd88221cb40eb81d9039a1f743c341cd87820edc09d8ad705b234443ee8b21059a0732019c00501921cb459480c9000a1cb413d82570b2a2acc3d8847f07820edc0198b1d05663cf437c86d3178e1de23d8c47f08372c7459480390b82106c79e477995ae1fac25684a905b60a2c4c04595800a0f040648779007e0b0c2ca80890e5a09ec12b83b715662ce43d882db05161bca3d8c03f163a0acc3f58ad702620b4454646f397562cc22cac0050b96170c2ca8593078203243bc803f05861cb413d809b0a6e18e426686a10d4e2acc04d803d007e095c1e083b70f621bcc3e787cd1a451f3e01e803f04ae0f041db82db0f9b0a1c5988b1d165a2bdc5948b2508963b1a3d8c7eb054604c456b477983ae07643bc877b8b32166c0114779800a0324396827b0782075c0ec87790046169c3bd829114f91dee0ec81d70ef2008c2d380050c6e2acc0ec81d70ef2008c208800501921cb413d82570a920f0429f83b705860a0c14687b10ef62e5c5b385d900ca2aac3968b67095a3b5456f47b188222dbc5d985e500ca1ec42568ed515cd1ec62088549078214fc1db8aaa8ef710441e083b70ef60b6c3f58b9f0ff6112c5c6477b88220f041db84ad05b21dec2258b6b15c6176c76e47af80ba37fa3bdc3b70ff60bcc1fe88128ef300141e082050b5229f2396c5cd008211a45e9427b957a03241e083b704f6081410382c3176e1f3439682b30ef21fac25682da8ef3081c55c83b71f962abc16687d08e5b074c3d78205156e034c06587db097e1de213dc0c904f600945688ac915662ca457986fb0e5a39ba13dcad10192075c0ec80230ef609ec13882650f9e02ac2cc87b08f9f2b440ec81d700461dec13d8599019200141e087cf16960b0c59285370a8a02d427247cf84ca09c413d80b10f632a7458e8b21164a08c41cb82528ef716642088abd000a1ec411887cf0ef61f543ec87dd93022ca23eac5a70b3214dc2a284c90c662dcc5a247cf81920edc09680ab06121f523d8c1d30f62104456883c105861f3c5408a9508961f643ee8ab29697169c2cc84c90c6d1f7606980cb0fba13243bd4ad196622af606480050a920f0429f83b70b8611b430685e70bda17ac555c2db0fd612e220dcd6308352a9e01f8fe295472b141598b5295032a0455e4a9f963a09b45924a87950e2aca54ac5490a7e14dc2a28ac105662d42548cb49059a2b62546c873013625fa543c2b316392a061598b4c94ff0f041db81d903aa04ac25b82da8fab35143ea47cf83ae07643e687cf004529f6161863694f7098c70f498987460a523f2c5c31b3518561448e948b7b02146db8e028a03015c2808e028b2304fc432433784f22e12064c33716622f7c00283c103ae0edc0ec85c301920b0c102859114f62a7c2de87e5152a182c10e828500462a2416d82cf1e2e2bd43fd861514f916f60ec81d71b1e2a74024872a8b2316f45ef85490a7e16442f584b88b2316f41e08bdf01920b0c00285c30fca16424a9cab916ea2dac57a8ada8fcb08140eb81d908221184011821d0c1916f61e080c9058600142e185bd088e184410e8a9d0c111f8e013802d157916f625481d903ae0f0406482c31b1e00142e18bdf16522cb4559802d00b204d42de87390d9e0214131827916422c943c0c5ed0f0116f659c84a9165a177471340c997be001406484bb0b860f041db85bd1f120b6a3d9c3b707f916f65ef8005019212ec2e187e50b2217ac30445918a9214fc25c42a385460bcc1748876854721cc17f8882839b26dc17f8a008193001429b80c90546151427240c983b2075c00285c30c6e) (ReplayFast.packedGroup 6 0x163e2178953173e3cca16bc0590066021436386ff000a01c459c8e03164102262338e22804b002400280450086011c012800104ee0f041db807d0df217b404482d70b1e0b7c12882890b7a016431f86b503661ae404385e10d8e368c3b146b997462b7c0998ee28d6b00240028043004a2c1c35a8a788c7f2e2456e86158bba3c1a2f0c1fd036637ec37d45bd972e2c045a78ae3170217040998f348b1f074c0048005008e01f459a82d70272126407f82b1008a009413b8b1d1d7e2ca216bc009000a011c782408980fa002400280471e0a2cd400086f90bda00240028deb05ae01f42e184990112039c2c782b10c2a01140218047004a09dc3af86c91ace16f457e8b4d06422df22decb3500021be42f68009000a37ac16b807d0022170c24c808901ce163c158863f008a011c01282770b7a04cc35c45bd84ee16f43c38b4e8b7b09dc59a80851b621b242c685e11ade359c6cf85bd16991be63b0807d166a000413b8731001200140238b6716d611340128b750df217747838ada8ec301f40048005008e000413b8b35046a015c78287310df22e7c3af86c70dfe380c11e85e517751d7e0048005008600940428087036a1ad2398c6170bce348a383c5e50e0d1be61e083b705b600140ec81d5027204aa03ec0010bd601f459a46558b823cd20fec5c11db106062f5807d8b8601ee2308608800301f459a807b0002111c7158b3108b22bbc5c94051840a01140114001966201ec03e8b35030210440008025005a00ac01487a10e6207f2000c181094e01ec0c08001082201443d080471725014603d81810002014413b8b350e622d9c37c805715be04cc32a80848e63173477f4655973e1cc2028cb35093209dc004805100f201cc6e5812d150202145b38f2315bd00060c0807b04ee2cd40e981d900021954004805100e612642538805020204b415882c1010a1e1c54887308cab06042538001030201ec13b86f9173e195402987310ea704cc04247318d8e1bfc7558a7c8df304e453f40018302000425381330ca91ae675f8ad88d6b04cc569400180f6060420887a10086000432484a7160d000613b85b51cd606d400046558c92152429f85370a8a12a457645bd9c022d645af8b5d0c2e19342e58db883fb2d3457e85cf0fd60b0411983330535060603d8bab03020094016802b005207f22c8c49b165107f659a81d303b2126408082c1169a2a1c57c4181966a07f40c0812d100906060fe818104ee2cd40e981d90932201409c810115c60ac41608053169e021437b874883fb2cd430b8591093207f22c8c045001209dc15880e70b22359c3a48b1c8b23163c3998e5f1659163e0ec81d500b2015c0298b6b15c60b5c09541fd808a010c023827703a6075407f812d03fa1b24042800100b2015c02a81a9172e2c045a78b6b162e16d479a87ff170107f613b8b351ace07f457e8b4d0b6e085c31b83250b962e9a0fecd6f1cb1060613b8fe080f7001403d8071030229f413b800500f601c40c086550df207f42c780270c922b2a2c7c00500a200cc13b80850d8e1bfc75582cf04ee176c0198db1177507f6002805100662b145b78bc9004e16f20c0c4ad00f719540028051006609dc59a818100f62ecc5718ac1017207f473086c70dfe1b5c3ae8b6b02160b2c1688bbb166a173c00280190c2e38146dc41fd888e116413d8b9680f70014028803304ee01ec22985d91e0217642298277155e1cc42c7407b800a01440198277158a2b9c0138451010a1b1c37f807b163201d45b785e50ec101ee59a8ae7158a00142288af5179200cc32a807d02f201ec2f981fd059637aa0fec45100a209dc01380850d8e1b5c73641818caa0014028803304ee2cd41e083b703aa36ec75187cf010a1b243638d671b461d4c204859105960b6412482df00ea090c35a8b53158a2b9c58c81fd1e620acc05c86b90b1a251c0c084388d6b1024019800500a209dc75180850d8e1b5c6d18dbb0bb210e43af8ad9156e2c3c05c81090302060c3e986b48ebf00cc002805104ee176459a8f2b1df22dda3a9cbb3152a1d245a745918b2200cc13b8ea3166a19543e78fe1000a01f414c824700ea00cc02882771d462cd432a87cf010a1b1c6d186c91ace005c5a98ac515ce2c6479e8f3115ea1d4c5cd85bf17922f3c3af8bca8f9f36ec2288bb308b22e5c3f78b8c8ec72b647148b588b2301f401982770b2236ec019807d027e0ba4431465580fa001403c876305320edc03983c105b201440048277166a129c540865516de2d2455c87cf16cd2a0622e8e228cab0014028865517922d645658ba30f9f116479546559d4636ec00280510066380c38286cd010a195416a897f150211645514763800a01cc03c84a704ee1f3c3b18aeb0c922b9a3b1c58f0d8e1bfc53e87631de62f2253ecb6f0c922dd23edc45d04f51f3e59a844704f6116c22b8b9a8cab2b9c22c8ade8b1f398455943bd9ad21a6213dc4951b1509de59a825704f629f420d82770fd6001403c833784ae09ec53e82770fd6001420d807114fa152429f84b90c2e09ec12b83bd0a8a106c2f983371e1a09f41378bb315ce2c645a9840900b204cc2e787eb000a2b1400c8009004e02e46dc8231045e0ccc19a82b1160a19540d581431cca0b2c08586d90db61b4435c87350d962f1c2c787cf010611fc5cd84471b15)))) (q (q (ReplayFast.packedGroup 6 0x378e6d58e95044e0b126dac07f11e12d865b08644977f17a45df867083b703340ed4d9b8612366c6da83eb14b5372e1ec875e9b6b0c246da8a5a9b770d6c73c4db987b234a26dacdb1073e2fca6d8c6a90809366e6c78ad49b2b2a145ff8d2b04e20cb45fa4d8f8d52100a6b1cc0f04ca30926acc31106d10af615e83c49a6707e40378d189a6300ec05546ed8dda1a52691c52f0a6612e25f9cbf31435347623984b898eb01a40d14c718182377c1634bf385da26ca5efc3bb05852f4e01d80ac84a317dc03882509797019c5e580aa979f17a43384bcb801604aa5e4c46d0c212f0e6fa8069015509fe13f827304ce31d213fcbf704b62fd2134c27f04d2099c5ff427f990609fc5fb4bbf8b2e182a5ddc7130dc12ede238848a8fa706345db87d28c3b16040fc861d1a312ede1b685f704a201c40fa4bb380760b0a3e6c2270f992ebe16f82d90be62eae0358252974f0a7414b806b1bb12e8e07882c2973f05ec1a84adf8ace2b7a5cbce65172d2e6e7d48b979ae6093403a850a97270c4c0a2833a971b0eec1a04b89879a1a5a33bc677168d2e162b286a497031ac46484b7d876620125bbc21b059126061cb89808c3b06141ad42ad855a18725bac397062220125b9c6b1020505662b286630d49055602384e680070564001815496df14c42a0849c96d71bbc0f64b6784162c5a5b1cd4d0ec52d8634882a907892d7e0c58e7296bb019c05741e981ee07a25acc61f058d2d5e0c28ec086b704941ad4b5387ce07ca5a8c1271cb52d3e0eb83131a552d362ac83d903ba2d2e6a68d20969310847e04b3986862a1c275495d87be0f844ae4b3582de0d0a592c0c70ec52c761dd833c9633057401149e38c46278a49cc5550ab224e230ec4790c392c5e189802283d315ac0f44b0f85b62c3c16f4b079a1e2c1c3ac4afd87be2bf2588c0711c412c3e0388252960f010c07e4b058eb2343c0218dda9603086c14c4afd87ba27f257cc315078919d62cb85930ce92bbe3108cb295db01ac1264aeb854a000469882c295d32d146964ae7858a2b8e19683c495bf05cc0f4486d8ace21b256ec4d109c911d6154847495b70f7469c4ad9829e195c2754ad782f607b256ac30914b52b4e0c1857503e12b463108f9c959b15647d94acb8e8a15646a68fb29593086c14e4ac5854a0b12560c26f1e612af60b38f76957700d4790441d88961072280c2630a011f6602b87d89573015c5ab4ab788a22ba2558c2711e5514663d08518826f16fc09b40d180520342557c3d11ec12aae22d8ea6864300d419048e18a3a2382553c05d1d0d25361ea894c8ec70f643b146b580da1ad2551c0391ddd2a7e0328f32953b115c70d4a958ace3d5a3aec2650eb92a461f68e1481e7074c07947078b9e1c1a360c3310d811e8620887a0950f01347584a818ada1a8253fc46b1d0929f603c8d5894f301346f6499187da3ee24a9c2451aa525362ab8fd2913f155c1fc87091fa522266c58e2b058521b66878759017635ea434c17103d120160b78663067d1fbe1208de48ebf155c3af416781d6059a0e6c0b9005e07320bec57502fa07c23f2c5810fc7047468c47dd87de31c23e9c18d07e20da23e7c2db05be02ec7b347cd9ebe0cf23b1c55903bd1a8e31886a28ec31b140f9475f819a077a398c54f0b091c1e02282c104651be62e58e42883b00b42da8ee90bb200b42da851b1c161072360c1471e251ae602b8eaa8d6b118c3d8463f9cfa15f42328e850ac6133c72645198b8e117c77380791a5e0b5e2b184731bb9069e03481450372069a028c1d703b2014209bc325042d009624a8632800300040128a8280fb0e9414a4025804a01f4048c067026d01f659a809100fa01b439682d680fb1edc03e42d7965211245964091804a1edc13b8b3500fa0f0429f83b70a8a0754036809100d601a4047808d05b2141c4c8894d0d7100963db8b35004a01f603e8004804b00943db8277166a14fc2a2806d00d6025c04a806700d2141c16b83b707820b640ea88651076214c436817d0d71009613b863f000a00cc1db806b0782019c16c8519004a01b429f854500d2141c59a81d50d6a1ae44348093113d1ae658882cd15a91ad639687dc8a3301b429f854500d2141c44288651112024c28c883c804b18fc0028b350fca01b4012463f8f6e18fa2c6c5c10072163231fc07d166916f60bd8b0a8b230194383458d9c020c94360407d827a201203dc0390b82367a012c5490a7e019c25c4001966a009403d807d0002022478242d7825a2014019407b966a00042e182d70bd601ea16bcb2d0002163416b802700522ac43f18ea31dee2aec27186871599163616b802b163a2cd401282d7005a074c0ec82c10b22040216bc059004a000413b8b3503a6076416b858d011212644028139020204b415882c1010a1b1c6d187630f0e2b7c7148ba28b1f0a143f5458d85ae2cd400085c30c2e163424c86328b1b009416b8b350b1e016413b812d010a1b246b38b351b6216343e682b10582367c58e458f83a6076407d863101f10b5e59a8001000a16f416b86170bce163c0388d228b1f179c30b83c1076e2f0c74a82851b7612ec72442d780b209dc01980850d8e368c37f8b350002170c16b858f0bda36c42c685dd15963cc45df87628b7b2cd400087e500b209dc01980850d8e1bfc2e182d71f12) (q (ReplayFast.packedGroup 6 0x16125f2cbe517ce04d461650038a3e1474472486790ce0e3c41d4d879b0e14127a0cf410a8214cc274500185ce27627ffc2f11ffb0bf44df4ffb85ee0c0c4404e399c7212e242ac20510a938b62b686a4845f38b443141638d122cca006c00d0626058c11748418a3a2102745c4d31d15210628f8840913f0f5444f4fe1882a16ac2d086710a09251e1e581de90ab082416248539fc2214c181885490a7251c4294ff98c3e000248bc51d122d35660ca8d589fef24c452980cd11393fd632e86a49fe73f7c3f64ff184aa14127f7c3a302de3422766c4d31d993fa61028fe891eb033447a41ef8ae61b140f740e981d2008a745c3131d153cee2e78f3a9d9b0c4c7664feb9b163faa49dc5510aa6153c49d485590aa0bdc7f04fed950e3fae273833909c9002e005800902553fa610382949fcf1b8c4a64b19807a2c640584be5826604c45f24fdf87960f241e689109fbb01b401f80ae9afb35f40f848fb819e032c47d48c38a3e14744614f8d862605740a64c85831e141a4a3c2fd128d2c5e6b78e1c931f15445c44865899e377424f850685f3219417c49899a862c5c1e2494b85a20b3464248838ae614b217cc2f91f1a3f7c4c242f9936a263c17c888290cb3f74432485784362622175c2eb12960bc4181894885d7215c42c82eb10a5252e4ad82ed12953f8e2b983e10ec13f864a5895505f221627efc2e305ce219a7edc541097121967ed887305ee21927eec2fd05e20c0c4bf4fdb85ca0bac4314f8d85da0b8c43b4f03823a3eea6f0c3e703a23f6a540c3f10fc929b61f0897a8e1b1c344d941ed83da26cc7aa870d85de286a35fc3e908050d3e125864305b90b4e6d585e71bc107b651b840506e60e641d28fdd0fc625ec522830d03da250c0e98d6508060ee4169856d15023ec47b58f8d14ea398475342d394da0a7e2b38f4683db29141868f9503a223c40bd83d10d7e1c3468987130c4e07b41a7852b0e2e0a7c1698a1b07d63c0a3f1c58107da1f8a7eecdff11551c36370870d07a2054c557832b0a9a195c3504fdb9a261c4c38b81ed05a60d3a7c8c2411f210d4e1e2835305b11bc61f286f09aaf170c6ab4fd98ba6199a2f0c02d0bc13f5e03a8d84974700546f64365843a2e8a0a5c0f102ca078a00dc3650295005600d80150255052e0a58fd484430e8c110809d05293f56328831c9d4f0f947534fd3824e0b727e5c24d15da01d40e04ef3830e3bca434c56701e221a27d4c0751b053e362e58f8c9bff0c246ff474782f21d1a7cec3cd0d3134ae26a854a973f159c6ee471586b634ac01146f18de21c545cf4f9587ca29125cfc30d06ee2e7a34dc3d30d3538062c985cf1c013e366ee82d708f218da6dac57d1b693e061bb832a9bff296c7aa8dfe94db18e465989e393c629b431289ec93c718844f14f77843a3dda6a4c3d11a913dfe00e801702550d461bb83509abf357c557432787a2054c1938aae9b970f646e54f7781ea0b0a329c65309ae0c727b3c3751d713d863188e871a793d7e1208f5787de354a79cc5591dd13cd6347831b07893cce00d80fa9e631aa47aa4f2b87d23e32791c3d315a13ba61c18709155d3a461028207052d1afe47881530d7d34a62ac8e908d7f0f4453b8ee91abe34a2204c4090d7d3c861ee8a449e330fac7c64f138c9a19c2784c5eb0b5d1afe03286bf153d3c1e5a38b4505ad3c0678087dc9e070f943898d13069e07b411a810505b13c061dd87ee9a93352438f8ef9870a0fe2779c3170fdd134626984d106393bbe1cc84049dd32914478830d0cb2054c1954ee38b9e3b8a773c31707893b962e482309dc700fc1184edb8b8a182c2cf86669db317241644ed5832a3afe2be84de9d233a4469d4eb987ba0fe26e5cdcb1a9a2b42569c3e515a53ac62c986669d57013475c43278dca1c441934ea7830615d41a88f8103e13a8e2e286669d3b0fac1ff4e918ede1b0c5574e87858e0b140228ed288c7118c2834e85882a103c2724e73948a39863358a749b6b12e421e84cc8c33186425c4d758ce633920bac42902ea35d26cac22f007e0cea13bcd951b6a0e7c13b8e609b3b37d46ce4db59b6a3652737c6ad192136d66e28db49cdb1abc31c8cb29cd70f6469481cd0ec539864d982f913dd396e26784211ae939661558fa29c9b082410382da9c1711e46ee422f8676382c1174e278b9e18d2711c6410c8616ba5b5c4cf0ac6108427243b187622daa710cbf300ea0b6257cc68f15f12fce5f982de9c3f17cc1294d8d8ac6363270dcbff17ee097c5fa4e1989ae152a705c33b0ba60cfa700c297053a01ac6c24dff85ea286a6fdc5cf1aad37b603781a29b6b286c1738db49bd70fb468c4de58bea19c26f1c3e314891aee2c086ba969717dc3384acd96962b326dac27713dd366e1f68d449b33150c29a84e684d309a45fc8c7f04d6322a13bc2771b2b2dcc6cd47098e120fe2698cddf00123732695c18b1cf12fce321825305b106460c88f9484ef366c13b839f07fa0e7c1d983b51ee6101213bc9b31b3637945f983eb054a2b9c314862d0c3e0e4c34682771a560cb418a8d311b5636646d04d319b3637945f983eb054a2b9c30f82770d1a2bac1c983a1025a0b6c6eb8de300e234c46da8d9495cf1a3457382c50a6e0cd4352432d865a0af26f2cdc517e5378e15285ed1bc62c3a5d9c2251765) (ReplayFast.packedGroup 6 0x736227814100ce14f41a58547039a2ccc0ffc5e7097107361dc83c30282019c03582d9011a006401286910d1e08142d782271a8a0be20a0c34b088e00940a0840f0b32168481a860d176a11245ce4141888e009401f80af0786151c0a087b1027603120a0c025007e111c05881a9015e0d2c1e183b9077e150c102802302821ec409d8231063e2c640a681bd030e36545f982c71f961cb41a68b6d15862b945cc8b0303fe017420381cc869b112455f8ae116d22bfc5bf802f017207fc166826108110d2e2238437069614341ff80251fba129c25f8d8b207508c601283c3045608c42e782c6869710dc1a6845b173a0d34012834b150d143621b8a93088e009454385d507861f6c819443788aa0ffe599834d840a17242c84025869a00941408285040a0ffc2e98b3306d30da459f441d8d062e3a1a6c34d165d0ffe348868f082240121a6c34d20620094140904115590d361a68025050a2cca1b5ce47010d0d363448025069a40bc2fb828120550d360128281069a0dac12b841c86d706dc1b58ba908a6176402c8257086e1ce436780871e52192c0148abf17422bfc19c870686d7009414083698d0a0d32012c025164501863478de4804b40c4030802506d20dac552867915522ab4347868d0c922a8435583991a950dae2fd8060804b0da4012836b08a6015c286436b804a1c046b7836900c20dac2fd85b30bb61a0c5d4436b8d1e1a341ff836b0fb61a0c5e0436b86d611743258bb886d717541e185350a861da427482c706d5176e22c8e1c804b0da422d80610d1e1a341ff8369004a16cc12b80571c061d742ed823f068a1c1433c8737005a1ae417a8dbf162e1b2239bc68f175a352c5d2470597ba12b457845fb8d1e1a341ff45f18d8e368c7198c76804b095c02b8e03205e17541b48061051e40c4348868f0d1a192c01285ef17aa125431d868316023f645ee40258c96015c701875d205e1754348868d0bf617c43828025196117ee81785fb0fb62f52382c679205e1a3c34685fb095a2bc41ffc3351fb10dae1998a7886d301841478b32869717541a58eff158d0d2e1e180c70fb60b1a031c68f0cde19c427883450eb501861b48b3306962c9c1dc83bf00c217a430285e706d6018c1dc904107fe28f41be8a4a80c70efc1dc836b040a17242c884510e6e2f12030c2050b9216441a58b2700c240c4348868f205e16bc0318b99005a3c5c12b868f0e0a19bc3388195036e1eb2382cb6d178a371c2fec7050d9a2ae2031c5fd089a27ec03183bf07720dac821904116f5018e12b8b7900c63a945f049fb8bfa113412b868f07721a34337867109e20d143ad8b9116f51d6e72b8c768bfb095c3478b690bca17f45d6866f0ce213c41a2903f1c2e382476445fd96d20ee41df866906920dac408434b86d22c9c8188205153617241a5902f0bf90d2e54583c307720efc2f485e706d62aa416d834b154117f62c88a97151617f4554903f0bca019412b868f0cde3a2433845fd952e2a2c12b83491e2e383a2c8c6910d1e10447844369a06217f414d434da0822e52031c6910c8a0b2c2c84061877e0ee41b4903104ae14f42a1829b179e1d6c2eb85e70bd6143c030904117c5018603083b9077e0da41a680630e6f0f0c1dc82db16da2ef41a5c34913f5018e1e183b905b6018c589834b09f22902031c08b06921c1439b8063163627ee16789fe869b0f0c1dc82db077e0da45b28b1517062e2c1a684f913f51d6e10283bf07720da4818829b0b922f3c348868f205e16bc20883bf07720da43ad881f208a411c5548bc5089a2eb2823c81106920d3458a504595162db42268b688eb710441df83b906d2095c223875b20822dec5f1904386922042820c3b90d1a2e461fe86aa8eb72d9458a8b830eb62e4281fd03f152611445cc503f8892115c54b4bcf8d1e2f3a81ec5070ce527ee16789faa06340c41468689164d40ee3248ba4a073113c59750378e5a0b1a81ac44f08aa2e62819c769058d40c61488b32a05f1a443478205081e17542d7502d8d1240ae33f8b908b6716d42d98ba88eaf179412c8aa70eae01ea814c2b51b3d409e035803f050602ba812c5d11f99408e31083bc914b189431188a4a043179c2f9829880c7018c27c843aa03f0df475c47038af60fb40fc46dd88e61b7220fc5c1083d086601a85bf043113be034803d09dd1b4e5538bc70da61c0a80ec3450dfe385a3bec02b0ef936fe02b8263010931de2f28dbe97f331dc63f825d17f1406e01c8218a033156c27250178a8214cc2724da98aee3db220fcda9083d405635386a09f9b156c68b4e539f9a18cc3488e529b6736cc0f850138d4e100a808c3a11b613f1e2a988509df30f1c77c4f1b87a20772127c24f049a164c78d422d845608b4004859304a5076e2ab81da883b016420e4ab780562ada779c39d1de52d5e0af8b569273154449c4137806a04da3c0c5c50f0139661e88fc69c9b048c72c42ad8c820ab25acc3c116b200023e7ce4d0f9d0dbe0bc836e877b15441de470987961c2279ac1d71e691f362e287cca01f0f5c34b500d8026002408047098e12077a766c15d1d9925de2b9857112ed402e2b98860891b3534246417d87c205f26d3c3e11b4d2d4e0838b52a01315f42834fdb8a723f6a803c013001203e26becd7d0b0940162fc85ae985b15cc7da4be78e9a))) (q (q (ReplayFast.packedGroup 6 0x2fda27ac3cb203d104e08d8fbc8023004440c83090f8a1e5200fc57f0b69006613985e08023104c00f8807105e004438285a70b0a1d2c68984f5003210443e5854d1296200a2a6c1f307ce200a27ac5a10f821c143e58413100e20bc38285a70b0a1d34371874b1a261eb43138e5910223cfc406441389ea007c403882f0a9a15442a9854f1e8e1ee420987ba8e0b1f8c27a45a1803e0a7c27ac79509ea1eb4403851f105d16662d583c489eb007c00884f50032104227ac2f51005006600f80110b4200641f582a51f4a1c6c58740198b4200647508d8488230fac6a942d5990e32d416a8c46881f03ac161401f803e1f04403882f0b3210443ba84f50aa61c143a686e31cb21e643c2877f07aa07740a7840e8f33201c41785530e0a1d343718fb30fe91dd63cc83010ee913d600f84f48823201c41784110aa6007c382874d0dc612fc41047058b32201c41785850ade15cc38287a688231f0400fc4110ace007c58387c589861f123c4c81f18f9104625d8d6508221e22136ccbf04da09c412c8ccc8197032c61a45998b321e5418087f48f131e2418087e88b331f841d280a30b42166400c8fa51d4236147f2829a8fc31f8417d87f4904f06f428548218f82209c4a687f49027204c319471b87363712225cc190896308a2dac11b0e35112e2258c248b5700043258b3089eb20d427a87c08b4f15cc3e544ab804a0f0c16240118b56169c00887c50976209c0e985990c6620d43108b37095616d469a45ab802212ac4104011882216ac403882f0f8a130c00f801101f6169c2d0864503f61f2c3e088270f2a15cc6e58731019a20d43a68ab5156630d437184ab129a34d43fa869f1a812a961e68ad082fb05f468a87ec953738f46d0474f8e761d3a54bcfe70e991e9e28f85130f4d2a4e0128eba950f35947b58a86951f19646574a8b9a4e1fb2543c6371f6113b61c98e9e891303ac56f40ed8ad603b220acad10c421db439d8488881f103c20a86630aca13b2542c30d06f219ac75344138826103c31880ef1ac129e62bf8c8493f702940e5482b8aca139a410c68d03a615b469a481f98120974644427f84fe2fe2409c6e90c69201e26087c48fb715dc28347c58822207a3d1c3ed1e391cde1f58dac882310442278737088e16842cc840f0c123252208c40f0e6e1044649473788921cda2ddc5bb20511e8615a807a8f1b0ad43ab478b88a2116c22b8ce68eef11242278c14883f00e420f475b88aa306a35bc57307ca35f22ecccc3191d16d62b384c30b6a13d43bb86930b4e1664008801f097618cc3dc80fb0c4230c409a8c008b6b13d434985a70b3211b426185b5097612b431987b90c42329c3248cac8b6b13d422386930b4e16642088011081e007c25d86330f7203ec3108c97194231046538c3100be16d42ec86b68e370fcc68c44f589ea1044207871b0eb6324c2278c948eb713d422484f50e6f1c6c2088455193d1c6e22385a10b321822342c3850fd919e633c8db88be30c447c5448d891a25322e9c3971ab114a62ac871b0ef113d62f8882f0a5213d42d5c4bb103d14a629485ab0e9a1b8c3b3876309061de22d5c5590d0a1612294c81f0a52130c39b45298ba616ac40f85590ec61b9c371873b0e9a16142948487097616142b7875a8e6f174c2d5881f0e6e12ec3c583d90ab2408c56886210a521c6a39bc0cd103e12ec2e985ab09eb1cdc2978559081e1d6c27a874c8eb7104420a85850a26147c2b988210f4632143e247378e6e053c6dc86eb0ee2348432b8e848e6f103c20a84e68ba7174c20785870b122cac5948d348b57207c26185590d2616642d5840f0f1a1cdc13b873f0cce1dbc27586c3029e36e239bc78d04ee201a342c56f0ae61a14382cfcf08223f840d087ca8d0b15c441544f58dc61d9c27a46799a9a1de22f8c40f082a156c2f884e70bf7195c0a78b4c8be3103c20a90188bb72d8c3bc45d3881e327227acd2115b236e21acc3591cd113ce0358e4a88bb04bc04041af80aa00ac0d78273010d10de1eb86230aa21a6220ec5cb0d3a379a1b4c36918d213dc651436989ea13cc636434b9cfe139a0b1c5bb02c509ae30085ff134908c62af901482c70ad41368d9e8283013401287a11e21009601282310baa2a1c1e185d304620d2c0128eab066a3c2c817814108d2119c22e826b0462119c0b1868d0d520da20b1c025028208c4755834b1e160cd425e8d8b08ba119c234902f02c609ae57d8b87151e2e0c81685f716ca2aac135843686d31a245e8434b804a08c41b485d5069614d42a184e886d308c42ed846706d210745c343698462176c23383690d0e2f322edc0250462175454383c30ba709ec81945b387b234e43bc450d977a13cc5f044b98b061aa221bc6c7203a17c2204c06910250ffe1328b22846308c429a854309c90efe1a284f1034d0d7e02c80290366021a1a6c68f0bee0d7c338434b80923bd217cc4bd0d5108c60128f0b1b3105060a08447004a18420ffc5e70c190506599834b02822cbc2298a84839b1a3435441418696009401f81411dca07342ff8bb4839b00940a08eab08922caa0a0c34b088e00941e181cd016604f4597814108962cac81b8a8682830d2c0a08067003214f434885470d1e08140ff8b32839b0504033853d00320d2c34885470d1e08140e685ff176a07fe2e481ff0b5d) (ReplayFast.packedGroup 6 0xd4a11ac23506dd16b62e18e00865b009419645a980622b022d1c2730ca9166e2e187cc8a03009457144cb876e0b5a187c4cb09760c3c0d488c28997153c4d543f5899e2622187c8c70aa605a4481420b8c623d92104c7f1001f082410588550c3e0004187800f02190c3e42a8209040a0b0c18780f70b52166c319430f90aa187c10482050586031c41885db0f79043634683c4820f0fbc7c8402180620c3c6cf40179296199a007c00f002e1e0c26286b0801f2bfc00b8783020e1e4428084cb0f1e04343d48207191216a42d1800f004219141fa8cb7072a1ef416781770fee1e6c0a98c60821b081c64485a30b5a07ac1f8811d0ce2312465e85e302191ea63c1801715fe132c3c7850107de040c1d4450195fe1e0c08381a90b46166c1038205191231f426580a30532302430480570056020422385010d8e32dc74684a71949132e2d1859b0c1632ac2ff84c30fad005e2d1859b040e081400b87a904ae182c26583fb04d9132e34684ca8f531a3426580170f060fec3ef878f8b46166c7488fe9014e1822265c78f0039005e34682090416005c5a283c4802f081c102801701f3322412c8c7c802f3d542d485a30c8a0fa42658207191232dc167801700421f0c3fc87d11e9a068c07c879a8f231e0c2d4859b150d1e0e08387908e7b1ac47d841078612041c40a47218ae61b144cb4107820e1a3400e83eb0f1d041e26587c7099620042d485a30c8a04b47bf8207020e199e61e82cf18851666371874d0e6114361e8875e899707543468afa87ff06f4284433d867a17ec19d41a5823a06921e7c551079a0e14545873e87630adc15a8c2e85c70f2c2b9855307f21c8439e858485433e5c000407d87ae408a00ec2a1003a0fac3f8880105c60b9c3ef8791073e3fa403e80a70f52148440d42a1803a0fb43e3801d07d61fc440082a105c61f7c03e82e70f210a8600e83eb10021fc41508809079e0fa4407830d03a20fb41ed80170042068c3d4817b07fe041458683b087ff0fac40083e9101e1ea40bd8021002e0fb40d1820718ca0b3461c407d814601f207cc17b18dd007600e868d08061aa43f880f90b36007434685a900c618d41ff84bd10450ffe2cd85ad0d1a199c5ec830109961e0a07ccd1116060ffc07c801c87ff0e7c74840f98fbe081c10283ff0a1a2d5200ecb0115be003c00e80170412082c1e28005020214dc000861f0d4a03e42d1859909923bc22ccc20904161662587c46909d52c0658087f09607168c2cd860a9047188c312882296032c043118830960300046a14aff84ae168c2cd8207040a182c6d0407d840e081403e40f9801e005c00e81d301f200123c7c209041621547fc83c48f071e3c32c878295f70fb46a14af19c36320c12e8c7895cb129471c4ae187a23ba256fc1d30d1a350a56cc94b189104be0978c0886a30c341a84acf87de0a9416f81d3078a0c5c18c85a101be03c40114ac7813a087414a48a58cc63b3a43fc6810cf6337a43dc8a510f6188443f47e185be1f8416c4ac38c621aa255fcd6d08212af63bb8c1281f7004c00480fa8ee71dcc0f84ab982de3f3233fcc8f0cfe322a55ac11d1cf12ace1f9811b03e915ee1f9857a955b0fac6884aa98b022a8668c8d330a79265e2b98b52931310f480445a1854a1682460c2a51aee168616c8d410b420b0a091c2a501be048c7d148bf89d22b3c272486d9a26342a3a7c74f090920d61e38f38878700942558b1f078609c4599457b8af6385400881f8905f027c04a80229043098c70140d7856e035a05dc0bb0086004237cc6631a2d18ee37c86170cb618ea3a9c0530ea511763ae8db71e6d009e029802708b9207e2bb8e748c1b170c30648198272376a008c0111a3520460088ff4901b00445b348078022262238ac0110e29200e0088b5e8feb00446dd47ef8022388a30ec0110c391fa60088b5086b700441ad47cf80221f3a3f0c0111c851be600886f88f9700447c147c580223f0a3e0c0111af11976008865c8f7700446bd47b980223e1a3d6c01115791e9e0088dc88a4f004429345af802216ba011c01100451e663548dfe8efb04ec5ae472980923af2337c7291e2917be2f78bfd08922fea2f7c45708a2324a29ec01110d9018629e854300c240f229ac68f0a6a1a342a186670ba2139a031cb4700c641021e1c6910d1a170c319406380c60f0a1a6c0570ef9018e03184a70c922cea031d039069a19fc1ff8b4316462cbc03186490bde2cea1a6c34d0cfe2d0a1e1c3c316651436138825916e10f0e1e182890c210f0e29a8543078617ac6f78ef109c90f0e34883c3077214342f38bda8a1b00941e18b470cde2cbc308868d0d221e6414982570d1e143435486ab097a0e7c75187a7207e3a9459147a78a6a150c2e38dc10859143601283c3058a150c29e8505154214343d3845113b91e9e0128b5b056a2f523ccc5c30c6a18cc24c82c28cdf14f42a18bcf0cde0d84283466f8d1e17a4337478782660ad43c34795827a2f4a3c2c5930cdd05260a48d0e8eff0f2c2a98c2d03bd1dd626784e48e0b004416382c5017636222f0c2a50fba0fbc1e287ef000201bc30f8051058903a61dd833a81cb004406e80e881b3004407280d88b4f169c4608385117d169e1c4838f132d168600885cf1c8501460088051000915362a68bff04c6320a2a6c27d04ca)) (q (ReplayFast.packedGroup 6 0xb43a986c90d8e359c6d187a11c5231ec7938cb4806b00c40158c07191e17b40108c9b168201c46fe8729196a09e463d84a90c1a328c658844d00b217743d08da5087100c60188461194500c60158c0700b2111c6478021193610d439987391ade1b3c54e8ab719723c2c63d402b840e01ac01e87b5059600ac27781450812111c2328023025a044465180b7188e017c71f8434805701ac3da85ed17560fbc768836d08da00f4103806b0bda2eac18b80230f6a2d0423a8c7b0042326c66080b102220c640158ca31daa39f2015c42f0892142c4d18a29041e2772010c02b180e00d465480211c76321a010c0c9004200d4654802b180e11ac07e84ef06d2142c636803118f63bdc6478261046903f601a8ca90056301c06bc29101ab00c463d40c98056301c5a08b43047d00ae0108035195200ac63d8ef7191e138c3438cb880570084025803519522d0c0158ca30a320342015c26f08a20164217802b019231b41b481b106d503260188c87004200d46548d97191e03241df40d18062321a064c5bf00562adc19182731e3d020663680bb188d013605d8c32806b008427186831971009e6e18c868043008462380271952192411e4021804200d42348c06806b0084223804d18f600c46438027195209c462f803500a61d4c55880810d9230cc6588d670b9a126c3a48137056232e431d81808103009c3258ca88043013463d80271952008460380530c9632c47158c33156219242298cb5094e328a010c04100420204619402184e216dc09880b905660084325847f1c8232c2040ce2b0c9632c2026cc5f0baa013401780291866301c2348768809b17540268b410102301c064828300d605045498ca30be632d4068844715ea30cc3f5813a81a3362c25f90268193020460385d5004e32a4643875d0e021b44234872d1b161da4658847f186604c405c80d68103009c6548c5f036a09f45a0845d190e0204651878305021a22040c081088e09f479b86c71b46014c72f40819b16192c24a8cb0804f317c5a08b430192311c0408ca30c7e301c0148133004e321c018826318f6013412c807718da06ac0a187d901a2323c364828f09fa1384772402796862d0431f8c07026600a402980790a3209640238c7b186609bc15980b9004e042c16586f30512323c0db83210dee3cda013c0b900521b6436d86d11ace1b2c06a821102a6009a040c0c9188e317c77e8467186600bc07e8c8703fe29fc6c58c07010231ea0ffc0fd190e3bf461980b90262119c2e3847f092a32c406b86d50df6191c65a81ff04ae0a1410a8c7a81fb3bf461984670b8e17940188c7b04f6362c658847f056e1b4c12b81ff0c8e32d2064cc5f01fa01bc033807300e231b46038ca3190e00a413180c88277191c65840fd96862d0407e8c7b04b204ec6514259809a117c69782d7096904ee07e8c7b0276301c5a08775190e098c62f81b50052015c2288e1082770134148846b0ef903f662f8031190e3bf425484671866328c0408c07051601043be4081856600d41378135036a016455d808119721b246b383210f02323a018c13b180e2d0c0188ca3168203f464d823f8c7e08fc65441818c9232d207ec0fd0e4e311a07ec0311946096402e80fd094e32d470187011ace0c0403d40fd807204ec6038181186600ec02e803119460964253813d196a177c70187011ace16ec03d8cb10562126407e80b70f5d060602e8031194609641d88f3c827704ec64d802b0062328c0c085d8847f192411f413b80ae00c46518259027632a43ab8e030eba32d425b8c468eaf00ac38086ff1ace1f1c57985bb088e30cc7158cb08e4f00c435cc4a9194517662548c4683030b340188ca304b217642dd8cb10d72060465446b980ae096422c86b90dfe1f1a0c0c0310302328a2ecc05707631bd437f8e03047d04ee0188ca30952311c12c8efd186604ec11fc4a7196904ee2ef8edc806304ec0188451180d00c609d80310892326a018c75714fe11fc2f2806504b208343968efd196230cc1d8821500621b4c37a8c470dfe380c11ec4ad196904ee3ab85e500ca09641068727180e04ec236823f19361cb477e8cb1059230cc1d8821510f21bd437f82f5047908fe3ab8727180e11b409d842f04b2176411f8c8f052606f4059472780561c9c619813514f51c9e015875704b23bf464d85c11d1a1b1c37a87270ea616ec6cf8aa3188e32c4158847f02711d5e654844f00ca09643ab8c071d1a1f1e01585b70d8e1bd404283011b3d1d5e74687270c9632c43968ead19350efe2718cb88277179412c813d027630cc62382b300622a9c36987570e0211fc64d8d6714fe1d24654423f8f8e17940328ec50e021ccc11f83bf18ed176665182590bb20a4c28583691345176663682590bb11f3625482dc8f8f3b1c62f4139903204e431c8fc501fd1a263448c8e8f8707dc2978758866b0cd476947bd88ae39423d4c03f1dc11e6e0eb87b916b11a1639186848f2318842ed431987de0c5c18c87b911811e3e1f782a505b20924346878f0f72075c773478f8d1a0fbc1528b591b22230215ec02505791be62b286f88e530094394477788a21dda3c1c0251e211dd60128efa8ccf009475e465580ae2082204c03d081113ce2ad8774850f0a1c27943258b82406a10cc325043111d60128eca86df18ac23a435387de) (ReplayFast.packedGroup 6 0xefc0b083d10a3e1eac452880a882b0efc289882886d70e4c6e2427b8796060c2ba877284e7158c1b5416184f620b40b087be83cb110c8044171880e102c2a7874f0e6105860b0817103ca20ca0b8c51f0f5505860b485670a3e343c54a85510d161034205879d0a3a144c39f879f0f4a1d940b0879703a2220a0b0c16102e210247e4810b004610fc13944098afe133c2b381d303ee34643ac810b07723952008c121002105ce0b986f884331f0c08ac115021e008a0fac3ed0271065e0ce83f10ace07d40cb8218833b04540ce43bf84f620b21dec0d503c50e063578dfe81db0454076400f87da003a0fec3ed03f909ee13d84c10a2e207217cc5610af109ee41482f9102e15dc2608407070209ec2b08d7f0762031c40e8833082a0f4c40585211a4a1eaa13dc3810aee0ec43df827b10650ec62af86a70b150e0625e882481db043c06a80ec86db15dc26f436b88e6377426781d903ae0d7c0c984431ed90d7e07e80230852139a1adc0630a950d4621684f2840b35fc06f8d0f01e20812190c47b1bb90c660ad818084f7101c205827a85f30c24262879285ab10947e040878ce6021a15bc6e316490ace21e8a78850f05cc7e64285814a071a141c6210ef109ee310852884e715fc7b64271808a008a137c26f19da113467a426f88b2114c67542679ad6143212fcaaf17760d4212ec40b081a1af212dc3ef1f5909661ec83bc847f196c06a803d827600f211ec37d07020de446b4239879a2b6c5c442358abe1a9210cc0d90eb1022e12d808a829317a41b08f1280231604239856b026a05241dc81f90022343a0a4c1d30292152a09ec02302ee037c0f340c98c2e186201dc13d0076019c6e680c90f290856166805d0471084614187a8801f003c554420f801e1e3a104c00f0f3502ee00780ba840f003c4174205801e15ea0ffc00f159d07f60078aa0836f003c38240d9801e0362072c00f01c9004600780108367003c2c841af801e20420c0c00f0e29058e00788028283003c3fa413b801e1fba09cc00f0c3904de00787e8826b003c1ad412f801e14f2085c00f0f8903f600787c081af003c32e40d5801e1eea068c00f0f71032600787ca8163003c2934083801e16ba011c00f0045007671286a0801f020c007801c8107020c40a40878cd60062041c2ff0411020631085b280f731f403cccab04be322202cc21f1589015e624812f1869015626e842b0ef501366048263191100f61218fd2806f23e4566896e806b35b46c34031844a2032016c29b007e0a5a015c0c7027d006600c8ca90c92192c65a8cb1197a185c3418cb90b961a7417c8632804f0c5c7d340218b4a18da00cc021180e2f240108c070032035c64340218042326c22b8019190e098c0138c8f0042326c00c8c870062317c01a8c7b051e00ac02b866f0b7200b201ac0570b8209743374031804e323c00c8c871dee0352016ce95196100ae00c8c8704c632d40138c8f0032321c02b803118f63bdc62f8e5d0d8e1bfc32a40278032321c0108c9b005a00ac2fe80268057008422b8c9a804f0064643805704ce00ac0138ca3094e00d2015c0271946006464384b70caa32d2013c03118f6081400c8c8704ce015c0108c9b005a1d4454f8e1718da0b2c1a280270e721b3c0158087010a317c0d4812d0092051401b835b174500de0998c46804f00640134035990e32d416a8eea8063034400cc021193600641458c0708ae00c462f8021193600641428c7b0b820a2c6038289191e095c1038035194601642d48c33007a1b246b38036807b008464d802d0ea606bc04040378042326c00c828518f617041458c07006a328c02c85a9186600b41448c8f04ae058c03d8cb1056212647248139196a185462340358042326c00c828518f600d40108c9b00320a2c603802d04ae1d4c2ec40318042326c00c828b180e00b41448c8f050a31ec12b81b3006e1bec3668f37188e1ae4015c44d06bd00660268c7b006200f46038021193600ac62f813304de311c2548ca3089a016400c858d191e1e0465c404d806200f46038b41026a04cc6198c47008a01c4333403784e607f2018c04d007a301c0108c9b0056317c01b8055188e014c018872f0d9e115c041403180aa013401e8c070056317c2f68021193601e4658860d0062111c64781cb0b4609e441d8c7b0b1e04fa03cc03d180e00ac62f8021193616e478a4055809a00f46038021193600ac62f80370952328c226805901061b246b78e81197217143fd404d807a301c0158c5f036606ac6478d9718d900f60158c5f0bda2d0423a8c7b007a30cc0268c4708da183465882b90042326c2418037178e1b5437d8df7043232e2026c5ed1bfa32d4236860d027500f6035846d0f6100d676286c8805700ac2f68021193600d4603803d08c2328c1b480591b2e323c13c87bd19721714305403d806a301c0108c9b005613c453e8ca3089a17b43068cb1040e2d041b48d9700ea323c394803d04f206dc63d8c4713ca013201ac02b09e211b473e84ef06d100ae0158ef718f600d4603846d050d00d60108c9b0072365c636805500621cbc3678457036209bc04340318042326c3c08a9d197100ae01a8c47006200ac603803d8bda323c0108c9b168209e401e8ca300f21ca463d84570c1a32c402980210f0e326a01ec5ed0c1a32c40108c9b089a))))) (q (q (q (ReplayFast.packedGroup 6 0x133c1fd83990afa12ec4c48df104aa10742fe84a303aa07e410e80a105322f3c2a585650d5110761cf8399074a1e8c6fa863d03462f941468b0f083a37420d1cdf501f6068a15fc4cf00c613342b182d7078200cc24b8f771c6107e62be81f9033204d206fc4d70f4e0d9a06ac00303a60fec1cf858d097215b41708d5d01be133c06a8097131237c412a801b021a0aec15f829902921a922fecba3131101166a080450589068e79981a28bbb34c40058f788ac31a3c2b084aa89b7087426d45cf9e6a020a2dcc7a3000516de2c98e988b5312dc55f459183ae1bf22a1cf43059113f610d8b1d1a6d108e45e872111a501fe03f8e1a8193107c16380c90c6509861308c0e883f0b1c2e782c2869b0d9c2be8df1069a018c1e243678a86194c1e2427580461254062424f84d2093c13a434d8ca6141428484431b050ca6194869a824b0c340a98f8080073aa42118103000604941a6889b1e0e213c44c86211fee176a1a6cea90846040c20f8ea90846040c2678003024a24ec27e834d0b160d9c4c481790b7113f600184cf0b1610f453c84218a3e237a1d6c56511490d3647b896b1b96259a001cea91e0e0494211830900063aa42c5843d168e2d1469681fb0afa3f1c7b6817906990bae2c7813680070bac2c1867700060ce62be8272864b05bc72d42eb88460c240018ea908fe0c7c158884116d6108419c8e5a80bf14744514003864a06a41848423063e13c4754858b088e15f421e8ca5099e05bc0818fef1eda0d9c53c8c6102f2017c39982eb09fa0f8468580031a260f2c38e81e90b510d362c88860864b133c184842309e2160c358858b088e10f46f883671312329402f82550e661ce46448d670d9e0c941d685dd19210c9618f82b104ae086c63e832504260d3464e85b7181229fc65545dd84c2219a03bc4cf0a0a01dc26f441f8b061acc78343398672327420f8c7c8bb3147c47445d587ba25920d7c569035d173628e89348817154c20545c18aa2154c49745bf8b9218222ddc3ef08f116e635b8a3a8b5f147444b45a989ea224a022c0451b9911e61d4823d1921108e2be84f1099e3aa423c85a9088e10f46f88989031206545a38b45194a017c3998d6f084616bc65d8f131bce17a42b2854b08f6081c232842508dd16be0d486870d06324465581bd03760e9c1448c0918c2095c64480291b5d108e22385b10846327470e8dcf181206e463045a988f215f403182730b1511e62678583168e2d1429e82d70b160d9e21e8ca5088e0d146f8898906c20d9c6488c8904c2383a21ac56508f211ec05880fd09d1017e21a8dc30866017c64485dd18923cb465b45a58b06018c5a285a385ae13322c8c5730b0a1adc3a5886d1121163e0eb8e18845308a4162453d875208f45c040e38a7a038c011423986fa08e2024c2c7059201243d3458d8b061ba4266458b8b0613322c3c5730ec108f62c3823d071e0e1446a4587847a236c1c48a1e824b049428f857b82d221122b5c51f10710c7628f884284a70c742cf82528acf133c80445618c5e18ac041453d8a7a008a2aecee51d5611ba225c44b11ba0dd446c444b86f60e0c511426f84de112a29ec7a71cf514b629980c486cb0a941b2452988ea38b2258c4b10a1d087e7ed9008807b0a94161821f0079149e1e38f668a331d543918ef888cb064c232449581be1252092c3090b0619dc09285730dd2074c529854f0b0a1d2c689899714120a940b488df0c4e28ec6968a270712374c4348b81075e04dc3ee44e1862e0432092c125061225b226dc2a50585131e0c98f74896b3e6c09b873689371c6c7d08dc507d6052c15281d305c23574086815b0376355406f80230886142a232c189004510263d383c4824b1024092812e881321a4204437f80e6008a0a0cfb90766063c5ab8140846f0dfc11b860108c90d0e0748f71068502f610d8d3705921a7458e4021960e02f41e286c11e5e38b42cb8020892b03c401144758c5a18a4041441587de3e62203c407115211b420a8fa5060e26ba236c8a90612295a1adc3d103bd06062ae8587098e0d6a0a6c0df0a6206040b1814c88cb31fc7a58c8a88c31a3c6c842058ac208120b0c1611cd5001e0b08006880f101c476445f81ea04da22ec3eb054a38bc6e244598c42122a203c407098214845314415882a22a2229c559155d10e6339842f9cc20062215c39f1591105617a8a16881b0f4c811440b8efe04c47f1440794ea0fe628f88ec81770b8405d8d5c877f1bc4313433d8ad234f423986310a96136c5b7433584360c4419e41e98e3a1d941fc8687131d03de2b686311a7a11cc07b81e909c61272159c6a71ea909762c18b72839f2a5c398416182c20efc28f87ab0a261474414881d099e0aca0b0c1610f9105c616b84bb00c505860b883bf0ae605842a981cf10661a2c12e8be682e30cd42b28415077e15cc28e881d080e053c5a488251ae20efc30f8170880f0584081880b07a215941df8553039e101c206840b03ba1b842968bb11612138c3504335866a0f8420a842b0aca0efc2b9851f0a3a1eac40e88a510160e143b9857d085d0cd620a842b077e15cc28f851d066910be0bc843d1ed90cd6267856502c20efc2a988170f5620742c2874d0dc6077c0ee80c7029e2d2427484e7104a1a74212875f129a1e4c3f989fb05920e9419a442b8aca) (q (ReplayFast.packedGroup 6 0x2ae0ca8b9b0de60d8c128850a8143028466782631821028613c826080eb01e421e857d00360b4c03a89890a0a06545df4075887a000c03c899100923f6c082886100ea0f9c44640798036000c05084cf00f22e6c0558e9e80f3133c050801b0092000c278887119121694223843d07ea37c46528c770e661ce46b786cf00f20324200812b07da0fa45e140c986c20eac112822706663abc71e8c6118122aac6554079888e31f43c480791d5a11ac64e40c187ea1332055cb9b0afa1bcc732835d0a1d028600d800301561bcc2be8b9b07d202841fe40ab8036012400185830d52133c2b2887101560fec060843d07ea37c41b083ab02b20cdc316832d153502ae267857d019237c40958497015504ae134827f0bd23c92064c611016609a2060c61101661532055c151015501467ea84088037006c0018f4d00a101d62c3886080a301d4001801b1dde03041fa805081833a5c5d140979ae63fc203ac01b00a210f42be844704ae133c1fa850504aa31246528e45191101be3488e0a80a3169400dc01b09760144031801b0006132c1fe405180c6006c15f82d68037000c7958131003601d4037807118e204ac0608d8500a216b4061859d0bee18ca037c13100ea01bc2c580a90c3901be09880750036000c2c182950536162c30284a3012e1aa4064806f1ee90326012857d18e2014423a869f1a55025e21e8ba306de17f203ac0750b1602a404b801b0262000c1fe83b508d203241a18d810c25032621e857d01920fd463a8dd3034505266c58889058901d600d85830b16052403a843b068617cc7eb40758b160fd4001801b07fa160c2c581490d520edc09883b90afa095403a860d1b0a3adc2f9869f15c90526001801b07fa0edc2c581310b060a5414d821d04361aa4233861506860524232847b0bed052600183fd07720edc3068fc10eb218f200dc13100360a340a480670181052600d830f00060e94098858302920d0c04b8c751b02135c234861509cd05266ce860a8037000c1d28131096606bc2c58583087a006c140828904aa01d40fc853b1b69006e001804904ae04c41d2839f0b1610f42be844707f60fdc15884f10b06133c28286151c0e006c18e8db50a9e11c42a48547078a052414c846f0576105c3ac900b117e1614789874d0bae1c642438485084e10cc39a870b0616191c325894b18a9109e61f8edd19010526233814909c90c3e00183a5026237d400583430b1504c625c85b903aa128c2fb4049800601247aa8130848b09f41318cd2843f158c21384e6826304c425d80490b4904c60018049080a0c3c1d08f4d048a100c1f683b5026205a42ee4131989204c40998c3518121ad40de821e861f0124001840307d20fb41ed8405048a12c465b8b9719120b3c2a0810517963024131830f0b0e25222a0cc49026204cc61a8c090d6a2f0c10f44b18006012420183ed07d210141228cb709623124259cba3035d12c60998c0905261924655443b9b6a150423d84cd087a262429d846504aa2b1a1b7c5bf0a150d9e30b85e70c890d662e58340818303046ef82c285d7179421d42458092000c35f84a70afa38146a58e7484530fa423041af87ea162a027c1bd0376013c23240498b06000c02481af04520d4c7d083eb05d610441b782a5048a3d843544245854a353c7bb82450b9e04da175c583000601240d7822906a63e8415286a90d1a15a47b08f770afa12cc17543539bae1cdc2f98561067108a6024822900061c6c0d742298006012425b81af0b0608a4129c1271f4a15f46e28fa1054a0fac1b386a90d1a043424d80450d3e152c25984111622094c0c484b084533e946e284b71f420a941f583671bae1cdc2f98f0d131213320ffc737049207fa022c2a5008906be00180490b06371411480f5958612ac16b8ac31a8203d415282c5055a0fac0eb80510f9e04dc32187370d5206bc7cd42298092000c6e283eb054a160c25b86a90c5e1a34086846106a60d6418b81370822190c09d8475045118be2c18003009212dc2c5843d03f60fac15286a9021a133c2be8631024e360c28786511a9618bc20844b7800200cc22ec61f0fa90d5e6e282a506ae11741a983591c1a12dc20846318afa375c39b86431f5238d4287462f9b062d2c28745078afa0d341b38651003619c422085068c5706541fa461981fa072a280c501058517de346861886c715f42858507043e0d8c2fb854516c118765d183f48c3315946ee4615887a14c46918e071be1184e267882a8b47170c76c43218b2e184a024c049060e0bd44ca40a186ba399470640498b46000c05083fd07da0ee41db85830d5201241908eb70d3e3b7a190cddf00de0fd2024c00301420ff42c186a90b460fa41a185a30976000c05083fd07d20fb41dc83b7064201a405484691b020b840d18048864312ec5f2860d1a12010c23285650641183621e857d03460b846c08075099e2e7c14d85050c0a119c78990168c1715f4056806d1c1a13347038d1c8b47000c05083fd0b060ee41db85a28b7f1354338458d899e054424b80ac809315942678fc109ca051434e8048892f01a40368f6c868710f428589891c0e3f6a163c21b0685066e163841f0c65009e0cd8026883b0a6c2df8294857f0f04000861f058a0a3c2d541f9853240846c240d5988a04cc60240a181aa000c2c183a5057e) (ReplayFast.packedGroup 6 0xbcc50d428d814604fa139c2ff13dd05760ae816b0045077e2b283d11e36077c0a780c709d21a746a04261873a3c02125c52b03e1092618282f3132508a6153811284230ed41d983a31ee5080e1be8272840308041018716834707542ad84c10946018c6ee41479b8a0a941f5810d1aba3f141708147065e12d424a40e996ee03a430f83730b6503a610d8d3709fa17ec07440c98c3e3d2201ec2a501ae08a41258249092a11d46a0401d91e2068c00e84c505660af200ec01d007a237a059c557128d00f617f88ce803b007446f8309108900767bd81a3003a130401e403f85e2211201ec0c9098a23941528149068600f407d8bd304c217ba01ec2a50586167c0a482610bde02cc108803d05220a3401f4343854a05242af83430d4a0ab405843438d3a2b7423a42618c8617e43e640d7854a0fbc270401d803a03262628260803b068c260855f003a190c65b8649195618447af80c8803b0a945a28d710c521a84346847501ae16ec00e43378f162af2130c26111a20c2441e426185e60bd441f41a391e223a413088f303460cdc7a9814f0aaa233c17488d307d637141b982fb118e3cac68888dd1f1e236219bc8cf091a22c20d1c8e90346131415ec8d3040b0bd442241a391e615542628097066e37141b981a3057a08147a98839029e0d0c45a86590ed622dc1838f2b11650d0e6e282a507d62ab471b83c311650af60fd88ae834723cc26283371b8a025c15283eb0c42372c2ed8839018e1c0c6a081a3057a0b0a19bc4c5012e0a941f588f3108a372c4588f5307fa0d0c19b86ef0ece3c8c18388d9155a231a1a1cf2b060e231a19bc1eb11ba2b4c47684c100c60f1471b8d5506990cce2a183bb06b10a8e0a1816084c3098447888df06120bfc4228f7b119d098613088df11d222c4479848d1b96233c42282f311a60a941828107118d098613088f111be0c244228f4f05e6234a130c8e904c223cc46f88b105fe188446785db05e60c1406388d31ab6231a130c8df116223cc130844b0101065e1558022825f06740978196812b0254151431d863a073a198c3931d350cb681189d6863b18947ac42bd86aa0af216ac2ab05a90c6617f8880861f0bfc4ac42bb92b20b944af428187760cfa0fbc2fb12a1069e0fb81a7027d09ee08d8e21156505de3f18a56824f16440bb406f8bb201bc0fd812704f5068e6e282a5049e107c6a08543075618cc14086170821049e28f8127061e049c2b9851f0a9e01bc46f87311fc61d343aa81050dc61d9c39181a305fe23cc467820f054a237429388d9057622c40758d37060a231a15dc947060a031c69b88c6824f147c0938003108a0a8618088ce824f15cc2a787310e9a1b8c38c82a1119e01f44a6862511e622c40008d5d018e049a150c06f054a15cc398874d0ece1b8c1f5854f0b060aec458828311e60a6c46e83e50d6e161c0bc81051bae0c6426a831d0c9a1944150810c863b15f42878443095e08242fb43198e6e375c2f982a507d6168423a80c706b623645738dc4861f000c46f884505fa233a185c39f1d390b561f78dbc85a7044408b8022857f0bfc48442a18a6e0a820f3c2ff120d05ce1d78c910b4e0e1c1c8407582e61a341f583fd03ce3e6c08b807505b90aee1f584031ed61aa20f3c1e71ba60362157cb4f15ce187c316800115d62be406881170fc10a6e08f820e84ff188412c41fd8b063cc2093c48b08e217da037c5d9055e0c04157829b04fe01bc09381fd11150abe14d827f0006147c464429b824e01bc13f82f5053622b40fec48d00fa15bc2b9856b03fa147c41b429b80062202067c0cf11e909fe261900284f7147c45e42798a3a147c45c41a19966191c65b40758942006a037d0030986000c2a7812700ea01bc28f842280df133c6f883f50aca1a340ea83ed033206842fb806f08f60abc08583c5084a09e47ea833109c909e62b282d484eb1e9c13a427387ca09ea136c55508b100ee01d8df884d3059418c40959ffe0252092c3d1024909861f085d484ab000c2034253854a1f72128c12d096d093e6e282a507d62d6428041f98afa2b920dbc57d10c906be1f0877281eb0dec07a41a38c423e72003c6df000d049e09381318a3e234a095c2e51225049e179842081eb0f2c75c40df8fca2ad41da8199033e03647d183bc8193040c23c40ad8c4227c2055cd19076a14b43ac4095a002282201fc297053600fc056401b83a62e7a001c003003602547aa409f87d60a940f290090b522fca04ac0030036025438d809f0006006c04a8fa1054a160c2be84730d522b0c1a9868d0ad23d84093858f036d027e04a801b0006160c6e286a909363e9404f80451ff2094a04fc00300360fac1528dd70e6e2fcc3218f0d099e079204ac00300360fac1528583012a3714354868d15ce187c0008e370df10256001801b054a160c0fd84b90d1a371404a83991ec2025c2be8356812b371407a8095012f000422e8b58812b1a341f582a50a0e0f1203ccd73012e402203ac51f108901262f5850480370124001807902d23f1c04a8bf100362e6c04f85a5191201d41328caa813f006c0248870812b01e400d80490006160c2be8169013e3f1c354868d0aca09cc45288710b160fd403a8195012a093c13681b91d56184a04fcb9b07d202aa04ac3fb07360e842ca854d012a027c0de80df1311))) (q (ReplayFast.packedGroup 6 0x58c2c182bd03820dac356836b0cee2ba20b1c31f02aa01f42c182a302c60dac33b80971a59058e03e832704a901f614d832b066e144c28f806f02c6239c46588eb0ae601f219bc25d1e7e0af6195851f00de0af447640dd8556044423b80dd01890cae25f82a2856f05c420342a385463c1c25d88e08547160c15186a91e7e0adc20383278a2a0af2163c3370f161ddc3ad4245848a358a15ec4f10ce6375400c4197832e2fca151cb730d5907761ea855303b90a6e18f81fb02a905d6267817482ab144c0aa829b0b060fe41d084050d520e8415e429b82aa0a6c2c182a2853701bc2c1829b00de0ade23981591ff217da157c09906a50a8e1d6901085371aa47834279897609e2142c51d124d09fe001884f1136123443b423982de2602112c51d1491058e28f88ba82ab038c1638a9502aa058c17985731256097452a83d9204612fc526416381c605541638a9504ba0bcc2c186b30ae624c4783851d0986292413f8a4682ab03cc07182f312d9038e4fa813101c60e8415b855101e6257c2b9823902de05547508d4507660f6c19d833f031a089432b8ecd02c6071475b81790c3e1bb40f84155874205bc6a283b302aa347a11cc24701e604c415b895f0ae615440b4823910e624141ec85130a3a101c4db832513723ed43af423992be15cc11c848d0a2614742038fb7110e0c94442423982d2257c2b9807d1232144c2038325122d05fe289840682c3016c15181dc81c703cc09882b702d20c9c4af85730aa2144c28e829b055e0f841e686c503e207cc8118179020a05bc7458161072e3a6c14281c7044a282c04680e282c306a40b08239099228320b0c05b079a24644fc87fd203e05fc38f86e302c108e6267816f064a393c4fb865704710abe48a8a0107b212ec8118a02853715cc14d83cd05fe408c4dd89b7064a26e214dc29b055e0c9450043278a260b1e12a8094856f04c450e83ad16ea0632157c51314090a6e501891504e7073c4da419d85fe2412079c0f3033a09cc50489910d760632139c0f3026108162cf8eb081e703cc3f18205033a289a079c20505ea223a008c58101e600446f54259820605bc1d182c68497154412c85850c3e1d3415b8b6e840b0674102824b0fc63c0c127c51314ad092e102819d1b360bd444e4205840a067428f87e311bd081628f8204849312ec4f0419d85e606744fa42199ed23d1c0a5815b0a6608620cec24905e604c40878f03031b19cc00c89ff0cd6285a087c3f106223ef41cb818d0fa60674087424984920bcc446424985e63ff4123c51304a908de1fb820f8a2611b20d8c4730976018c00d41738ac60d7a05ec6a903d902ce62e81b117d901d625f80b300ea1a340b980bd054a37141f582ae817b02cc081807502e602cc386839f041e0c4c05e420f873e3dcc1da8d10817b056433180bd1ede034418a808f08ea091c7c241c18d1a083c69681170411049e124812682e71ac408180b2824f281c17789a0816728dc059807502e63dac11b894304e607041f582a514de29142ab830d024e10e211bc1c1053601d20e0ca3701660704139807502e63dac50d894314de29146f185570fc60c344a183d112f62abc0bd86e11a26092c6f041c182e6286c7958376824f02cc55786e50e22054c1e881a900ea1a34193832b041a195c161856501ce049c68b4173838202cc0d4853d00ea02cc0d4820f0222045c358820902e6035c06884db0045084608f813b05b9070652d807504222bf47b581c10165084652d8211046e3efc4bd423786ba250c0598a37046e155c537423795c20f7c28d8a1484230f84059835d038329bc51b81c1128502ce25f8361003a01d4059824f1f420e846a28a1b080a084411b424f80ea093c07380db0aca0dbc352836308ca133c2be900909be1104789436f80ea159407380db03da1a741b18465099e345c0f280fc849f01d4127836f1d6e35041d2870c86ef0bbc4d9424f849e0e8450d8405017a08da1b7c36300ea2d640f6869f0d3a130c2678f410bed0d8e53a84c30a2e299a1b0c01d06c23a8452d4361897e0fdc059435d9ed601d20aac0a31b290406806810101fa05521acc1110cc10d5e18b815f1d810d361728a1a865f130c30842bd96fa0ff2139c37706ad01d603a87e304e501d603a89ee846f26cc11b8a4480eb01d41a682731f4a0af203ac9ef12f609cc1a68075155a0af203ac32f04e60d3425f8074851b189c1df86ef0cf60a3203aca6f146e23c4522817b1f2a2a1453a8075128625342ab86e504be1c4433d812486af0e24510434d85d2286a197c2731e560af617d89b284e709cc52d428d8e1e049213ac673085e29120e0c55715c1044e08980990519043e08780a302ba0702059c0b314dd03a615280e8843303ac08a8219031609d208cc1190045058e06d80d108ca02340e441138fca2ad41da81850316058c0688112851b2ad408e8185031609ee068813e8167296c00e832f069a29dc15e82a5016625ec074cab308260fcc08d8185031609ec068828c81670f3456887710e461dbc36183e106aa0d0c522829f128602cc29380c701d228da1aac30513650d0e1208ef304a60e741a14353811a008a1a6c32f13c639b2197c01d04e60af47b589430aae0cba1a1c11702222b1c011432f9ed6250c14d811f148a3c841be8709060a031c14689b2857b) (q (ReplayFast.packedGroup 6 0x3408f814102873be4483414185ca2472003c01f001a001c0a081570aa6050c0ba895510ee27444e0857302b905d600f80070282055c0ba896c81a70034069895510ee27444e085730b321432069c0d30ae63edc0e7889881a7154c06988590e821bac7d94143828227640ab8141000e050c0bac5731f6e22720a1c1570282007c003885915963edc4b585710d1a050a0abc931028305040ab840b003e0bf44ac40878ae6021a0abc0070631050648982fd0281050e19c846c8283001c4284057801a271a003c14100ae001c0a189d90ae6073c5294143800e160c0ab86af1e0e295c264814282af1a3419c824e828714445254141800e24c2090c19303c9015e00f800712d900be0ec8056800f04840d484bf005e154c17f800705fe0f842b9851d0986276c28c8730800f15cc00689c30e623f8c3a5874d1a261b8c0038d0a805f15cc00682ff121a241c01787308243007c18740b9803e23f202dc5530a9e24f2017c74b0eaa344c3918d0b0a4e0c14090400780b600340f387e71a1a251c017814302ae02e4003412b92aa0ba44ad40d392aa259c069831c824305e4095812104c20afa090c2ff11fd015e2b1854b08ee05ca00fc01f00ae04844c884068243015c00f846d099e063c0f2800d1f76048407e8fbf038607140a0809d074d058e26784350bed05862a9800d1102279c4e3815d84ce16120acc00d02b228bc0e789c682b3154c7db858504ce279a043c8a7039e220202bc169010e15c400f86bb00ad05562698e4e803f3c0c00f85131502290200fc0871e0605dc1ee8087097e003400f837502aa3c0c4f5889f14d5021e1a284f1010d05560b48f031281007e079801f146504ae095819c81ff05bc4fd40cf8d523d32006c31f001a055202bc0cf1399003602b82ff0019032e17e8860801b003403e81fb1f4225b202bc00d02b900de3718160801b01f40b4800d006e015c0658b75072e0bfc07f830511fd03fe11b8fdf07c215cc18f807d02de06a459c865701fe1a5c0b181830ec903fe28989e88197015c17f8057063e01f40b480ff1fbe0f8401b800d035208dc065820f1a16058c0ac8513121d05661f0857302c207a202bc07d02d23e842b9815916ea17042c2807d1f4205645ba89d90e9a1d9c02b4159806e01f40b48fa10ae6087c0ac855301fe05d20acc513125503fe2c180ff00f900de006807d02d23e841d68239006e0bfc0ac418382c221b20b1c07d02de1b8c375871f0ee23fcc4c7837303dd056611b81590eaa1c8c182816281970c144c6403780fa05a47d083ad0ae605bc01b818307ae10dc3b2876f0d860c7c03e8fa10b8215cc68981a92046064406581f102c3344c34581d103e608040b04191850a12ec4944183925e073c5288e5b044900de2b9890b13ae0f64196851d0381003603e800d02d23e840b785830746028c01b80ff0322060c17f83e1041e342c0bc81c683230e8c18882411de60644110802302220aac3ee41838b8215cc10f81758b0a1d340ba8767086e29540c18a38843f144c4e940ff9f422dca01bc07d001a028c1d1816902de0eb401b81c702f203fc1f08d0b05fe083e689871d1fbe07a448884f5139503fe03e8fa102d20eb40ba857301fd07064e78e5b13a105d62b9874b0e9a344c3b38d0b03e20f9451c89230e8a27220acc5730b09032e1f28a3a801b01f40b4807d019615cc2c1800d02b20fdc33b8175067205fa0bac93b0b09056600680cb0ae605d407fc5c10b09003603e800d074605bc3a58d1301fe342c0bc81c481ff1d343b380cb01fe015e0ba805681ff05d44ec40cb8cc601f40b7800d074637cc4028b3505020ecc18a83130446032a067c8951f6e2492065c13b026e0b7a056c3dd12c501ae05689e680af10dc52e403787de09042e9400d80fa015c006868d006e05bc0ac86631e762e341a083b3062613ac5d78041026d00de1888397019d003654a800d00ae01f428984071d9a00dc28e81c1114100de03e816f00d60034289840701960e8459c865703f6087c01b85731f8e03fa065c5af04fe396c44c403780fa217c423848d0a3a2174192885a801b2a5403e816f00d6015c10f80370ae6032c1d0800d1672195c10781c11f6e1732107c55101ff35a480740cb80fa160c33b817f1d9a0ce40e086ad01fe032c1424037843e01f40b7806b00ae07ec10783a1001a2ce432b851d038200da107c07d0b06083c47b896b0cee123419c8966843f01ac02b8175043d08de2a885531221087e03e85130a3a101c4e78ecd0383081c72684bb01fd05d67d0807c82bb07ec4ac40cf82ba3652035ca9507ee015c03e8583019e08dc0b784cf038205d42b18325043e3fb4057819300da01ac0e288270d5a21c4741807a8383070442482f7109507067fd886f10c6123443540cf83820fdc2c181fb0cee01f41078339019d07be32b8b38819f03fc06786ad18690706205830305fa23fa067c0cf11f6255a02bc07d03820eb454a81c100fa0a6c1d08373054615cc0b781c302f20af402b827f0b5e0c9444c40578b8201f40b781c302f2160c33b83390d5a03fc02b810503dd0af67ef81ae854701f40fd829b0742214a0e0c07d05360e84107415d862206440e0815c8537347c03e41c183b20b520cbcab303160614209811b07e60264051819682c726144c184f511fd01f603e831f02aa) (ReplayFast.packedGroup 6 0x5d600189a082e3000c4d84165800624b20b0c00312650576001891e82b7000c4d94157800624020a6c0031351052e00189a48273000c50841358006246a098c003140d046e0018978821b000c5324109800629ba080c00314ed03ce0018a5e81e3000c4ef40e98642354202ac253095a3d7a009c01308f60152071c41d0c21037e2be8e7481af000c13a40b7800625ea042c029003d014e2f381568053000c06b8029098a01d4518893f14e60e1469d87650ee21c4c3918da705ca25d450a8413156628fc01e87468053000c262807501ae0ac409686ad01be07ac037838501c60b2c2098ab3023616d40cb803d0ce606140c58c5b027e14e42978c2b19ca039402982f70376318c28b8029010a1b1c36b8109016e0402071c0030699037e001807500de250c0018a6d1a9229da06bc003017a038c00180d7098a037c17989ef01d2286a06fc003070a037c076c0031285038e2628a7681bf34ec3b887231b4e25ea06bc003098a28da01bc3e10ab20f2c6d381af006e1c7205ec003098a01d205cc00314cd02ae00180bc813f000c1c04021839a1aa401082e0810f000c522407d800627ba037c003146d017e001827680b7000c56a40219aba15b40e98020807f000c455403d800639ca00fc00314b500460018a1a800f07b4001c003007e01f2001c003007e147c46c4003807e400c25d80030a3e016a001c51f02d2000c45e81fb000d000e00881d3000604b404340038ae605a403e88d911d2000c20688f2800705a4008812d0006101c474854f0ae616143a58d1315a6237400382a1003e0c2446f401f87de074c152846101ae1a3401e81ff082204ec09b80f1083d0046086857a800f0044098801100be01bc48e85530b0203cc0ea8007003e095444685710b0a1d34371850d06b6284c06384bb0172018c50e86dd04960c2421481f5141101be0378130810f05c40bf40118a3e00fc008805f03aa144c0b888ec807f001c00f82468023017c0798011007e016e02d809f000622c4474884502c2057201fc09f048e001a008c05f01e605a40558011007e021c07680df11d9004600888de8157027c001817e80bf04342898255000e02ac02f82788157000c4bb851f0156017c4b988bd01c604d44be8dcb02d223f209ac00704b20c1c4a840e38a3e25844b988bd0e621d3437181690a1a23f2055c86100bf038c02f80ab0ae6144c12a8a17137e3edc0d8891c81c7017c05587210aa6144c12a800701c6074c15b40e38a3e22c202fc0ab0976017a055c0ab05ea038c28f85731426234c398874d0dc614340b4891c8157000c28988a880df02ac003400380de000c00340ad87c202b2055c13502b609a40558013092904d60a581390766078c0a68d0e815716040b2815b04d204d405541618ae223b20acc68d0aca06da08cc2f506020c1c4bf4087863e1f8c278801f010d043625f809f803e147c037851311d9021e2c18a810d620ea411e8dd51ae901e60e281c9011a03f200fc4c3003d00de01b871e803f007c2a980070b06147403c82a501d2021c7508f551f420fac7d28f310c2225c451585ab0ae61614086874d09a21b8c0ef4087800e01e4074851d003e292c4b883e1010e0d0c171837d1479021e18289a680f3147400f8553010e3a845078a3d07c61f8c4b8851314c615f426780790b0e1adc4a581791c0e1422043c51d14960bcc507401f800e007c02bc7ad01d6078c0a5813f02b604ac08c401f80ae007c2c1808705de1aa47a68902810f247402b81fd003d015e043805702c2153c003801f1ed63a8449286b702f205d41d280a30391015e003801f00ae0a9410581591f4a3a847b5893d124a153c54286b7128205e4267809e82eb001c7b5891d05de240a0b0c007097e3dac49e4159800e3e847b58920810f001c7b5811311f9015e7b587e311f9007e0b48931003e021c02b83cf1289015e02b80070ae60f1c152820b127a1cc43428754810f021c47e401f803e05840ac85730e621d343b38aa51289058612e892082b312fc49e401f800e007c47e4087800e08640748086805f00bc0b9415787de39da01ec1d30079043e209810e81af075c06b414181c627ca095c0db0451034e32f823e81731a3419e40879262015e179891c803f03a40794007800e05a402b801f010e25642b980b8810f130c003851d13c1015e02b80070491015e289844700c6001c19c89ea800f04ac00380d300ae15cc0ac808680af05a40958056800f12ec003412b8986001e0698573000e04ac28e8fb7114504ae003816900af0c0442840078256028c00383a501a605a41fe8dc507b6015c174891c801b1894006412b85f614744d340d3800e007c0698fa505d2257a069c01f03ed032e43f8cb08173058448940578ae6072c0e4814f02f236cc0ee400782d2001a006c62314e1001e003801f001a015c05c80d3023e04ac2b9810501960f9c2a98586819709cc50140b9801a2764180800d097e227202bc931001b0bfc05c80cb0ae6001c08283e103e6344c38e840b00ae003477c88748197007c4ac801f0196015e00381410ae604141f081f31a261c7408f81571df2015a0abc3e105ca3be40714143830e0d5a0a0c007023e007c15d40b9800e04140068141017215cc1f081f31a261c740a183c905fa1fb41c2884c8283001c05c8573020a0f840f98d130e3a)))) (q (q (ReplayFast.packedGroup 6 0x21a014c02911460c245254029806e29a4525816b010e2dd40144037949602e4531816b126e021c7b1897107c21a4c6a48167006e28ac4d38373066a03320bac4bd14c105ae531816902c9059e043838d14d2298c01b897101723d8c0b2c51b11c9058604888a2806f0f341f0817d0aea23940b489371a9200da0abc15707160e1c0e2415782ea0e0c0c240cd85fe2782064cf51010d02c6812842c810f19cc00c8a630cd628f202fc1cb1a5207c2027c169004e3a84002404583f6060a019c04f03d9001606b80ed016e021c01f82f5002200fc02f806f150a077c1e881fd0402016c0e68157006600142fb82d708e2042402280cd0aae03243af4033807e016c10083d1150a077c2b281571bae190432180b10d4a34f430f810904a203342ab875f0bee00cc3734157807e052e180807c806308240184149807a040207ac05d0dfe047206bc0f501ad04966af8124828b05ec04341418b2e1e1203dc4c51e7e01ea09bc55f00e904d61028df682630fbc7be412980960d4208ec5df1cc5012e279804b1f99045e2608062822b156c6ee410b803e0f7c00840f5821604a407a82f50021042e07a857f1bd6016a07ac009007d00f603a803e801300243f181fb01c900260fd81170fc612fc09a8009007a007c01480f5003900f600484bf022e04d449c87e303f6009c00e80f5039e07140b2828307a6054c3b786c303c21f9455a80c7023a04ac1da810b027e0b0c75a809b1dc50026004812b023a1f9455a83b50332067c0858bb304f500263f1811703f612fc09a801f0012031c01e81310bb500263f184bf03f62ad403a800900d2086c093406985920ccc161400980ea0514034800902d60692034c115018a04fc0348022826b04d40758f69023a04ac55a84c3027e042c04d84ee826b3d1c29780eb1ed22a0408e81a681eb00f407a813185e6013a07ac559079a1a6433c81310ee2053c39182f301ea0c140f48183072a17c2098c67902a60bcc0a0411780ea040206dc66b133d02ce05981b5035a2fba062c2a701b6031423e819a821b15dc1d841038d4e040a02bc057060a0bec0c740e581ca063c17981ee81ff074417981ec81cb0ba417f8130812f0bbc174817e8123131405c406b832201d40cb40478312057c7d3404383fa00fa019c73b176d0036006806a800b0fac0eb810d0066024409b80010c3e0f040eb81d500121edc07f8005095a010c02387d509523e6425e8ded012e2a0c782819c812300cc08681d703aa0b4c08b8091000a3cac02180e51bda025c00e403383ae00cc1698117000a010c023872a812f2bdc54181ab161500ce1f583fd03ae00cc04b845f16b100ce000861f03a600cc09a800900e2019c803822b17ae052209ac10d0782075c29f854503b207541f58023095212b416d8a8d0ffe143c00c8b2d161613e420340338002187c0eb81d9072600cc011800501fe1f5425e8134806707540eb810d1bda000430f83c103a60fac0388067200e0b6c541814b1f3e00cc000861f0a9214dc43d849d130e106c431862310dd052e0a582631641052e0ea818b02f216f40bb41358c2207fc598410d9b8a0e9408686110b5504361f583fd023e0e941d080010c3e075c0ec82070782074c07f802300e201cc0868135058a37a40a4c033045d04d61d283a103ae0764103855c821b2f5c772841b1532099454440ff8002187c004800509761f52050c0a1036103ce00f80e7070a01ba073c05f007d02861c7801e80f301d4359405782ea0bfc0bf4031878a201c01880e717bd00f61798134804f00f403c8057010a052c01380ff01422b2442b859b1f11028607f8057029601e401e8027097e01d40b382a5023e0524357813f018e02840ab810d02c21e4407940a18142056a0abca7d02ae09ba0b3c03d024d055e2cd860e81ff009c07f414b807a044e03a80a5014602ae359821880f3009c0958079004e04ac0c984650132186201ec02700ea36c2013c027007a01d4055829f010901ee03a80aa809f188409c403d8226009c03a816707460e5c1d086b3009e00f403d832f048901ee01e802707460e840b38397022601d402786b30256029415781bd0c223e3403d84d9044e0844093403d87420e5c1d18027025635b401e82af037a2bb45d58f8d023e17cc7ed403d82ce044c027832f00ea1acc01e867319fe09f461540d1898607fa027c18702ae05e40bb820302e9009e25f812b004e064c0ca81bd08ca062406884c3027e083c08f804f1b1608745cd8611058e15340a5404f80ea06240c980d1009e3d1416442198c2207fc6554027804e04ac0e18567088603f2107c443095209ea013c57d0256029404680a3055e392c26b8fa7004e4024284831b088219c20f5c4550e4a1d0c0f5400380062572093c003024d082e001835480eb000c03a401d80060072100c0030f3107fe001826a83fb000c6ff41f7800629b20fac0031f2907ce00189e283e3000c46641ef800626f20f6c003143107ae001852283d3000c4fe41e78006290a0efc00314e90776001896883a3000c52c41cf8006293a0e5c0031389071e0018a2c838b000c51241c1800628d20d8c00311e106be00188ee833b000c4714197800621f20c8c00313d9063e00189d48317000c4624187800626b20c2c0031331060e001899282ff000c4c541798006253a0bbc0031339) (q (ReplayFast.packedGroup 6 0x32740008c08806f011c01b404b9502039a023ca81013e00fa01bc0ed03ee00dc023809f007e009c080855900362b840374047897e039a01bc03703ee011c008805502b60c0c01f8027003a055c08080ed0ab22b84078404781da011c0ad8055019a07b2023c25700220a941f780e7023e04c41a782d9078608247874037820203b40fb810905e200fc01380a1010100860088037004201f417d8f1902b500867168fb102d20fac0488d5d05c20ff401083ab01c2034a01bc73d00223ec471681d3055a0a94048868d07d6030c055864f00b204ec4a98082805b0514016402f818e053c10d8068805b002405b401b803a12f40d84019826a00bc00d83a5006e00b409b8018805b00b426080e8805b0e9433984c71bb20c843d9812d174e00b40238ab9046500de09a802f074a1ecc20286a70096006433983210c9a3c4c2bb8de70ab6133c5a585e902de3fbc2738037052d012e09a802f003619a4028804b074a0352025c4c7009607642a281d702e60942028c2f50319012e2e2855b103e0db40d984a4805f04d4025810d005d012e025801b014a038a017c01b023204d40b4855b009604b406d857706da133c0c4806107fa0ed41db83b90a9600bc0284061826a012c06d881f0952133c1b6855b008206ec5f2806109ce174477f404b803604d40968119177e16ac023c673021a15dc2ad8f51099e011c2a384ab0302394a023c673099e3d440b4855b021a15dc2a5804b07660ed41fd804700a2026c2488eb480a3394c75b82c5017e03ec138404b8ce6133c2bb855b0a9604341908d4507fa379c7e6804b09e606ec0af848f1eda014421f812880370fac00d83fc826f19ec3408c8c81ab0064340867e80370e94020813507d6404c6a2801b0386156c0308535040a3c4c06a8577103e00bc25484a704a207e206ac3a501b501867e680da803706ec09b81bb074a010409a83eb202635140af816d01b615dc1b6832100c2379c59e801b01a904de1d28041026a195c06d857706da13cc7b683211dfe12a45f240db825a101c3398019060e036a09ac05b009e052a071c12d080d03661ce82411fa2038c2f485e704b5005e00b82dd002102ae34e8e868037156c2678f6d0036152a052c18d00320bb406d4099897e00fa046c169003901b623780d880830234260808d008206fc1d0806d021a15dc1cd809907fe0c846f38fcc8133133c036c08d098a05d42034041814a04d4055806d008202340de81bf097a10b404c8597098a101c3be83691cce3f6a036c041011a01b426280ae815702ac0528610815704d4052808d037a131406c8371003211b405584f702fe319a06cc0d9193e057464a4135814a184404681bf097a04d409b81bf011a029425e81350c22018c0d481bf09e2055404681bd0b1206da0aacaf7165207ac5984137993a05fc6554135808202c206cc16702fe324a055c4f718d50296260808c8133156c1a5408d81320e6c00f808d014a02ac01f408d81320e6c046803f003e02ae181815a811b056c03a809907360e5c0df808d0d5a04dc03a8cab026a063a046c099072e02341cd81bf0286021406c81e28133060c01f80ab0742013c052815b032202643088186813306fc275808d013202941268e1f17560fac2c98359085a0554157419182b602ac02783a11336060c01f8075040a2eac05281351b41063e27584cf1c9e29fa0c3c99b1b4102ae0c1803f014a01d40554183825a05a4002400188ae00020bfc455000105f6290800082f7106400041758a2e00020b5c4510001059e227800082c31134000415d889200020a9c4310001051e22d8000826f180c00041258bfe000205cc5650171047602e811c810f021c352411583a6051a081c3d3065103c60e3808102b901de1f2817b00ee14941464077824a19ec12f402f899e01dc26f8189005d03260768d2900dd030e15283eb0789026e2498d8c811f026c0478022816711ac05940b98cb62b72059c2910c21024603a80e6810f04dc2af80e6806f00946c5848f1b1900a6036849f022a111200dc0c306fd000601b8a4b0172000454881a3005100060b080b9016608c47cf86a7010e024400d865b00021a8c23a80290aee110440f8f6d0cda37d431e80b10c25000600082e713c100060598167010e006c49b80010192054c51540c981e202e400d893703b60acc5054001816600a405c8f9f0c3e1a342bb849100023632059c16701e2006c49b80b308a629a2059ca2b010f021c27680b90ab603c400d8937016636e40a780290662133c25e8fea8167032405c408781e202e400d8937010e053c6dc80b301931a9c53440b3819202e2043c08701723f3433284c50172156c26784e70aee02442c684bd003a10b46fa80b281e303c451580b902061bac3b880b9003624dc534828302e9059e04888e481e300a437587710172006c49b80f10d4e34ec53440f19ea202e2048c0b902ce006c75080910d4e01d40024091812205d43544091803624dc534848d01e2372c04840f1809e03c200dc0b9097a006a0b3cf510051006e00d80b881231314451401b8122059c5308a690aaa006c34a8f230cae00a41438a2a803735fc06380630eda1cec1368471003600a20b3c16701230be4353809082cf29a43108a6082cb192c65540cd872a0cd2048ca4b006f024418488a28053298c0b280291d42) (ReplayFast.packedGroup 6 0x1560138f54809701f401d80250c4632cc013c005007a1aa2012c15b0b86001401e80251aae18d430d8fab00950096002803d004a3cc40054025854a0014083803e8047001401f8023008e0a540128043004e0154160821d027e002c16983170bc10156002803d1bf6389c30d804b882a002a013c04300460d9c002803d0d5e00fc0258011009a009c050404d99c60b3c667404b80860392023c03b02b50116002803d007e204c154840e804700ec011829502b5008e0218005007e01e401185c90c12179c0d04023800a00fc2648005007a36c40228005007e01e401180e50142015c26180d90015011601d8005007e00f40218079021201145778170808b010c005805500220bcc00f4043800a00f46d84033800a00f40194041800a00f42db8e928077001401e86a900990086105800b00420bcc0084021800a00fc08f82530041002e00a800a8047001401e863903e63382005c0230212007c050800b001a0f3469c8aa48047001401f8027003e008617f807c802b001404c400d800a0522005c00d0013002406b4005800a04b402186b1060e3cac0ad4005825a010c35886a900160012007c1b908c5002e005804102d20452005c6a7025a002c34e80208017003c011812d002a002c35380910ada1a94022816900760b846ae813d0e0e019c0388047053201fc0ad40478d4e003c09680230ada1a940228091002a0b840b4800b027a011c20380730176022405c85290bd20da2023c0bb01ee0302022c12d004615b46ae84991609008e09686a70046008617a80208047010431686a70d1a0c1c17a81d30022056c0918dd701861cdc011831b0275008e1b2824300450106353814a807705a40d840178c56005c0ca8143099e3b546d4855b03ca127c03184fb03b2008c07e81511a7d005e020803b008a005c0898046802f01ec00b404781e639ba022c075002d0106020819500c6133c0f2857d038603f40ec847b09ba011a020c195099e3b540f2866d03920e6c35681630386076407e403b873a010201cc6110002354201bc3e515ad005e09a803e801b07d40fb81dc80130034004803f060e0bd4022400d9e56002402d803e80133efc0fd87e3021601d409780ed0012007c0808835009601ba004c7e3025e06c4087808480030034004840500b2181c00685c90b8e170c2e28257002e33bc6818cc900723bb437a86ff0002315c25484ad00c233dc680828b1d86335a000ccef04ae00040308cf70516335c2f28aa68003095c2538d01023a335c1458001184d005e00b800d00b2171430385c70b92020c01b8069181100de01b8017001a016404a85c50c0e171c2e4808304ae0a2c6448c7d00ba1e843c686f50dfe0854045834519f613cc33a4037801a172400b82570c8e00dc3808d670f42312c2568cca806f005c0068059012a12f430385c50b8e17240418647006e12b40438ccb0076168c0408c36806f00342e4860704ae314c62581610f422fac37a828b1b463134032808b006e316a00bc00d00b2025430385c50b8e172404185b104ae33cc6638323056a084c37a86470dfe33c400b84ad18a1025602180a100ea12fc01381f2802f33ac12b84c509e6101c0a98aa719a20a2c00b40838952129c041828b012a129c32380011851020e12b8ad9012a020c3238cd88107026c04f85df023a020c11d85030692316a04fcd0518b219f410a8d07068e140c639409b8e02359c3d08647199502563238cf0806f164c2cb8e171c2600da043ccf902c230a2041c5df023a3b5c61d40598c0e003400485c90b8e170c66d8ce100b20a2c608816119ba129c3238ce280b3191c67184a7095a0162006c083001a00242e185c5012a0fa40434095810600241fe40878642032a041c00d0012171c2e185c50d62032c2798140801b170c2e2800d170a1aa2006c0090b92170c04186ab1eba020c25e800c8107170c2e282348103120c15c89e680b333746678cc50f1a313a00bc01702d6000467540179846057460c40098b860a4c0418087001204cc6004009810e020c02c82890b86129c00482d1059a3352004c05909520a2425382dd0102181c04a8009002e0e940be801a812b025425e84c5110d025601f84bf0271021e040860700020164041808105120a4c2e4825717ea2fdc3d086f50dfe04742538c028107016404184a90c8e364a041c4a90b863102040c0590b8e170c64b8647094e326202cc0810b8e016464940818b8e020402c829317f50206303816a80b3181c0008289052617242e1859704ae02046058c0d183a01643d040818c0e057202cc6f50dfe191c60f84ad17d2085455383450bc6352c610403780ca0baa00bc60708fe13342548289094e181c004847f0b8e171401b801705ba168c04a403782d205f400e401781f613cc6974009898a181c00b839f072a17142e18087063e05ec144829306e617242e385b104ae1acc0048cc900c2335c10b84a9094e1bd462b80f51a010026004847f0902120c31081f30b4603ac04080ec802f00dc26284a90512129c00b4037817a11fc02c8621098a00da040ca5d015a1c2201bc00903e6070408d85a301d6009c076801d00ee079c1cc803714b9016614985c70b86181c02c40358aee35b401a87da80d305846524061984e33dc0b08cee80b3016460e815d182d0166000816b19d101460b38bfc808f))) (q (q (ReplayFast.packedGroup 5 0xa005c5890005002625e8002800f045c0014005898a000e00e8025000e001401f84890012001401f8079001203b400a800b000e000c002803d02ca03fc09385db005e19e2004c005007a00246c78f3f00860fec0068005002e00fa004c011001600240ad40118022001c0018005007e086c215839f1726023a008c007000a04ac01f400b800e001401f803d0016037408880c4801701540038005007e0a9400583ef026219dc0184007800a001c01e807d0c460402003c0110006001401f803d0d52005431c801d19fa001c18580d0803b007400f401180fa0ba4008401d87ee0082006c005001a00fc6b2808c801b006c002803d001a4044006804f00fa01bc006801d07d6001401f807b00460bec6a38176804703b40068003000a00fc18683790046156431186590206083401380a3074a0a72013c2fb02b5008e00680ed0046000c002803f007a0bec0b880451f5d008e0068005007e01ec0278003007a008c0b8822d13361532011c00d1f4a00760068005007a033c008804f012d0036005801f05fe01f4006820a802f00b46374003800617b401580018c22000430440038006008c00b8043016602d477b84ea802f007401185c90016005c6d58f57024d008e00e8023000a00f435780f902b5008e0118005007a0fa46c74025804e001a011c01700160074002803f007a363c1da8f5b058603bc020401d8006001401f80a701460a4c000803d0c12179c35480250046004402684050141005e0018017003a0a4c012c005007a1aa4202800a803b2f240014017800a00f4354801d002e008e0018005007e000414980a70c1200e40294017802e015a00ec0e5002f13b4003400d801a03b4002803f019a005c042400985de0042001c03b0046000c0048025000a00fc6b283a5003a05f4015c005098600fa012c005007e359401e8171029a01043108a95000a00f40b881851db62a3a004c0030076008c0128033009e03b40048005007e01141ec804702f218440c58d29030a3cfc0bb804b0eca1dbc68986c3006e1d8c082802a8097001401f8ad109920532023c0030076008c0128033073e03b402280c9009e006a022c005007a0112019c0ed00660042022c1710012001401e811b07320e7c1d281e7038201dc0d740338066025c174839f074a017a019c005007a01ac17481ec800700940728025000a00f407f8023004a0dcc019861f008a03b400f8009000616ca022c5c3000a00fc07580451dee078a019c059000a00fc25f804719660bcc019404795de073a012c0230076001401f8025008e0a3c0258f5b1f25012e002803d009601ac02a82ff14b901660028079007d) (ReplayFast.packedGroup 3 0x6ec01540138392064c00380150022133c00f8618801f003c5ff816b193d003e0a380508013007400780a9013a002401184e30372004a010c01508ca13fc00fc1d91ce10076007801d0152024c00a84cf004e06e407e806309be07642fa8024803b133c01381b90acd003e00e8015000a0044267849702a2009c00780ae803b005400284971d65004e00e801f099e0054090898901fa018c0098020800300540008039009100ae267802680533afc00f85f51e25000e01a8002804f3a3c00140258052000a011c0b1000500860948002803f13cc001401d9f9a000a00bc579000500562bb80028023156c001400d8982)) (q (ReplayFast.packedGroup 2 0x3a000c017195614c40004005801a004c0ba800508d90066006817c802b005475f40118022054200ac011094a037a009c01b000700140018407001a05d2001c003001a002626780008007002400c800500260e841d280151d560e6c4388601099e000c578401980260e6c00c401580260e6c03680290026) (ReplayFast.packedGroup 1 0xc80050036000c00681250002002c35580091662003400384cf02b2005425280210022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23389 : (runProg 6 (evenMask 217) (s23389,get4 s23389 0) p23389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h63 h64 h80 h88 h94 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4418 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5532,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z6788 u16 16) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z162,(R (R Z4812 u63 63) u127 127),Z162,Z162⟩,⟨Z1017,Z5966,Z1017,Z1017⟩,⟨Z1941,(R (R Z7414 u16 16) u80 80),Z1941,Z1941⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z298,Z5083,Z298,Z298⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6198,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2232,(R Z7845 u64 64),Z2232,Z2232⟩,Z3500⟩,⟨⟨Z525,Z5314,Z525,Z525⟩,⟨(R u60 Z1423 60),Z6498,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R u103 Z2423 103) 109),Z3996⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4600,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,Z5593,Z923,Z923⟩,⟨(R u106 Z1749 106),Z6854,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u56 Z2748 56)⟩,⟨⟨Z183,Z4866,Z183,Z183⟩,⟨(R u29 Z1044 29),Z6016,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z7456 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u103 Z341 103),(R (R Z5126 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,(R (R Z6298 u16 16) u80 80),Z1321,Z1321⟩,(R u60 (R u44 Z2262 44) 60),Z3618⟩,⟨⟨Z557,Z5368,Z557,Z557⟩,⟨Z1451,Z6552,Z1451,Z1451⟩,(R u113 Z2513 113),Z4084⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,(R (R Z5697 u63 63) u127 127),Z967,Z967⟩,⟨(R u103 Z1808 103),(R (R Z7077 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z232 65),Z4941,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z6066,Z1140,Z1140⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7495,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z3328⟩,⟨⟨Z406,(R (R Z5182 u63 63) u127 127),Z406,Z406⟩,⟨(R Z1358 u94 94),(R (R Z6342 u16 16) u80 80),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2322 109),Z3679⟩,⟨⟨(R Z612 u80 80),Z5432,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z6592,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2532 49),(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4783 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z994 24),(R (R Z5760 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u104 Z1850 104),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2990⟩,⟨⟨Z282,Z5015,Z282,Z282⟩,⟨(R Z1199 u88 88),Z6132,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2180 106),(R Z7726 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3451⟩,⟨⟨(R u106 Z492 106),(R (R Z5246 u63 63) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1396,(R Z6398 u64 64),Z1396,Z1396⟩,(R u109 Z2359 109),Z3866⟩,⟨⟨Z696,(R (R Z5472 u63 63) u127 127),Z696,Z696⟩,⟨(R u29 Z1556 29),Z6696,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2589 49),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4466 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5541 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z166,Z4820,Z166,Z166⟩,⟨Z1024,Z5978,Z1024,Z1024⟩,⟨(R Z1947 u40 40),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z321,Z5090,Z321,Z321⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z6231 u64 64),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R Z2238 u108 108),Z3517⟩,⟨⟨Z542,Z5321,Z542,Z542⟩,⟨(R u60 Z1429 60),Z6518,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u104 Z2475 104),Z4012⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4691 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,Z5611,Z928,Z928⟩,⟨(R u106 Z1756 106),(R Z6880 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2769⟩,⟨⟨Z187,(R (R Z4893 u63 63) u127 127),Z187,Z187⟩,⟨(R u93 Z1077 93),Z6024,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7477 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u103 Z346 103),Z5139,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1329,(R (R Z6310 u16 16) u80 80),Z1329,Z1329⟩,(R u45 Z2303 45),Z3633⟩,⟨⟨Z565,Z5385,Z565,Z565⟩,⟨(R Z1462 u124 124),Z6560,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2517 113),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,Z5715,Z979,Z979⟩,⟨(R u44 Z1820 44),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z256,Z4952,Z256,Z256⟩,⟨(R (R Z1147 u88 88) u94 94),Z6082,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 Z2069 104),(R Z7560 u64 64),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),Z5194,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6350,Z1369,Z1369⟩,(R u109 Z2326 109),Z3756⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5443,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6658,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2552 113),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4789,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,(R (R Z5788 u63 63) u127 127),Z998,Z998⟩,⟨(R u104 Z1857 104),(R (R Z7298 u16 16) u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2999⟩,⟨⟨Z286,(R (R Z5028 u63 63) u127 127),Z286,Z286⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6150,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u106 Z2185 106) u108 108),Z7736,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3456⟩,⟨⟨(R u106 Z498 106),Z5263,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1407,Z6412,Z1407,Z1407⟩,(R u109 Z2363 109),Z3875⟩,⟨⟨(R Z722 u94 94),Z5497,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1580 93),Z6739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2603 113),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4512 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z5554,Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6838 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z174,Z4838,Z174,Z174⟩,⟨Z1031,Z5990,Z1031,Z1031⟩,⟨(R u104 Z1953 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z329,Z5100,Z329,Z329⟩,⟨(R u93 Z1281 93),Z6242,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u44 Z2247 44),Z3566⟩,⟨⟨Z546,Z5330,Z546,Z546⟩,⟨(R u60 Z1433 60),Z6528,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2505 49),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4730 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z5638,Z933,Z933⟩,⟨Z1773,(R (R Z6941 u16 16) u80 80),Z1773,Z1773⟩,Z2780⟩,⟨⟨Z191,(R (R Z4920 u63 63) u127 127),Z191,Z191⟩,⟨Z1095,Z6034,Z1095,Z1095⟩,⟨(R u103 Z2016 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u24 Z356 24),(R (R Z5147 u63 63) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1343,(R (R Z6326 u16 16) u80 80),Z1343,Z1343⟩,(R u109 Z2314 109),Z3642⟩,⟨⟨(R u44 Z574 44),Z5410,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1483 29),(R Z6567 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2522,Z4128⟩⟩,⟨⟨⟨Z88,(R (R Z4767 u63 63) u127 127),Z88,Z88⟩,⟨Z985,Z5723,Z985,Z985⟩,⟨(R u44 Z1827 44),(R Z7136 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2934 113)⟩,⟨⟨Z265,Z4968,Z265,Z265⟩,⟨(R u24 Z1158 24),(R Z6098 u64 64),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7596 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3373⟩,⟨⟨Z460,(R (R Z5207 u63 63) u127 127),Z460,Z460⟩,⟨Z1383,Z6368,Z1383,Z1383⟩,(R u45 Z2332 45),Z3762⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5455,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R Z6672 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2556 113),Z4258⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4798 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),(R (R Z5816 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1871,Z7323,Z1871,Z1871⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z290,(R (R Z5050 u63 63) u127 127),Z290,Z290⟩,⟨(R u24 Z1209 24),Z6160,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2189,(R Z7765 u64 64),Z2189,Z2189⟩,Z3463⟩,⟨⟨(R u106 Z503 106),(R (R Z5276 u63 63) u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1411,Z6428,Z1411,Z1411⟩,(R u45 Z2383 45),Z3879⟩,⟨⟨(R Z747 u16 16),(R (R Z5508 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z6766,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2613 113),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4552 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z5579,Z908,Z908⟩,⟨Z1725,(R Z6847 u64 64),Z1725,Z1725⟩,(R u113 Z2713 113)⟩,⟨⟨Z178,Z4850,Z178,Z178⟩,⟨(R Z1038 u88 88),Z6006,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1966 104),(R (R Z7449 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u103 Z333 103),Z5106,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1293 93),Z6270,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u44 Z2251 44),Z3591⟩,⟨⟨Z551,Z5347,Z551,Z551⟩,⟨Z1444,Z6536,Z1444,Z1444⟩,(R u113 Z2509 113),Z4064⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4734,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z957,Z5661,Z957,Z957⟩,⟨Z1789,(R (R Z7053 u16 16) u80 80),Z1789,Z1789⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z195 1),Z4927,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z6050,Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R (R Z7486 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3319⟩,⟨⟨(R u104 Z383 104),Z5160,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1353,(R (R Z6334 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2318 109),Z3651⟩,⟨⟨Z593,Z5422,Z593,Z593⟩,⟨(R u93 Z1492 93),Z6584,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2528 49),Z4156⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z990 24),Z5745,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1834,(R Z7169 u64 64),Z1834,Z1834⟩,(R u60 Z2959 60)⟩,⟨⟨Z275,(R (R Z4990 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1195 u88 88),Z6114,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),(R Z7629 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3384⟩,⟨⟨(R Z485 u42 42),(R (R Z5221 u63 63) u127 127),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1391,Z6386,Z1391,Z1391⟩,(R u45 Z2339 45),Z3823⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5463 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z6680,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2578 49),Z4276⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4803,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1006 24),Z5875,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z294,Z5063,Z294,Z294⟩,⟨(R u24 Z1213 24),Z6178,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2209,(R Z7793 u64 64),Z2209,Z2209⟩,Z3491⟩,⟨⟨Z512,Z5305,Z512,Z512⟩,⟨(R u60 Z1417 60),Z6444,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u103 Z2410 103) 109),Z3986⟩,⟨⟨(R Z773 u80 80),Z5523,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2617 113),Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4420 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5533,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R Z6789 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u60 Z2648 60)⟩,⟨⟨Z163,Z4815,Z163,Z163⟩,⟨Z1018,(R (R Z5970 u16 16) u80 80),Z1018,Z1018⟩,⟨Z1943,(R (R Z7417 u16 16) u80 80),Z1943,Z1943⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z299,(R (R Z5087 u63 63) u127 127),Z299,Z299⟩,⟨(R u24 Z1218 24),Z6200,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2235,(R Z7847 u64 64),Z2235,Z2235⟩,Z3501⟩,⟨⟨Z531,Z5315,Z531,Z531⟩,⟨Z1425,Z6500,Z1425,Z1425⟩,Z2435,Z3998⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R Z5597 u63 63) u127 127),Z924,Z924⟩,⟨(R u106 Z1752 106),(R Z6855 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u56 Z2749 56)⟩,⟨⟨Z184,(R (R Z4867 u63 63) u127 127),Z184,Z184⟩,⟨Z1065,Z6018,Z1065,Z1065⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7459 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u103 Z342 103),Z5127,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,(R (R Z6300 u16 16) u80 80),Z1322,Z1322⟩,(R u44 (R Z2264 u42 42) 44),Z3619⟩,⟨⟨Z559,Z5376,Z559,Z559⟩,⟨Z1453,Z6554,Z1453,Z1453⟩,(R u113 Z2514 113),Z4088⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,Z5700,Z968,Z968⟩,⟨(R u103 Z1809 103),(R (R Z7078 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z233 65),Z4942,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z6068,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7516,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z3337⟩,⟨⟨(R u1 Z408 1),(R (R Z5186 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1359 u94 94),(R (R Z6344 u16 16) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2323 109),Z3726⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5434,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z6594,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2549 113),Z4198⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4784,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z995 24),(R (R Z5778 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 Z1851 104),(R Z7292 u64 64),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u106 Z2991 106)⟩,⟨⟨Z283,Z5016,Z283,Z283⟩,⟨(R u24 Z1202 24),Z6134,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2182 106),(R Z7729 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3452⟩,⟨⟨(R u106 Z495 106),Z5256,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1401,Z6406,Z1401,Z1401⟩,(R u109 (R u106 Z2360 106) 109),Z3868⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5476,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1564 29),(R Z6712 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2590 49),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4467 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5542,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6797,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z167,Z4824,Z167,Z167⟩,⟨Z1025,Z5980,Z1025,Z1025⟩,⟨(R Z1948 u40 40),(R (R Z7438 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z323 u39 39),Z5091,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1222 24),(R (R Z6234 u16 16) u80 80),(R u24 Z1222 24),(R u24 Z1222 24)⟩,(R Z2239 u108 108),Z3547⟩,⟨⟨Z543,Z5322,Z543,Z543⟩,⟨Z1430,Z6520,Z1430,Z1430⟩,(R (R Z2484 u80 80) u108 108),Z4016⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4692 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R (R Z5616 u63 63) u127 127),Z930,Z930⟩,⟨(R u106 Z1758 106),(R Z6883 u64 64),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2770⟩,⟨⟨Z188,(R (R Z4897 u63 63) u127 127),Z188,Z188⟩,⟨(R u93 Z1082 93),(R Z6026 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z347,Z5142,Z347,Z347⟩,⟨Z1330,(R (R Z6312 u16 16) u80 80),Z1330,Z1330⟩,(R u45 Z2304 45),Z3635⟩,⟨⟨Z567,(R (R Z5389 u63 63) u127 127),Z567,Z567⟩,⟨(R Z1463 u124 124),Z6562,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2518 113),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z5716 u63 63) u127 127),Z980,Z980⟩,⟨Z1821,(R Z7094 u64 64),Z1821,Z1821⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z261,Z4960,Z261,Z261⟩,⟨Z1148,Z6086,Z1148,Z1148⟩,⟨(R u104 Z2074 104),(R Z7563 u64 64),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3353⟩,⟨⟨(R u65 Z446 65),Z5197,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z6358,Z1370,Z1370⟩,(R u109 Z2328 109),Z3758⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5452,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6662,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2553 113),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4790,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R (R Z5806 u63 63) u127 127),Z999,Z999⟩,⟨Z1860,(R (R Z7301 u16 16) u80 80),Z1860,Z1860⟩,(R u60 Z3009 60)⟩,⟨⟨Z287,Z5045,Z287,Z287⟩,⟨(R u24 Z1206 24),Z6154,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7740 u64 64),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3458⟩,⟨⟨Z499,Z5266,Z499,Z499⟩,⟨Z1408,Z6414,Z1408,Z1408⟩,(R u109 Z2364 109),Z3876⟩,⟨⟨Z724,(R (R Z5498 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z6747 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2604 113),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4516,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,(R (R Z5558 u63 63) u127 127),Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6839,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z175,Z4847,Z175,Z175⟩,⟨Z1035,Z5992,Z1035,Z1035⟩,⟨(R u104 Z1954 104),(R (R Z7444 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3158⟩,⟨⟨(R u103 Z330 103),(R (R Z5101 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1286 93),Z6244,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 (R u44 Z2248 44) 60),Z3572⟩,⟨⟨Z547,Z5335,Z547,Z547⟩,⟨Z1440,(R Z6530 u64 64),Z1440,Z1440⟩,(R u113 Z2506 113),(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4731 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R (R Z5642 u63 63) u127 127),Z934,Z934⟩,⟨(R Z1786 u39 39),(R (R Z6944 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2781 u120 120)⟩,⟨⟨Z192,Z4921,Z192,Z192⟩,⟨(R u24 Z1107 24),(R (R Z6042 u16 16) u80 80),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2019 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u24 Z359 24),Z5152,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1347,(R (R Z6328 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2315 109),Z3644⟩,⟨⟨Z579,(R (R Z5411 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1489 93),Z6578,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2524 49),Z4130⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4768,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R (R Z5724 u63 63) u127 127),Z986,Z986⟩,⟨Z1828,(R Z7144 u64 64),Z1828,Z1828⟩,(R u113 Z2939 113)⟩,⟨⟨Z267,(R (R Z4978 u63 63) u127 127),Z267,Z267⟩,⟨Z1160,Z6102,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7622 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3375⟩,⟨⟨Z471,Z5208,Z471,Z471⟩,⟨Z1388,Z6378,Z1388,Z1388⟩,(R u45 Z2333 45),Z3763⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5458,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6674,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2557 113),Z4265⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,Z5855,Z1003,Z1003⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7394 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z291,(R (R Z5056 u63 63) u127 127),Z291,Z291⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6162,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2197 44),(R Z7767 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3467⟩,⟨⟨(R u106 Z504 106),(R (R Z5284 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,Z6430,Z1413,Z1413⟩,(R u45 Z2386 45),Z3881⟩,⟨⟨(R Z748 u16 16),Z5516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z6770,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2614 113),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4586 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,(R (R Z5580 u63 63) u127 127),Z920,Z920⟩,⟨Z1735,Z6850,Z1735,Z1735⟩,(R u113 Z2714 113)⟩,⟨⟨Z179,Z4857,Z179,Z179⟩,⟨(R Z1040 u88 88),Z6008,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1969,(R (R Z7451 u16 16) u80 80),Z1969,Z1969⟩,Z3183⟩,⟨⟨Z334,Z5110,Z334,Z334⟩,⟨(R u93 Z1299 93),Z6280,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u60 (R u44 Z2252 44) 60),Z3613⟩,⟨⟨Z554,Z5357,Z554,Z554⟩,⟨Z1445,Z6546,Z1445,Z1445⟩,(R u113 Z2510 113),Z4066⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5662 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1791 u39 39),(R Z7067 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2785⟩,⟨⟨(R u65 Z221 65),Z4931,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z6058,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3320⟩,⟨⟨(R u104 Z386 104),Z5163,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1354 u94 94),(R (R Z6336 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2319 109),Z3672⟩,⟨⟨Z594,Z5425,Z594,Z594⟩,⟨(R u93 Z1493 93),Z6586,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2529 49),Z4184⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z991,(R (R Z5746 u63 63) u127 127),Z991,Z991⟩,⟨(R u44 Z1838 44),(R Z7172 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u106 Z2978 106)⟩,⟨⟨Z276,Z4991,Z276,Z276⟩,⟨(R Z1196 u88 88),Z6118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2170 106),(R Z7696 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3385⟩,⟨⟨Z486,Z5224,Z486,Z486⟩,⟨Z1393,Z6388,Z1393,Z1393⟩,(R u109 (R u106 Z2356 106) 109),Z3830⟩,⟨⟨(R Z693 u16 16),Z5464,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z6690,Z1553,Z1553⟩,(R u49 Z2579 49),Z4278⟩⟩,⟨⟨⟨Z139,Z4804,Z139,Z139⟩,⟨(R u24 Z1007 24),Z5954,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z295,Z5064,Z295,Z295⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6192,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2229,(R Z7796 u64 64),Z2229,Z2229⟩,Z3495⟩,⟨⟨Z518,(R (R Z5306 u63 63) u127 127),Z518,Z518⟩,⟨Z1419,(R Z6448 u64 64),Z1419,Z1419⟩,(R u109 Z2412 109),Z3988⟩,⟨⟨(R Z774 u80 80),Z5526,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1639,(R (R Z6783 u16 16) u80 80),Z1639,Z1639⟩,Z2626,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4432,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R Z6790 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,Z2664⟩,⟨⟨Z164,Z4816,Z164,Z164⟩,⟨Z1019,(R (R Z5972 u16 16) u80 80),Z1019,Z1019⟩,⟨(R Z1945 u40 40),(R (R Z7419 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u60 Z3067 60)⟩,⟨⟨Z300,Z5088,Z300,Z300⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6210,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2236 u108 108),(R Z7850 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3505⟩,⟨⟨Z539,Z5316,Z539,Z539⟩,⟨(R u60 Z1426 60),Z6510,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z4000⟩⟩,⟨⟨⟨Z35,(R (R Z4619 u63 63) u127 127),Z35,Z35⟩,⟨Z926,Z5603,Z926,Z926⟩,⟨(R u106 Z1753 106),(R Z6873 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 Z2750 56)⟩,⟨⟨Z185,Z4874,Z185,Z185⟩,⟨(R u93 Z1070 93),Z6020,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u103 Z344 103),(R (R Z5137 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,(R (R Z6306 u16 16) u80 80),Z1327,Z1327⟩,(R u45 Z2297 45),Z3620⟩,⟨⟨Z560,Z5377,Z560,Z560⟩,⟨Z1456,Z6556,Z1456,Z1456⟩,(R u113 Z2515 113),Z4099⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R (R Z5701 u63 63) u127 127),Z969,Z969⟩,⟨Z1815,(R (R Z7079 u16 16) u80 80),Z1815,Z1815⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z244,Z4947,Z244,Z244⟩,⟨(R (R Z1143 u88 88) u94 94),Z6078,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z7521 u64 64),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,Z3339⟩,⟨⟨(R u65 Z434 65),(R (R Z5192 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R u109 Z2324 109),Z3733⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5438,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R u93 Z1499 93) u94 94),Z6596,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,(R u113 Z2550 113),Z4220⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4785,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z996 24),Z5781,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1854,(R (R Z7294 u16 16) u80 80),Z1854,Z1854⟩,(R u106 Z2992 106)⟩,⟨⟨Z284,(R (R Z5020 u63 63) u127 127),Z284,Z284⟩,⟨(R u24 Z1203 24),Z6136,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z7732 u64 64),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3454⟩,⟨⟨Z496,(R (R Z5257 u63 63) u127 127),Z496,Z496⟩,⟨Z1402,Z6408,Z1402,Z1402⟩,(R u109 (R u106 Z2361 106) 109),Z3873⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5479,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1565 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2591 49),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4468 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z5545,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6809,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2677 u120 120)⟩,⟨⟨Z172,(R (R Z4825 u63 63) u127 127),Z172,Z172⟩,⟨Z1029,Z5986,Z1029,Z1029⟩,⟨(R Z1950 u40 40),(R (R Z7441 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z325 u39 39),Z5093,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z6235 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2240 u108 108),Z3563⟩,⟨⟨Z544,Z5325,Z544,Z544⟩,⟨(R u60 Z1431 60),Z6522,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2490 49),Z4032⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4707 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,Z5620,Z931,Z931⟩,⟨Z1761,(R (R Z6886 u16 16) u80 80),Z1761,Z1761⟩,Z2778⟩,⟨⟨Z189,(R (R Z4903 u63 63) u127 127),Z189,Z189⟩,⟨(R u93 Z1083 93),(R Z6028 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7479 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z353,Z5143,Z353,Z353⟩,⟨Z1335,(R (R Z6314 u16 16) u80 80),Z1335,Z1335⟩,(R u45 Z2312 45),Z3639⟩,⟨⟨(R u44 Z569 44),Z5403,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1464 u124 124),Z6564,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2519 113),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4755,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,Z5719,Z983,Z983⟩,⟨Z1822,(R Z7106 u64 64),Z1822,Z1822⟩,(R u113 Z2921 113)⟩,⟨⟨Z262,Z4961,Z262,Z262⟩,⟨(R u24 Z1154 24),Z6090,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u104 Z2082 104) u120 120),Z7582,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3357⟩,⟨⟨Z455,Z5198,Z455,Z455⟩,⟨Z1380,Z6362,Z1380,Z1380⟩,Z2329,Z3759⟩,⟨⟨Z618,(R (R Z5453 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1504 29),Z6664,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2554 113),Z4254⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),Z5809,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 Z1863 104),(R (R Z7305 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3045⟩,⟨⟨Z288,(R (R Z5046 u63 63) u127 127),Z288,Z288⟩,⟨(R u24 Z1207 24),Z6156,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u106 Z2187 106),(R Z7758 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3460⟩,⟨⟨(R u106 Z500 106),(R (R Z5267 u63 63) u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1409,Z6416,Z1409,Z1409⟩,(R u109 Z2365 109),Z3877⟩,⟨⟨(R Z745 u16 16),Z5501,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2605 113),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4550 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z5572,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6842,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2681⟩,⟨⟨Z176,(R (R Z4848 u63 63) u127 127),Z176,Z176⟩,⟨(R Z1036 u88 88),Z5994,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1962 104),(R (R Z7447 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3179 u64 64)⟩,⟨⟨Z331,Z5104,Z331,Z331⟩,⟨(R u93 Z1287 93),Z6252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u44 Z2249 44),Z3575⟩,⟨⟨Z548,(R (R Z5339 u63 63) u127 127),Z548,Z548⟩,⟨Z1441,(R Z6532 u64 64),Z1441,Z1441⟩,(R u113 Z2507 113),(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4732 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z5645,Z936,Z936⟩,⟨(R Z1787 u39 39),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2782 u120 120)⟩,⟨⟨Z193,Z4924,Z193,Z193⟩,⟨(R u24 Z1108 24),(R (R Z6044 u16 16) u80 80),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2021 103),(R (R Z7484 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3317⟩,⟨⟨(R u24 Z365 24),Z5155,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,(R (R Z6330 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2316 109),Z3645⟩,⟨⟨(R u44 Z580 44),Z5420,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1490 93),Z6580,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2525 49),Z4132⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z5741,Z988,Z988⟩,⟨(R u44 Z1832 44),Z7159,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2942⟩,⟨⟨Z268,Z4979,Z268,Z268⟩,⟨Z1167,Z6106,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z7623,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3378⟩,⟨⟨(R Z482 u42 42),Z5211,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1389,Z6380,Z1389,Z1389⟩,(R u45 Z2337 45),Z3764⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5459,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6676,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2558 113),Z4272⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R (R Z5856 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R (R Z7398 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z292,Z5058,Z292,Z292⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6170,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u44 Z2198 44),(R Z7786 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3488⟩,⟨⟨(R u106 Z505 106),Z5298,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1414,Z6434,Z1414,Z1414⟩,(R u45 Z2395 45),Z3976⟩,⟨⟨(R Z771 u80 80),(R (R Z5520 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z6779 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2615 113),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4587 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,(R (R Z5586 u63 63) u127 127),Z921,Z921⟩,⟨(R Z1736 u42 42),Z6851,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2731⟩,⟨⟨Z181,(R (R Z4858 u63 63) u127 127),Z181,Z181⟩,⟨(R Z1041 u88 88),Z6010,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1975,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1975,Z1975⟩,Z3195⟩,⟨⟨(R u103 Z335 103),(R (R Z5114 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1304,(R (R Z6294 u16 16) u80 80),Z1304,Z1304⟩,(R u60 (R u44 Z2259 44) 60),Z3614⟩,⟨⟨Z555,Z5358,Z555,Z555⟩,⟨Z1447,Z6548,Z1447,Z1447⟩,(R u113 Z2511 113),Z4071⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,(R (R Z5671 u63 63) u127 127),Z959,Z959⟩,⟨(R u103 Z1796 103),(R (R Z7069 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4936 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z6062,Z1128,Z1128⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3323⟩,⟨⟨(R u104 Z392 104),(R (R Z5164 u63 63) u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1355 u94 94),(R (R Z6338 u16 16) u80 80),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2320 109),Z3675⟩,⟨⟨Z599,Z5426,Z599,Z599⟩,⟨(R u93 Z1494 93),Z6588,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4775,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,(R (R Z5752 u63 63) u127 127),Z992,Z992⟩,⟨(R u104 Z1845 104),(R (R Z7173 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2979⟩,⟨⟨Z277,(R (R Z5001 u63 63) u127 127),Z277,Z277⟩,⟨(R Z1197 u88 88),Z6126,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2171 106),(R Z7704 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3413⟩,⟨⟨Z488,Z5230,Z488,Z488⟩,⟨Z1394,Z6390,Z1394,Z1394⟩,(R u109 Z2357 109),Z3854⟩,⟨⟨(R Z694 u16 16),Z5467,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z6692,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2587 49),Z4280⟩⟩,⟨⟨⟨Z141,Z4808,Z141,Z141⟩,⟨(R u24 Z1008 24),Z5958,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1917 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z296,(R (R Z5072 u63 63) u127 127),Z296,Z296⟩,⟨(R u24 Z1215 24),Z6194,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2230,(R Z7836 u64 64),Z2230,Z2230⟩,Z3496⟩,⟨⟨Z519,(R (R Z5312 u63 63) u127 127),Z519,Z519⟩,⟨(R u60 Z1420 60),Z6494,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 (R u103 Z2419 103) 109),Z3990⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5527,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z6784 u16 16) u80 80),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,Z2628,Z4385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5537,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6791 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2670⟩,⟨⟨Z165,Z4817,Z165,Z165⟩,⟨Z1023,Z5974,Z1023,Z1023⟩,⟨(R Z1946 u40 40),(R (R Z7421 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z308,Z5089,Z308,Z308⟩,⟨(R u56 (R u24 Z1220 24) 56),Z6218,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2237 u108 108),(R Z7851 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3506⟩,⟨⟨Z541,Z5318,Z541,Z541⟩,⟨Z1427,Z6512,Z1427,Z1427⟩,(R u104 Z2469 104),Z4010⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4620 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z5607 u63 63) u127 127),Z927,Z927⟩,⟨(R u106 Z1755 106),(R Z6877 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2754⟩,⟨⟨Z186,(R (R Z4875 u63 63) u127 127),Z186,Z186⟩,⟨(R u93 Z1076 93),Z6022,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7474 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3306⟩,⟨⟨(R u103 Z345 103),Z5138,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1328,(R (R Z6308 u16 16) u80 80),Z1328,Z1328⟩,(R u45 Z2299 45),Z3632⟩,⟨⟨Z562,(R (R Z5381 u63 63) u127 127),Z562,Z562⟩,⟨(R Z1461 u124 124),Z6558,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2516 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4751,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,Z5708,Z972,Z972⟩,⟨Z1818,(R (R Z7080 u16 16) u80 80),Z1818,Z1818⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z247,(R (R Z4951 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1145 u88 88) u94 94),Z6080,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 Z2067 104),(R Z7530 u64 64),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),Z5193,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1368,Z1368⟩,(R u109 Z2325 109),Z3735⟩,⟨⟨(R Z615 u108 108),(R (R Z5442 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),Z6654,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2551 113),(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4788,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,(R (R Z5782 u63 63) u127 127),Z997,Z997⟩,⟨(R u104 Z1856 104),(R (R Z7297 u16 16) u80 80),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z285,Z5023,Z285,Z285⟩,⟨(R u24 Z1204 24),Z6146,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u106 Z2184 106) u108 108),Z7735,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3455⟩,⟨⟨Z497,Z5259,Z497,Z497⟩,⟨Z1406,Z6410,Z1406,Z1406⟩,(R u109 (R u106 Z2362 106) 109),Z3874⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R Z5480 u63 63) u127 127),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u29 Z1567 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2602 113),Z4317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4510 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R (R Z5550 u63 63) u127 127),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2678 u124 124)⟩,⟨⟨Z173,(R (R Z4837 u63 63) u127 127),Z173,Z173⟩,⟨Z1030,Z5988,Z1030,Z1030⟩,⟨(R u104 Z1951 104),(R (R Z7442 u16 16) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z328,Z5096,Z328,Z328⟩,⟨(R u29 Z1267 29),Z6238,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2241,Z3564⟩,⟨⟨Z545,Z5329,Z545,Z545⟩,⟨(R u60 Z1432 60),Z6524,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2498 49),Z4042⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4708 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R (R Z5624 u63 63) u127 127),Z932,Z932⟩,⟨Z1765,(R (R Z6932 u16 16) u80 80),Z1765,Z1765⟩,Z2779⟩,⟨⟨Z190,Z4904,Z190,Z190⟩,⟨Z1091,Z6030,Z1091,Z1091⟩,⟨(R u103 Z2015 103),(R (R Z7480 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z354,Z5146,Z354,Z354⟩,⟨Z1336,(R (R Z6316 u16 16) u80 80),Z1336,Z1336⟩,(R u109 Z2313 109),Z3641⟩,⟨⟨Z573,(R (R Z5407 u63 63) u127 127),Z573,Z573⟩,⟨(R Z1465 u124 124),(R Z6566 u64 64),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2521 113),Z4126⟩⟩,⟨⟨⟨Z87,Z4757,Z87,Z87⟩,⟨Z984,Z5720,Z984,Z984⟩,⟨(R u44 Z1826 44),(R Z7127 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z263,(R (R Z4965 u63 63) u127 127),Z263,Z263⟩,⟨(R u24 Z1155 24),Z6094,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7587 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3359⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨Z1381,Z6366,Z1381,Z1381⟩,(R u45 Z2331 45),Z3761⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5454,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z6666,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2555 113),Z4256⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4797,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),(R (R Z5810 u63 63) u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1868 u108 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z289,Z5049,Z289,Z289⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6158,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z7762 u64 64),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3462⟩,⟨⟨(R u106 Z501 106),Z5275,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1410,Z6426,Z1410,Z1410⟩,Z2382,Z3878⟩,⟨⟨(R Z746 u16 16),(R (R Z5502 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4551 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R (R Z5576 u63 63) u127 127),Z907,Z907⟩,⟨Z1712,Z6843,Z1712,Z1712⟩,(R u113 Z2708 113)⟩,⟨⟨Z177,Z4849,Z177,Z177⟩,⟨(R Z1037 u88 88),Z5996,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1963 104),(R (R Z7448 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z3181 u64 64)⟩,⟨⟨Z332,Z5105,Z332,Z332⟩,⟨(R u93 Z1292 93),Z6258,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 (R u44 Z2250 44) 60),Z3589⟩,⟨⟨Z550,Z5341,Z550,Z550⟩,⟨Z1442,Z6534,Z1442,Z1442⟩,(R u113 Z2508 113),Z4055⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5646 u63 63) u127 127),Z941,Z941⟩,⟨(R Z1788 u39 39),(R Z7033 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2783 u120 120)⟩,⟨⟨Z194,Z4925,Z194,Z194⟩,⟨(R u24 Z1111 24),Z6046,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2022 103),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3318⟩,⟨⟨Z380,(R (R Z5156 u63 63) u127 127),Z380,Z380⟩,⟨Z1349,(R (R Z6332 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2317 109),Z3649⟩,⟨⟨(R u44 Z585 44),Z5421,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1491 93),Z6582,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2526 49),Z4136⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4770,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R (R Z5742 u63 63) u127 127),Z989,Z989⟩,⟨(R u44 Z1833 44),(R Z7166 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2946⟩,⟨⟨Z270,Z4980,Z270,Z270⟩,⟨Z1193,(R (R Z6110 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z7626 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3382⟩,⟨⟨(R Z483 u42 42),Z5213,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1390,Z6382,Z1390,Z1390⟩,(R u45 Z2338 45),Z3765⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5462,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6678,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2575,Z4274⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4802,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R (R Z5868 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u109 Z1906 109),(R (R Z7400 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z293,Z5062,Z293,Z293⟩,⟨(R u24 Z1212 24),(R (R Z6174 u16 16) u80 80),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2199 44),(R Z7790 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3489⟩,⟨⟨Z506,(R (R Z5302 u63 63) u127 127),Z506,Z506⟩,⟨Z1416,Z6438,Z1416,Z1416⟩,(R u109 Z2409 109),Z3980⟩,⟨⟨(R Z772 u80 80),Z5522,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z6780 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2616 113),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4588 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z5587,Z922,Z922⟩,⟨(R Z1737 u42 42),Z6852,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2734⟩,⟨⟨Z182,Z4862,Z182,Z182⟩,⟨Z1042,Z6014,Z1042,Z1042⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7455 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3198⟩,⟨⟨(R u103 Z336 103),Z5122,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1307,(R (R Z6296 u16 16) u80 80),Z1307,Z1307⟩,(R u60 (R u44 Z2261 44) 60),Z3615⟩,⟨⟨Z556,(R (R Z5362 u63 63) u127 127),Z556,Z556⟩,⟨Z1450,Z6550,Z1450,Z1450⟩,(R u113 Z2512 113),Z4083⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4740,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,Z5693,Z960,Z960⟩,⟨Z1800,(R (R Z7073 u16 16) u80 80),Z1800,Z1800⟩,Z2787⟩,⟨⟨(R u65 Z227 65),Z4939,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,Z6064,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7490,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z3325⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5178,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1356 u94 94),(R (R Z6340 u16 16) u80 80),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2321 109),Z3677⟩,⟨⟨Z605,(R (R Z5430 u63 63) u127 127),Z605,Z605⟩,⟨(R u93 Z1495 93),Z6590,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2531 49),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4782,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,Z5756,Z993,Z993⟩,⟨Z1847,(R (R Z7200 u16 16) u80 80),Z1847,Z1847⟩,(R u106 Z2989 106)⟩,⟨⟨Z281,(R (R Z5011 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1198 u88 88),Z6130,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2179 106),Z7724,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3417⟩,⟨⟨(R u106 Z489 106),(R (R Z5234 u63 63) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1395,Z6394,Z1395,Z1395⟩,(R u109 Z2358 109),Z3861⟩,⟨⟨(R Z695 u16 16),Z5468,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z6694,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2588 49),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,Z4811,Z158,Z158⟩,⟨Z1009,Z5962,Z1009,Z1009⟩,⟨Z1924,(R (R Z7412 u16 16) u80 80),Z1924,Z1924⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z297,Z5073,Z297,Z297⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6196,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2231,(R Z7842 u64 64),Z2231,Z2231⟩,Z3498⟩,⟨⟨Z524,Z5313,Z524,Z524⟩,⟨(R u60 Z1422 60),Z6496,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2421 109),Z3992⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z6787 u16 16) u80 80),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u60 (R u56 Z2645 56) 60),Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23389 ok23389)
