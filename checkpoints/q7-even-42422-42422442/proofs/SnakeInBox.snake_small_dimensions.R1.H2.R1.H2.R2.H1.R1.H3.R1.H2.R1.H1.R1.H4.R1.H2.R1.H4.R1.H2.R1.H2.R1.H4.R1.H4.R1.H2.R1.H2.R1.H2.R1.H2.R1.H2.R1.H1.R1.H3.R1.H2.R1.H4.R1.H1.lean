import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s38779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 7305739392490930634764) (lf 57349)) (node (lf 125906229502117) (lf 105564055633984) (lf 9002983994349209714758) (lf 125906229502117)) (node (lf 140750441906360) (lf 774711502401011752) (lf 140750441906360) (lf 140750441906360)) (node (lf 1843297) (lf 140754333892628) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 17181081620) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 702645112269930520) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 1135001672419475500) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 1062940781927301158) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 134153572876356) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1134990677303492632) (lf 64325255864341) (lf 64325255864341)) (node (lf 7584096337) (lf 8265105220901695832128) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 1130538760896692312) (lf 7584211053) (lf 7584211053))) (node (node (lf 84122774184073) (lf 963862685005930536) (lf 1153030367398641702) (lf 84122774184073)) (node (lf 516147) (lf 9298167905236374257692) (lf 516147) (lf 516147)) (node (lf 48934106505241) (lf 10403020812) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652382) (lf 9002758780282980319240) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 9002947933666353479692) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 109964249628744) (lf 8781713142954398154832) (lf 127005338443943)) (node (lf 11953940561512599404548) (lf 7896071247040891846696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564942040) (lf 13288824902) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3416479) (lf 114359276273686) (lf 13624254603)) (node (lf 1062952877763674252) (lf 7379454317788934766616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 8265006131814288850990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161833) (lf 1130537659237564472) (lf 7584161833) (lf 7584161833))) (node (node (lf 10537345173) (lf 1008895937198424092) (lf 17181573200) (lf 10537345173)) (node (lf 9002857885867424759956) (lf 756690504405811228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400341) (lf 1008923970718318668) (lf 16443400341) (lf 16443400341)) (node (lf 8389566565) (lf 1130538762775740532) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302683) (lf 107213927055404) (lf 8707800052675719594040) (lf 1302683)) (node (lf 2056371) (lf 774706002426953758) (lf 2056371) (lf 2056371)) (node (lf 123709622395033) (lf 1044920335097200652) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 8707754990291166740488) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 129751902421006) (lf 11074117765)) (node (lf 57727112241161) (lf 7516815395) (lf 9003074085033454960744) (lf 57727112241161)) (node (lf 127008023044231) (lf 1008898683024703528) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 16510050422) (lf 1925283) (lf 1925283))) (node (node (lf 94568470126730) (lf 878287699444989976) (lf 107763145932836) (lf 94568470126730)) (node (lf 1071961176664260750) (lf 7379481339386699038744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 9298167915131978907694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1071964473856475204) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 810734798842003486) (lf 17181818990) (lf 10268893331)) (node (lf 16577454247) (lf 7379481341585722294300) (lf 16577454247) (lf 16577454247)) (node (lf 1761367) (lf 10402988040) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 7674512142180183867400) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10551960965571011592206) (lf 864786796906020910) (lf 8560181070686570725444) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 7896017198347805163550) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1130504671069667342) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 1153040260990173192) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1153040261392826382) (lf 9597689991)) (node (lf 128104447402121) (lf 123158389456992) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 810742498443296812) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 1130534359360454692) (lf 16443580645) (lf 16443580645))) (node (node (lf 122893) (lf 963853888912908312) (lf 135251071254566) (lf 122893)) (node (lf 925741) (lf 8265006119719660945432) (lf 925741) (lf 925741)) (node (lf 1071978771065159878) (lf 1135006070465986612) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 138554371817700) (lf 1130538759688732742) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1253401) (lf 1134996726899245086) (lf 1153030367264423972) (lf 1253401)) (node (lf 4362543129) (lf 8265006121918684200988) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415255) (lf 1044920334828765192) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 129751499767816) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 98961147322420) (lf 1153040265016705092) (lf 1400995)) (node (lf 516127) (lf 1008893184392658974) (lf 516127) (lf 516127)) (node (lf 2072797) (lf 1130485979774369812) (lf 2072797) (lf 2072797)) (node (lf 3227941) (lf 101164465455116) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7305793435686459179020) (lf 1204357)) (node (lf 8412490009117514285188) (lf 963877535526600768) (lf 1153049061244076102) (lf 8412490009117514285188)) (node (lf 614467) (lf 783718699239850024) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 1130517865746268182) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370117) (lf 3342703) (lf 7674728321559367811092) (lf 110511187370117)) (node (lf 3020201997) (lf 6420178589958019465240) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 1008900882047959084) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1130537658029604902) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 118760544075846) (lf 29139004497941)) (node (lf 101716973740197) (lf 6641539521041959993372) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 1130534363923857512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094446217) (lf 107213658914856) (lf 8707836071577133973542) (lf 101715094446217)) (node (lf 11584834534455200006170) (lf 6641584558137745408030) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288921) (lf 747682759690207244) (lf 6510288921) (lf 6510288921)) (node (lf 141304224555201) (lf 7305793433487435923464) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 1153040261258608652) (lf 4630585349)) (node (lf 15503581351) (lf 1008916280780783688) (lf 1153056758496673872) (lf 15503581351)) (node (lf 1630279) (lf 900812289551695912) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 16846028880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3539325) (lf 134150485868566) (lf 1155085)) (node (lf 3154468879) (lf 756688307798474776) (lf 3154468879) (lf 3154468879)) (node (lf 12175328511995280900106) (lf 7896107279136445759534) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108474212521) (lf 891820483057057819) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339626117) (lf 85769423708188) (lf 134154915053656) (lf 99516339626117)) (node (lf 12416606375) (lf 9297915703657241051164) (lf 12416606375) (lf 12416606375)) (node (lf 14564237461) (lf 1135030259721961548) (lf 14564237461) (lf 14564237461)) (node (lf 139104664576181) (lf 7674476113383164837896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478020865789331144716) (lf 1008900885470511148) (lf 9002983986652628320312) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 9297933719155262193694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 1071941932861472780) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 7969930263337716285448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 17181032462) (lf 13221798021)) (node (lf 31338833158153) (lf 138549404860492) (lf 1153056760107286632) (lf 31338833158153)) (node (lf 48933166964805) (lf 7084333445201925619756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 747687708499165220) (lf 1876069) (lf 1876069))) (node (node (lf 3154370575) (lf 878296495538143256) (lf 127554355527716) (lf 3154370575)) (node (lf 385069) (lf 783709905562746904) (lf 385069) (lf 385069)) (node (lf 14027415695) (lf 7896071253637961613364) (lf 14027415695) (lf 14027415695)) (node (lf 68726792478797) (lf 1130538759554515012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171548823) (lf 900806791725080606) (lf 6789149506826970382372) (lf 118208171548823)) (node (lf 1107989974287270038) (lf 783712104586002460) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 65426781003799) (lf 747682759421771784) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986815065) (lf 82472499068936) (lf 7986815065) (lf 7986815065))) (node (node (lf 855771350710796430) (lf 1008901984982138926) (lf 1153030369411907652) (lf 855771350710796430)) (node (lf 12685058221) (lf 7379562407478526738462) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1130512367651176462) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 8781713103371979554824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 1153052356020912142) (lf 10134610055)) (node (lf 128105521160329) (lf 138546787516483) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 7896071249239915102252) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 140754334023716) (lf 15906676933) (lf 15906676933))) (node (node (lf 663567) (lf 83570400452632) (lf 114361557975096) (lf 663567)) (node (lf 925761) (lf 7896107267041817853976) (lf 925761) (lf 925761)) (node (lf 1071978771065127054) (lf 1008905280094470196) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1135037413930598572) (lf 1130531063778312272) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31337759301641) (lf 878296496611885096) (lf 1153051257985663012) (lf 31337759301641)) (node (lf 12416622761) (lf 7896107269240841109532) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1071941932593037320) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037500) (lf 17180983304) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88253503491431971867082756) (lf 963877534721294388) (lf 1153051260133146692) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 963857189192777758) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 1130494775867523092) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 118756651761676) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1153029266142167052) (lf 1204359)) (node (lf 56627600613383) (lf 105564055928896) (lf 1153056757825585222) (lf 56627600613383)) (node (lf 1663171) (lf 7084360464600666636328) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 11141341222) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 900812293645844612) (lf 3408249) (lf 1153035863748902932) (lf 900812293645844612)) (node (lf 130303739125925) (lf 711652309108768792) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 7379508373079091216430) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1130511270958104632) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 878307490923020316) (lf 135253218738246) (lf 86321931657363)) (node (lf 134702859493557) (lf 7895918118056491204636) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 109958679593032) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 140754334580840) (lf 1990771) (lf 1990771))) (node (node (lf 828746454143238280) (lf 878297596391964716) (lf 1153052357631524902) (lf 828746454143238280)) (node (lf 1548443) (lf 7895963155152276619294) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 882790748511567884) (lf 14564384969) (lf 14564384969)) (node (lf 141304157438144) (lf 8707745983091911983112) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 90169483231246) (lf 2483200005)) (node (lf 31338833174565) (lf 109964249923656) (lf 1153049062452035672) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 9298059825442386935848) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876163) (lf 15570526312) (lf 1876163) (lf 1876163))) (node (node (lf 5167620109) (lf 3441023) (lf 7674728322658879438870) (lf 5167620109)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 963865983540887598) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 1130517868833275972) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6641530511650192507012) (lf 1135014318951071772) (lf 130857453863016) (lf 6641530511650192507012)) (node (lf 12819308695) (lf 7379472334386467536924) (lf 12819308695) (lf 12819308695)) (node (lf 16443482261) (lf 1135024762163953750) (lf 16443482261) (lf 16443482261)) (node (lf 1135041812513980596) (lf 7305550239107557474312) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85837127663780156267462668) (lf 94565516730412) (lf 9076843020541638803512) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 783713201681711134) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130538755796418572) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 9002947931467330224136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 7674728318260832927758) (lf 2617319431)) (node (lf 7046897705) (lf 1008923977362178134) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874311) (lf 8264925065921484406828) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 891802896575283236) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 878300893584719896) (lf 17181212708) (lf 10671480971)) (node (lf 532527) (lf 810731500911099928) (lf 532527) (lf 532527)) (node (lf 16040845521) (lf 900818886621462580) (lf 16040845521) (lf 16040845521)) (node (lf 68726792429645) (lf 972886381565771846) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671546515) (lf 963857187447791646) (lf 9002758795676143108132) (lf 10671546515)) (node (lf 1515577) (lf 810733699934355484) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 882790748243132424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 90169080578056) (lf 7852597305) (lf 7852597305))) (node (node (lf 8191210140077751713934) (lf 95665028358190) (lf 8781587035567761784900) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 864777997390446622) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1130522263255973902) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 1153052355618258952) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 101165002326036) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 6346382606463792283672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527523827993837576) (lf 900814488574951468) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845))) (node (node (lf 663561) (lf 1135014318682636312) (lf 134152767569976) (lf 663561)) (node (lf 1482931) (lf 963853888912982040) (lf 1482931) (lf 1482931)) (node (lf 62127843418185) (lf 7896107289032050409536) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960495) (lf 1130534362313244752) (lf 7449960495) (lf 7449960495))) (node (node (lf 48929945329673) (lf 864783498371137576) (lf 8560118003799113007142) (lf 48929945329673)) (node (lf 12416524441) (lf 963856087936237596) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571222) (lf 1107970729612066824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719069) (lf 8781388844198808289288) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414894044026257412) (lf 98963563118627) (lf 8560226107782356140102) (lf 88255274414894044026257412)) (node (lf 4362592313) (lf 1134993975838375966) (lf 4362592313) (lf 4362592313)) (node (lf 6376054815) (lf 1130512368053829652) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 135249326424076) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 7969930265536739541004) (lf 1335435)) (node (lf 10847144904496058220550) (lf 1135012667535679552) (lf 1153040265822011472) (lf 10847144904496058220550)) (node (lf 11953940561512800755778) (lf 8264952085320225423400) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345474257) (lf 13153894427) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1138699) (lf 3187075) (lf 1153055654958497812) (lf 1138699)) (node (lf 130303739076749) (lf 9297870665461944008728) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 810743597954924590) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1044936279022436408) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312403) (lf 107212853313564) (lf 129756331606096) (lf 10537312403)) (node (lf 134702859460757) (lf 6346436651858344083484) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443449555) (lf 9298122893429356281928) (lf 16443449555) (lf 16443449555)) (node (lf 16443662515) (lf 140754334613612) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 864785697394393132) (lf 1153029269094957112) (lf 972878684850651272)) (node (lf 1564827) (lf 6420241643651337650206) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 936833944040112140) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 1153029265873731592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 108861181181966) (lf 10000343173)) (node (lf 2751782921) (lf 117660831105100) (lf 9076897081329353392216) (lf 2751782921)) (node (lf 15503794375) (lf 1134999473396219944) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 15973179502) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 109964249595939) (lf 1153040261929697302) (lf 95118293049477)) (node (lf 131403384938639) (lf 774702706307989528) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8265105211006091182126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836371475) (lf 878296495940796446) (lf 134156257230956) (lf 47830836371475)) (node (lf 16577405079) (lf 774704905331245084) (lf 16577405079) (lf 16577405079)) (node (lf 1098999269854691476) (lf 698136016694919176) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 974935) (lf 81372987424776) (lf 974935) (lf 974935))) (node (node (lf 990895282651873428) (lf 1135001672419401772) (lf 9076897063737167347768) (lf 990895282651873428)) (node (lf 8389107765) (lf 9297942726354516951070) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 16845488142) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 8707836055084459556872) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 7969930266636251168782) (lf 4764852231)) (node (lf 92919941079177) (lf 1135024762163740739) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 7379508371979579588652) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1130531060825522212) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222791) (lf 900803493190197272) (lf 127554489745446) (lf 11745222791)) (node (lf 368681) (lf 9297969744653746339864) (lf 368681) (lf 368681)) (node (lf 16040681615) (lf 9298059832039456702516) (lf 16040681615) (lf 16040681615)) (node (lf 110016824881924623630630956) (lf 1130533262130511942) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 118208171532423) (lf 1008913529518686238) (lf 1153022670682914852) (lf 118208171532423)) (node (lf 31339638497305) (lf 9297969746852769595420) (lf 31339638497305) (lf 31339638497305)) (node (lf 122610110881991) (lf 936833943771676680) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862694456) (lf 108860778528776) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 352291) (lf 864790095440904244) (lf 8560262135479863541828) (lf 352291)) (node (lf 4362592287) (lf 8265042151815214858270) (lf 4362592287) (lf 4362592287)) (node (lf 8389369885) (lf 1071941932995690510) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 81373255860236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2751668233) (lf 3178861) (lf 127553281785876) (lf 2751668233)) (node (lf 90068884478223274941366282) (lf 7379400274593406222360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 9298059827641410191404) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1130517866820010022) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422740499) (lf 756694358065217564) (lf 114362363281476) (lf 3422740499)) (node (lf 1990835) (lf 8265105198911463276568) (lf 1990835) (lf 1990835)) (node (lf 7583965261) (lf 963875879145537600) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 1130531064315183192) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573011789929414664) (lf 92364077334563) (lf 7969876236634862157862) (lf 10330573011789929414664)) (node (lf 106115288604825) (lf 8265105201110486532124) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777753) (lf 698136016963354636) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 7305658325498614562824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063557) (lf 1135006070465912884) (lf 1153035867104346182) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 7379472340983537303592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 1044920335634071572) (lf 15101321375) (lf 15101321375)) (node (lf 3195187) (lf 9002749775282748817420) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7674674273965792755724) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 105558217089088) (lf 9076770970644182138950) (lf 125905692565637)) (node (lf 1597507) (lf 9297933724652820332584) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 10403102742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3244399) (lf 8560027921910960783380) (lf 92919001325703)) (node (lf 15772016811) (lf 9297861658262689251352) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 8265105209906579554348) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 1130533259983028262) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 783712101566103580) (lf 135253084520516) (lf 1220629)) (node (lf 64324987297813) (lf 6198817663272125448220) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 963875880890449984) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 140751985139800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462613) (lf 963877533915988008) (lf 7969930279830390702118) (lf 101715094462613)) (node (lf 516123) (lf 1134992876326748188) (lf 516123) (lf 516123)) (node (lf 5973401625) (lf 16845471756) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652350) (lf 1153012773199069192) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1153035863212032012) (lf 1089541)) (node (lf 11342766215) (lf 963880277192015939) (lf 9003074071839315427408) (lf 11342766215)) (node (lf 13490495621) (lf 8265006128515753967656) (lf 13490495621) (lf 13490495621)) (node (lf 1153045214564942032) (lf 16845946950) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3441021) (lf 118757322850326) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 756688305382555672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 864786793483468846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 1130538758749208632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190661) (lf 1008892084880957468) (lf 127557845188696) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 7895963154052764991516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482329) (lf 117655261069388) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 140754334679156) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 963864889196724268) (lf 1153035866164822072) (lf 1269907)) (node (lf 1400987) (lf 7895981169550786134046) (lf 1400987) (lf 1400987)) (node (lf 1008925627905540248) (lf 1130531059214909452) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 8781541966586139164680) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 130851414065166) (lf 13221601413)) (node (lf 3825541157) (lf 10939662412) (lf 1153051262549065832) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 9298167911833444024360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 16846340214) (lf 1990851) (lf 1990851))) (node (node (lf 774704907278172292) (lf 711652308504789016) (lf 108862657576996) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 783709903146827800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 1135002771931398190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879251) (lf 878300893987373086) (lf 135256305746036) (lf 118207768879251)) (node (lf 16577257623) (lf 783712102170083356) (lf 16577257623) (lf 16577257623)) (node (lf 65426915254343) (lf 16845438984) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 8707529810309797806088) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551960982613777399830) (lf 900827139535339566) (lf 8707755023276515573828) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 8264952079822667284510) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 882790748645785614) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 8707908112678497615880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 8707908115977032499214) (lf 10134560903)) (node (lf 101716168319113) (lf 1135030259721961539) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 9297969755648862617644) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1098968479434702884) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940877) (lf 963877532842246168) (lf 17181229094) (lf 5435940877)) (node (lf 532521) (lf 864774698855563288) (lf 532521) (lf 532521)) (node (lf 999913480043151502) (lf 8265105214304626065460) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1135037413930598572) (lf 140754334302278) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13745439023113) (lf 1134993975838007326) (lf 8707836070477622345764) (lf 13745439023113)) (node (lf 3825541145) (lf 864776897878818844) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 1130531058946473992) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 130851011411976) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 107214463926324) (lf 8707908145663846449220) (lf 1466531)) (node (lf 1581247) (lf 86868935409694) (lf 1581247) (lf 1581247)) (node (lf 1810589) (lf 9932333076) (lf 1810589) (lf 1810589)) (node (lf 3260709) (lf 107761535320076) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7969876222341210996748) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1008911880586788928) (lf 1153051260267364422) (lf 8412526037914533249156)) (node (lf 680003) (lf 7895990182247599030312) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 11006148635) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261243017) (lf 3482023) (lf 9002893894868871446548) (lf 110512261243017)) (node (lf 7315234853) (lf 6641539518842936737816) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 9298167914032467279916) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 864776894657355804) (lf 127556637229126) (lf 29139004465157)) (node (lf 101716973740181) (lf 7084261378811794538524) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 1135012667536048192) (lf 7718232147) (lf 7718232147)) (node (lf 7584194665) (lf 1130537662458789992) (lf 7584194665) (lf 7584194665))) (node (node (lf 119307280490633) (lf 1134999476013858856) (lf 8707908129171172032550) (lf 119307280490633)) (node (lf 1564861) (lf 7084306415907579953182) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 1130494775330652172) (lf 5973286937) (lf 5973286937)) (node (lf 17249042656) (lf 7674728314962298044424) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1153052355886694412) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 109958679560227) (lf 8707908156658962727000) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 7896107275837910876200) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 14496235547) (lf 1892581) (lf 1892581))) (node (node (lf 1946263563) (lf 3359103) (lf 135249997512726) (lf 1946263563)) (node (lf 3154436111) (lf 9297915701458217795608) (lf 3154436111) (lf 3154436111)) (node (lf 1925323) (lf 8265042160611307880494) (lf 1925323) (lf 1925323)) (node (lf 128108541542600) (lf 891820488761327684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537312389) (lf 107212853608476) (lf 135254426697816) (lf 10537312389)) (node (lf 12416606359) (lf 6420241642551826022428) (lf 12416606359) (lf 12416606359)) (node (lf 16443449493) (lf 138546787516492) (lf 16443449493) (lf 16443449493)) (node (lf 16980549861) (lf 8707493781512778776584) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 1008900880973979692) (lf 9076770962947600744504) (lf 10478164980977407000588)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1130534357749841932) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 8560226073697495678984) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3211609) (lf 1153011674090078222) (lf 1105927)) (node (lf 57728185999397) (lf 138546787221571) (lf 1153052362329145452) (lf 57728185999397)) (node (lf 57729259987013) (lf 7379481350381815316524) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1130494776941264932) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 783709902542848024) (lf 129753378816036) (lf 25840603750411)) (node (lf 7583686701) (lf 9297942723055982067736) (lf 7583686701) (lf 7583686701)) (node (lf 14966988999) (lf 8265006135112823734324) (lf 14966988999) (lf 14966988999)) (node (lf 68727060930637) (lf 140754334285892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893319) (lf 900827138461597726) (lf 7969741127546529169444) (lf 10268893319)) (node (lf 1107986675349635222) (lf 9297942725255005323292) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 6124994647185017716744) (lf 7986815033) (lf 7986815033))) (node (node (lf 999886538786652302) (lf 1008901980485607470) (lf 7969930296323065118788) (lf 999886538786652302)) (node (lf 12685058205) (lf 864777994974527518) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 936833944174329870) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 9003074032256896827400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 82473304375316) (lf 11208351879)) (node (lf 828755251310133384) (lf 138551552344176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 828753601303609382) (lf 15906676901) (lf 15906676901))) (node (node (lf 106505) (lf 107212585173016) (lf 118759604551736) (lf 106505)) (node (lf 11216124835161132335144) (lf 8265042148516679974936) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1071978770662473870) (lf 9298167918430513791028) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 138554371768492) (lf 1062963871671484496) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 48929945346057) (lf 783718705078321192) (lf 1153052357497307172) (lf 48929945346057)) (node (lf 12416622745) (lf 8265042150715703230492) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585662906428) (lf 7305649318299359805448) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 88255274414894044227608610) (lf 1008905283517022260) (lf 1153052359644790852) (lf 88255274414894044227608610)) (node (lf 1564831) (lf 9298122870339612098590) (lf 1564831) (lf 1564831)) (node (lf 794719) (lf 1130504671472320532) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 127552744914956) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 7674737324360576057356) (lf 1335431)) (node (lf 10846892702916925472774) (lf 105560633008192) (lf 8560262142076933308496) (lf 10846892702916925472774)) (node (lf 1728707) (lf 7379508369780556333096) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 16845684774) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 1153040261795479572) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 7895918115857467949080) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 810743595539005486) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 900805692213452828) (lf 17181491270) (lf 99516071190675)) (node (lf 101716973625493) (lf 8264852999531353325596) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 1135017065582264392) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 1071986464089030764) (lf 7986913395) (lf 7986913395))) (node (node (lf 972861642219094152) (lf 810742501865848876) (lf 1153055656166457382) (lf 972861642219094152)) (node (lf 2056381) (lf 8264898036627138740254) (lf 2056381) (lf 2056381)) (node (lf 14564384921) (lf 1130511268005314572) (lf 14564384921) (lf 14564384921)) (node (lf 17248813248) (lf 8781532959386884407304) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 91268994875406) (lf 4630683653)) (node (lf 22542605918217) (lf 1135017065582231619) (lf 8781713147352444665944) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 963862685006004264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 16846225512) (lf 1876131) (lf 1876131))) (node (node (lf 5167751181) (lf 3506559) (lf 1153030366324899862) (lf 5167751181)) (node (lf 96218744414351) (lf 774702703892070424) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1008901980485681198) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541313192) (lf 972885277557686299) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1237015) (lf 878294296917508126) (lf 134155988795496) (lf 1237015)) (node (lf 16577454265) (lf 774704902915325980) (lf 16577454265) (lf 16577454265)) (node (lf 16443285653) (lf 1135030259722092640) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 8707502788712033533960) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 107213927350316) (lf 9003074058645175894072) (lf 103914386137229)) (node (lf 8389140541) (lf 7895990176750040891422) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 140747891376140) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 9076734907762302648328) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 1153029266276384782) (lf 4764803079)) (node (lf 7046766601) (lf 117655261069379) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453641) (lf 783720900679024684) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 1130512369127571492) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 864780748853870616) (lf 101166210285606) (lf 11745222795)) (node (lf 7583834159) (lf 7896017195049270280216) (lf 7583834159) (lf 7583834159)) (node (lf 16040730767) (lf 7896107282434980642868) (lf 16040730767) (lf 16040730767)) (node (lf 68726792429613) (lf 1130522267014070342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118208171532435) (lf 963877533244899358) (lf 1153012775078117412) (lf 118208171532435)) (node (lf 35737953542185) (lf 7896017197248293535772) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215052822) (lf 1130511267736879112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852466233) (lf 91268592222216) (lf 7852466233) (lf 7852466233))) (node (node (lf 1335331) (lf 107214061568046) (lf 9002947964452679057476) (lf 1335331)) (node (lf 16980091037) (lf 9298023791147809767454) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 1044920335231418382) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 1153055654153191432) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 107762072190996) (lf 13356032135)) (node (lf 1044936279962468488) (lf 6420169582758764707864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455614661) (lf 7896107278036934131756) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 891803996086911014) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080049508360) (lf 734173611149213724) (lf 135252279214136) (lf 1225023080049508360)) (node (lf 12148170899) (lf 1008889885857775640) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 8265042170506912530496) (lf 5436448841) (lf 5436448841)) (node (lf 7449927727) (lf 1130537660848177232) (lf 7449927727) (lf 7449927727))) (node (node (lf 48932092846101) (lf 878307491728326696) (lf 1153022670817132582) (lf 48932092846101)) (node (lf 106115288703145) (lf 1008892084881031196) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076770979996205891734) (lf 1130538755527983112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653533) (lf 9002749773083725561864) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413531813) (lf 98966986162228) (lf 8707800060372300988486) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 6420241649148895789096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 936833944576983060) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 17181016076) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 8560226075896518934540) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1135014321366990912) (lf 8707908152260916215888) (lf 10847144907794593103878)) (node (lf 11953832472922519257092) (lf 810740299420041256) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345441489) (lf 13154607172) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1006739467) (lf 3219847) (lf 101165136543766) (lf 1006739467)) (node (lf 846771849111306380) (lf 6420223625954293252120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769540) (lf 7379562416274619760686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1130531062167699512) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147925139) (lf 963859940924637212) (lf 130855843250256) (lf 12147925139)) (node (lf 134702322458773) (lf 6420223628153316507676) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564352149) (lf 1008916275210747976) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 864785690951942188) (lf 7674737348549831868472) (lf 237595)) (node (lf 2056383) (lf 6641602572536254922782) (lf 2056383) (lf 2056383)) (node (lf 15101272265) (lf 1130517865075179532) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 7674737322161552801800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 114358739402766) (lf 11074084997)) (node (lf 7046766631) (lf 123156241842252) (lf 1153055659521900632) (lf 7046766631)) (node (lf 118210990497927) (lf 8265105207707556298792) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 16846274670) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 13086851107) (lf 1153049058022850582) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 9297933715856727310360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 963865985285799982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1130531062973005892) (lf 7449960491) (lf 7449960491))) (node (node (lf 47830836371463) (lf 783715955963707422) (lf 135255768875116) (lf 47830836371463)) (node (lf 12013854871) (lf 9297933718055750565916) (lf 12013854871) (lf 12013854871)) (node (lf 1098997070428668052) (lf 1130481580922486792) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986896983) (lf 6051198663690790535176) (lf 7986896983) (lf 7986896983))) (node (node (lf 990895282651873420) (lf 1135014320024813612) (lf 1153055657374416952) (lf 990895282651873420)) (node (lf 4094009373) (lf 7084360459103108497438) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 8781623031379431981064) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 8707800029585975410702) (lf 2617434119)) (node (lf 128104447402149) (lf 1135024766928781398) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 810742496027377708) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745353871) (lf 900827138058944536) (lf 129753513033766) (lf 11745353871)) (node (lf 7583670313) (lf 7379562404179991855128) (lf 7583670313) (lf 7583670313)) (node (lf 14966907023) (lf 963869282075770932) (lf 14966907023) (lf 14966907023)) (node (lf 110016382146554406048989228) (lf 1071965573368102982) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14429708439) (lf 89620801781790) (lf 1153029267752779812) (lf 14429708439)) (node (lf 3825639465) (lf 7379562406379015110684) (lf 3825639465) (lf 3825639465)) (node (lf 135804653084887) (lf 1130517864806744072) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338057388088) (lf 114358336749576) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 417827) (lf 864790088998453300) (lf 8707836088069808390212) (lf 417827)) (node (lf 532543) (lf 900806794409476126) (lf 532543) (lf 532543)) (node (lf 1843421) (lf 1130534357884059662) (lf 1843421) (lf 1843421)) (node (lf 3522847) (lf 7231790286609372577804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899151881) (lf 3195245) (lf 129752305074196) (lf 4899151881)) (node (lf 11745468587) (lf 702645109854011416) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 963864884029259820) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 1130522264866586662) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 878294296783290396) (lf 118760409858116) (lf 10134659219)) (node (lf 1482805) (lf 963853890657894424) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1008911876090331200) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 1130533263338471512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10330573028832560988180) (lf 92369916100648) (lf 1153029267886997542) (lf 10330573028832560988180)) (node (lf 864792845361676440) (lf 963856089681149980) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288983) (lf 698139315498287116) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345000124) (lf 7674593206973476683784) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229469349) (lf 1135014320561684532) (lf 8560262136579375169606) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 774711499985092648) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 1130531059751780372) (lf 1827031) (lf 1827031)) (node (lf 3277107) (lf 1153011673955860492) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 7969822179145682452492) (lf 1106053)) (node (lf 6641602578041397330052) (lf 107215269232704) (lf 1153040265150922822) (lf 6641602578041397330052)) (node (lf 565315) (lf 7084333443002902364200) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3285391) (lf 8560036929110215540756) (lf 110511187370119)) (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 963864885774172204) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 1071947981182058534) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944596496403) (lf 878297595318222876) (lf 17181474884) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 6346391615862070296604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 9298122889031309770816) (lf 15101206729) (lf 15101206729)) (node (lf 7584211049) (lf 1062977065811017832) (lf 7584211049) (lf 7584211049))) (node (node (lf 101715094462601) (lf 1008898681950724136) (lf 8707800042780114944038) (lf 101715094462601)) (node (lf 417835) (lf 6346436652957855711262) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 738675560435449868) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 7674674271766769500168) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 8560262104693537964044) (lf 1409359877)) (node (lf 15503532199) (lf 963880284506996808) (lf 1153051260938453072) (lf 15503532199)) (node (lf 15369543813) (lf 864783494948585512) (lf 15369543813) (lf 15369543813)) (node (lf 1153045214564909264) (lf 13959299099) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624270987) (lf 3473789) (lf 127553416003606) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7895963151853741735960) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443753096) (lf 9298023799943902789678) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 140749837656120) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268876933) (lf 1008913529384468508) (lf 129756868477016) (lf 10268876933)) (node (lf 9002857884217955877012) (lf 8264898035527627112476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836757) (lf 1135024762163740748) (lf 14832836757) (lf 14832836757)) (node (lf 68727329300533) (lf 140754334695542) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269899) (lf 963864884029186092) (lf 8560262128882793775160) (lf 1269899)) (node (lf 2056363) (lf 8264916051025648255006) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 1062934733606715404) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 9002902895471056437256) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 134149948997646) (lf 11074183301)) (node (lf 2751766537) (lf 7516815427) (lf 9076897090125446414440) (lf 2751766537)) (node (lf 1646665) (lf 1134999473396514856) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 2097307) (lf 1990819) (lf 1990819))) (node (node (lf 94568470126724) (lf 878288798956634136) (lf 114360215797796) (lf 94568470126724)) (node (lf 8781505959233624260750) (lf 7895990173451506008088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415751) (lf 7379562419573154644020) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301511) (lf 864777994370547742) (lf 17181868148) (lf 87421443301511)) (node (lf 855785096216887446) (lf 7895990175650529263644) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 8781316786604770230280) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960982613777399822) (lf 107214061273134) (lf 8781541999571487998020) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 810734801861902366) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 1130511268139532302) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 9076842994153359736840) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1153049057485979662) (lf 11208302727)) (node (lf 128105521160357) (lf 1135030264486920288) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 7379562415175108132908) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1130537657895387172) (lf 15638241445) (lf 15638241445))) (node (node (lf 122889) (lf 1008889885857701912) (lf 107764488110136) (lf 122889)) (node (lf 7583834153) (lf 9298023787849274884120) (lf 7583834153) (lf 7583834153)) (node (lf 1071971074081079438) (lf 963869283820683316) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307833233580) (lf 972891879123910736) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 31337759301653) (lf 1135014319085289502) (lf 8707908128071660404772) (lf 31337759301653)) (node (lf 11511056563710483300376) (lf 9298023790048298139676) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 118211661586583) (lf 1062934733338279944) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 134149546344456) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 963869287243235380) (lf 9076843027138708570180) (lf 1351717)) (node (lf 12953575599) (lf 1134993975838081054) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 10403086356) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 108861046964236) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8560172032700990390284) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 1153052359779008582) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8264925063722461151272) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 11007123492) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 756688309476966532) (lf 3252619) (lf 1153030366190682132) (lf 756688309476966532)) (node (lf 7315234829) (lf 7084261376612771282968) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 1135001672419770412) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 140754334040102) (lf 15638257863) (lf 15638257863))) (node (node (lf 83417800140907063963435012) (lf 864780749122306076) (lf 129755660517446) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 7379409283991684235292) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470512451469747699730) (lf 963880277192048712) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7584194641) (lf 1130538761970434152) (lf 7584194641) (lf 7584194641))) (node (node (lf 119309428007061) (lf 1135014319756378152) (lf 1153049059096592422) (lf 119309428007061)) (node (lf 1548467) (lf 7379454321087469649950) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438467608) (lf 828747552983023628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249042624) (lf 7969876220142187741192) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 81373390077966) (lf 2483134469)) (node (lf 1384489) (lf 109962102440008) (lf 9003056061838852423768) (lf 1384489)) (node (lf 12027736550504451858498) (lf 8265042157312772997160) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925349) (lf 14496784472) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3383707) (lf 17181098006) (lf 42333143932939)) (node (lf 7449468967) (lf 6420241640352802766872) (lf 7449468967) (lf 7449468967)) (node (lf 1663115) (lf 900815590502498350) (lf 1663115) (lf 1663115)) (node (lf 128108541542568) (lf 1130512371275055172) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12147990677) (lf 1134996726765027356) (lf 17181638744) (lf 12147990677)) (node (lf 16577405107) (lf 6641602571436743295004) (lf 16577405107) (lf 16577405107)) (node (lf 16443482309) (lf 1008923971792142422) (lf 16443482309) (lf 16443482309)) (node (lf 139104664461493) (lf 5460875831733246869512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606868) (lf 1008913530458210348) (lf 1153040264211398712) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 7084333437505344225310) (lf 4362575925) (lf 4362575925)) (node (lf 12765570287955020955674) (lf 1098963530625744908) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 8707800026287440527368) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1153012773601722382) (lf 1006706695)) (node (lf 57727112224777) (lf 138551552344140) (lf 1153055660864077932) (lf 57727112224777)) (node (lf 40136939708425) (lf 783720898263105580) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 878297595049787416) (lf 134151425392676) (lf 25840603750407)) (node (lf 385065) (lf 7084360455804573614104) (lf 385065) (lf 385065)) (node (lf 16040730823) (lf 864790092018352180) (lf 16040730823) (lf 16040730823)) (node (lf 68727060930605) (lf 936857584546742342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118207768879239) (lf 86866519416862) (lf 8560036937906308562980) (lf 118207768879239)) (node (lf 1107989974287171734) (lf 7084360458003596869660) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215151174) (lf 828747552714588168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 7305586267904576503816) (lf 7986683961) (lf 7986683961))) (node (node (lf 999903581552459926) (lf 1008913530592428078) (lf 8560226106682844512324) (lf 999903581552459926)) (node (lf 16980091061) (lf 7896071241543333707806) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1130517865209397262) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 1153051256106614792) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1153003977911222292) (lf 13355835527)) (node (lf 1044936279962468516) (lf 5829873772398985314328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 864785693971841068) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 1130504672680280102) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435924489) (lf 1134996726496591896) (lf 127555697705016) (lf 5435924489)) (node (lf 1466419) (lf 900803495874592792) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1135006070466281524) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130533262801600592) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846103) (lf 810740302842593320) (lf 1153055656032239652) (lf 48932092846103)) (node (lf 12953526441) (lf 900805694897848348) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002144061571270) (lf 1098963530357309448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585126035516) (lf 7969732104954111623176) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 88255274378863047984037892) (lf 1008905279020490804) (lf 1153055658179723332) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 1008893185466564638) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 1130511268542185492) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 129751768203276) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 7969885229540465754124) (lf 1597575)) (node (lf 10847144907794660253730) (lf 1135012667535654947) (lf 8707836094666878156880) (lf 10847144907794660253730)) (node (lf 1613893) (lf 810740297004122152) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 12349300792) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 900812294652502150) (lf 3449251) (lf 8707908119275567382548) (lf 900812294652502150)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 7896017207143898185774) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1130517868027969592) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 900827138327379996) (lf 118761215164496) (lf 10268876947)) (node (lf 134702591025317) (lf 711654510547943452) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 1130534364192292972) (lf 7852679251) (lf 7852679251))) (node (node (lf 972878684850667668) (lf 810742495423397932) (lf 7674728341350577111096) (lf 972878684850667668)) (node (lf 1564851) (lf 756691606333358110) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 891797947766325260) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304157438144) (lf 9002893888271801679880) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 101164599672846) (lf 4630814725)) (node (lf 57727112241189) (lf 1135017070347386952) (lf 9003074076237361938520) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 1008898681950797864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 15838961772) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3539327) (lf 8707800033984021921814) (lf 42334217805837)) (node (lf 131403384971431) (lf 7895981166252251250712) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 95665028431918) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108407095464) (lf 972885282054144068) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 47830836387863) (lf 774708756708950046) (lf 135255500439656) (lf 47830836387863)) (node (lf 12416508055) (lf 7895981168451274506268) (lf 12416508055) (lf 12416508055)) (node (lf 1098999269854691524) (lf 698134917183275016) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974963) (lf 9002650693891923230728) (lf 974963) (lf 974963))) (node (node (lf 846763051944411276) (lf 1135001672419213347) (lf 1153051259327840312) (lf 846763051944411276)) (node (lf 4094074925) (lf 8264925058224903012382) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 698139315632504846) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 1153035862943596552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 7969885230639977381902) (lf 1543626759)) (node (lf 57728185999369) (lf 117660831318102) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 9297942734051098345516) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 972867689868099620) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 864774695835664408) (lf 114360350015526) (lf 96217938911367)) (node (lf 925743) (lf 8264952076524132401176) (lf 925743) (lf 925743)) (node (lf 16040681671) (lf 8265042163909842763828) (lf 16040681671) (lf 16040681671)) (node (lf 68726792233005) (lf 1130531063107223622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429642899) (lf 1008895937332641822) (lf 8560118002699601379364) (lf 14429642899)) (node (lf 35737953542169) (lf 8264952078723155656732) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038389123694614) (lf 891797947497889800) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047159865) (lf 101164197019656) (lf 7047159865) (lf 7047159865))) (node (node (lf 303139) (lf 1135002774548742190) (lf 9076734940747651481668) (lf 303139)) (node (lf 1564735) (lf 900806791993557022) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 1153056753664835592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3309929) (lf 114359142055956) (lf 1122313)) (node (lf 1044936279962452104) (lf 6641530511643681980440) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125765) (lf 8265042159511796252716) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1130512369261789222) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 711654507528044572) (lf 17181376568) (lf 1543675923)) (node (lf 16308936883) (lf 83570400526360) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 900825486107148352) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 1130538760359821392) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48932092846089) (lf 900812289282998307) (lf 7305793449980110340134) (lf 48932092846089)) (node (lf 106115288703129) (lf 85769423781916) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 140747891343368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653501) (lf 1153011673687425032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119098552453) (lf 107214464221236) (lf 8781587036667273412678) (lf 95119098552453)) (node (lf 141300197728441) (lf 6641602578033813061672) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321431) (lf 1130517865612050452) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 6789140486433576091660) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 8707800028486463782924) (lf 1335443)) (node (lf 11745435815) (lf 109956263641123) (lf 9076843033735778336848) (lf 11745435815)) (node (lf 97926681079912863791333380) (lf 7379562412976084877352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 16845930564) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5033287691) (lf 3375485) (lf 107762206408726) (lf 5033287691)) (node (lf 1062952877763674276) (lf 6641584554839210524696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7969930299079227113608) (lf 864786791067549742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1130533261190987832) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 963856087936163868) (lf 134154378182736) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 6641584557038233780252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443400389) (lf 9298167929425630068808) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 900827139401121836) (lf 1153030368606601272) (lf 253979)) (node (lf 1466539) (lf 7084324430306089467934) (lf 1466539) (lf 1466539)) (node (lf 15101272217) (lf 972862741059141644) (lf 15101272217) (lf 15101272217)) (node (lf 3219847) (lf 7969885227341442498568) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 118756785979406) (lf 13221568645)) (node (lf 31338833174537) (lf 123151745384515) (lf 1153056759033544792) (lf 31338833174537)) (node (lf 15503909063) (lf 963862686750916648) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 16375832692) (lf 1990891) (lf 1990891))) (node (node (lf 85771370446980) (lf 734172511369134104) (lf 91270471270436) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 6641611576436974796824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 9298122879135705120814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 1062957274601717828) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777027746147745798) (lf 878297595452440606) (lf 17181802604) (lf 10256777027746147745798)) (node (lf 16577355943) (lf 6641611578635998052380) (lf 16577355943) (lf 16577355943)) (node (lf 1098999269451923604) (lf 698139315229851656) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880279) (lf 6124985639985762959368) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414155484147122316) (lf 810743601377476654) (lf 7674737355146901635140) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 7379508364282998194206) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 9002983960264349253640) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 1153035863346249742) (lf 4764917767)) (node (lf 101716168335497) (lf 123156241973344) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 7896017206044386557996) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1130533259848810532) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 83567984533528) (lf 130853024677926) (lf 783713206178758790)) (node (lf 532525) (lf 864774696439644184) (lf 532525) (lf 532525)) (node (lf 16040648847) (lf 1008905279020564532) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639725) (lf 1130534361642156102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642887) (lf 86868935335966) (lf 7969885242734605287460) (lf 14429642887)) (node (lf 3825639449) (lf 864776895462899740) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 972862740790706184) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693417238545760312) (lf 118756383326216) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1351843) (lf 878307492533633076) (lf 8781623064364780814404) (lf 1351843)) (node (lf 4228243487) (lf 9298059819944828796958) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 1130537656418992142) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 90169349013516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899282953) (lf 3244397) (lf 134150351650836) (lf 4899282953)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1008900880974053420) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 1044926383417786406) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 127556503011396) (lf 12013707411)) (node (lf 31339638464533) (lf 9298122867041077215256) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 105560633081920) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 1130534362850115672) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988168) (lf 107213658619944) (lf 7674737338654227218470) (lf 10330573028832560988168)) (node (lf 516157) (lf 9298122869240100470812) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 1130484879725854732) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513899808129212) (lf 7969741112153366380552) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905424130181) (lf 900825483422752832) (lf 8707836089169320017990) (lf 125905424130181)) (node (lf 140750441922748) (lf 7895981175048344272936) (lf 140750441922748) (lf 140750441922748)) (node (lf 14967038111) (lf 1130533258775068692) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 7674593209172499939340) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 8707691942095406694412) (lf 1138821)) (node (lf 8412526040113757855906) (lf 963875879145463872) (lf 8707908146763358076998) (lf 8412526040113757855906)) (node (lf 581699) (lf 7379481348182792060968) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 882790749182656534) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325701) (lf 3309935) (lf 8781478922788425629716) (lf 92919001325701)) (node (lf 3020251149) (lf 6346391613663047041048) (lf 3020251149) (lf 3020251149)) (node (lf 119311039013061) (lf 9298122878036193493036) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 1130534359494672422) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 810737553593761820) (lf 114362497499206) (lf 29139004465171)) (node (lf 93091568025198314593222676) (lf 6420178592157042720796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15034097864) (lf 1008911877164236864) (lf 15034097864) (lf 15034097864)) (node (lf 7584211025) (lf 1130533264412213352) (lf 7584211025) (lf 7584211025))) (node (node (lf 119307280507017) (lf 1008913530189774888) (lf 1153035864956862502) (lf 119307280507017)) (node (lf 417819) (lf 6420223629252828135454) (lf 417819) (lf 417819)) (node (lf 53332287234073) (lf 1130493675819008012) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014103650366) (lf 1153022668803866632) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 8707836057283482812428) (lf 2483101701)) (node (lf 11745419399) (lf 1008916274136809539) (lf 1153055658985029712) (lf 11745419399)) (node (lf 1026930679425286276) (lf 9298023796645367906344) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214430691536) (lf 13959913552) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 129752439291926) (lf 7453250302387237781643)) (node (lf 1433647) (lf 8264898033328603856920) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 900815588086579246) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 140754334187576) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12147957909) (lf 89620667564060) (lf 130856380121176) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 756690506821730332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449541) (lf 123152819290188) (lf 16443449541) (lf 16443449541)) (node (lf 16980549875) (lf 76974940848136) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286173) (lf 963877534184423468) (lf 8707836081472738623544) (lf 1286173)) (node (lf 2056347) (lf 774706004842872862) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 1130533258238197772) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 1153030365385375752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 135249460641806) (lf 13221666949)) (node (lf 7046766629) (lf 13087146060) (lf 1153055660595642472) (lf 7046766629)) (node (lf 44535120453701) (lf 6641611587432091074604) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 2097403) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 774708756306296856) (lf 118758262374436) (lf 1171471)) (node (lf 4362461229) (lf 8264925054926368129048) (lf 4362461229) (lf 4362461229)) (node (lf 16040730827) (lf 864790089602433076) (lf 16040730827) (lf 16040730827)) (node (lf 68727060930667) (lf 1107993270875504708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 17181884534) (lf 10671562903)) (node (lf 1107989974287270054) (lf 8264925057125391384604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65426915254295) (lf 1130493675550572552) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 1153002877594271752) (lf 7986913337) (lf 7986913337))) (node (node (lf 86441664369572064459407374) (lf 963877534318641198) (lf 9002902928456405270596) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 9297969747952281223198) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 891797947900542990) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 1153049057083326472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 1153051256509267982) (lf 13355786375)) (node (lf 128104447385737) (lf 138549404860528) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 864785691555921964) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1130538757407031332) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435940873) (lf 1008913529116033048) (lf 108863999754296) (lf 5435940873)) (node (lf 925737) (lf 900803493458673688) (lf 925737) (lf 925737)) (node (lf 1071978771065159822) (lf 9298122882434240004148) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 138554371817644) (lf 1130522267685158992) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 48929945346069) (lf 774711505823563816) (lf 1153049058962374692) (lf 48929945346069)) (node (lf 12953526453) (lf 900805692481929244) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 1130533257969762312) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585663037532) (lf 135249057988616) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 29140078370853) (lf 963869282075697204) (lf 1153049061109858372) (lf 29140078370853)) (node (lf 12953575583) (lf 8265105202209998159902) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 738675560972320788) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 114358605185036) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 9002893890470824935436) (lf 1138823)) (node (lf 1368103) (lf 1008913531800387648) (lf 1153055658313941062) (lf 1368103)) (node (lf 1630403) (lf 783718701655769128) (lf 1630403) (lf 1630403)) (node (lf 123710025179345) (lf 16845668388) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 900803497552822404) (lf 3375481) (lf 8707800032884510294036) (lf 900803497552822404)) (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 7084360467899201519662) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 882806692436803640) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182836929063844724740) (lf 864776894858919964) (lf 134153707094086) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 711654508132024348) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761491) (lf 1008916274136842312) (lf 1761491) (lf 1761491)) (node (lf 7584161873) (lf 140753058881640) (lf 7584161873) (lf 7584161873))) (node (node (lf 119309428007049) (lf 783720904101576748) (lf 1153051258119880742) (lf 119309428007049)) (node (lf 1548459) (lf 756691603917439006) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 1130504670935449612) (lf 15101272279) (lf 15101272279)) (node (lf 141304157438144) (lf 8560172030501967134728) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 1153002877996924942) (lf 4630618117)) (node (lf 2751782949) (lf 109958679560259) (lf 9076843038133824847960) (lf 2751782949)) (node (lf 12027664485213765386246) (lf 900812291967615016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990885) (lf 16846094424) (lf 1990885) (lf 1990885))) (node (node (lf 3020136461) (lf 3408255) (lf 7305658333195195957270) (lf 3020136461)) (node (lf 7449468943) (lf 6641602569237720039448) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710733) (lf 9298059828740921819182) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 936856485035114564) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925125) (lf 1134992876326379548) (lf 129757942218856) (lf 12147925125)) (node (lf 12819308711) (lf 7084324429206577840156) (lf 12819308711) (lf 12819308711)) (node (lf 14832672917) (lf 9298167937122211463254) (lf 14832672917) (lf 14832672917)) (node (lf 16980549813) (lf 78074452492296) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020038606860) (lf 94568939651116) (lf 9003056044246666379320) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 7379481342685233922078) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 8781587002582412951560) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1153022669206519822) (lf 1543577607)) (node (lf 3825541129) (lf 1008923970718318659) (lf 1153056760912593012) (lf 3825541129)) (node (lf 48933703852103) (lf 7895990184446622285868) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 1130511269615927332) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 135250937036836) (lf 96217938911371)) (node (lf 7583686697) (lf 7379508360984463310872) (lf 7583686697) (lf 7583686697)) (node (lf 14027382927) (lf 9298023803242437673012) (lf 14027382927) (lf 14027382927)) (node (lf 62129722466349) (lf 1130517868967493702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429659287) (lf 107212987531294) (lf 8707610890496253411364) (lf 14429659287)) (node (lf 1107989973884518550) (lf 7379508363183486566428) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103366625961301253300994070) (lf 1130504670667014152) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 1153003977105915912) (lf 7852597337) (lf 7852597337))) (node (node (lf 999903581552459918) (lf 95668451278894) (lf 8707800059272789360708) (lf 999903581552459918)) (node (lf 12684992669) (lf 8265006123018195828766) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 972862741193359374) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 9003083039456151584776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 90169885884436) (lf 11208417415)) (node (lf 1044928033423917192) (lf 6198808653873847435288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 9298023798844391161900) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 882796796832153638) (lf 16443547813) (lf 16443547813))) (node (node (lf 663565) (lf 1134990677303123992) (lf 129754720993336) (lf 663565)) (node (lf 11289920812058490978322) (lf 9298059816646293913624) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750395977) (lf 900825483691229248) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 1071971070926241872) (lf 7584210991) (lf 7584210991))) (node (node (lf 31337759285257) (lf 878300894658461736) (lf 7674674288259443916838) (lf 31337759285257)) (node (lf 12953526425) (lf 9298059818845317169180) (lf 12953526425) (lf 12953526425)) (node (lf 8191327264458147414166) (lf 1130537656016338952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 8707601867903835865096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 7969930297422576746566) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 9298167906335885885470) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 891797948303196180) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 134149814779916) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 8560181039900245147660) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 8781623070961850581072) (lf 88859811084653856798556166)) (node (lf 42336097181701) (lf 7896017203845363302440) (lf 42336097181701) (lf 42336097181701)) (node (lf 141302345474265) (lf 16845832248) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 900812294652502148) (lf 3506553) (lf 1153049057888632852) (lf 900812294652502148)) (node (lf 130304812884133) (lf 711652311524687896) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 8264952088618760306734) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 1130522266074546232) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 85767007789084) (lf 127557308317776) (lf 99516339626131)) (node (lf 134702591025301) (lf 9297870667660967264284) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564352197) (lf 963880278936961096) (lf 14564352197) (lf 14564352197)) (node (lf 16577896691) (lf 1130537662727225452) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667656) (lf 878300894926897196) (lf 8781532985775163473976) (lf 972878684850667656)) (node (lf 1564843) (lf 9297915704756752678942) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 1130512367516958732) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 9076680864566774104072) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 107761669537806) (lf 9463472261)) (node (lf 3825541159) (lf 117653516156995) (lf 1153051261475323992) (lf 3825541159)) (node (lf 14430052551) (lf 92366493548584) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 16846258284) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 98966985793588) (lf 1153035863883120662) (lf 95118293049483)) (node (lf 131404458746023) (lf 8264916047727113371672) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1135002771931103278) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1130522266879852612) (lf 1925227) (lf 1925227))) (node (node (lf 47830433718279) (lf 774706001822973982) (lf 17181769832) (lf 47830433718279)) (node (lf 16577405095) (lf 8264916049926136627228) (lf 16577405095) (lf 16577405095)) (node (lf 990910679371776148) (lf 1130480481410842632) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974951) (lf 1152999579059339272) (lf 974951) (lf 974951))) (node (node (lf 990878240020267148) (lf 1135001675037114412) (lf 1153052358839484472) (lf 990878240020267148)) (node (lf 4094074909) (lf 783713204097630238) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 10403037198) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 8560262102494514708488) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 1153030365788028942) (lf 2617368583)) (node (lf 101716168335525) (lf 1135024764781297750) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 7084360466799689891884) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1044925283906158628) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 878307490654584856) (lf 118758396592166) (lf 10671480967)) (node (lf 4362444841) (lf 810731503327019032) (lf 4362444841) (lf 4362444841)) (node (lf 13624729743) (lf 900818889037381684) (lf 13624729743) (lf 13624729743)) (node (lf 110016824881924623630630988) (lf 1062958374113345606) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546503) (lf 1008893184392585246) (lf 8707691955289546227748) (lf 10671546503)) (node (lf 4362543157) (lf 810733702350274588) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 1130512367248523272) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825560) (lf 107761266884616) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 319523) (lf 1135014320159031342) (lf 1153035866970128452) (lf 319523)) (node (lf 4362592303) (lf 7896107270340352737310) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1062934733740933134) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 78074720927756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666164743) (lf 3342697) (lf 118757188632596) (lf 22541666164743)) (node (lf 3154485291) (lf 7084252369413516525592) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 900814490990870572) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 936839992360697894) (lf 7986815079) (lf 7986815079))) (node (node (lf 5570207763) (lf 878288799225069596) (lf 108864805060676) (lf 5570207763)) (node (lf 1466515) (lf 1134990677303197720) (lf 1466515) (lf 1466515)) (node (lf 6510223437) (lf 9298059838636526469184) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 140754334384208) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330428896601853558792) (lf 900827139132686376) (lf 7674728331454972461094) (lf 10330428896601853558792)) (node (lf 101716973658265) (lf 1134992876326453276) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076798001593970114710) (lf 140754333794312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 7231871349203642138632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692598437) (lf 1135006073083625524) (lf 9002947965552190685254) (lf 125905692598437)) (node (lf 106115624304824) (lf 7084324435803647606824) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 1130522263658627092) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 7969732107153134878732) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 8781587004781436207116) (lf 1597587)) (node (lf 96218610196615) (lf 109956263641155) (lf 1153049061915164752) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 864783492532666408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714764496) (lf 13288128539) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597722763) (lf 3391869) (lf 108861718052886) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7084306412609045069848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 7896071250339426730030) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161865) (lf 1130534360702631992) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339658901) (lf 963877533110681628) (lf 135253889826896) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 7379454319987958022172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14161584277) (lf 1135017065582559304) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 140754334629998) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 94568939356204) (lf 7969930289725995352120) (lf 1286299)) (node (lf 1466523) (lf 7379472335485979164702) (lf 1466523) (lf 1466523)) (node (lf 14564270233) (lf 1130522263121756172) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 8560181037701221892104) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 127552879132686) (lf 10000375941)) (node (lf 57728185999399) (lf 123158389325900) (lf 8781713156148537688168) (lf 57728185999399)) (node (lf 14430036103) (lf 9298122875837170237480) (lf 14430036103) (lf 14430036103)) (node (lf 1925315) (lf 16846323828) (lf 1925315) (lf 1925315))) (node (node (lf 94567463469188) (lf 702645109250031640) (lf 101166076067876) (lf 94567463469188)) (node (lf 1071952929991475342) (lf 7084333434206809341976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 1008901981559586862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1130533261996294212) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301523) (lf 810737553727979550) (lf 135255903092846) (lf 87421443301523)) (node (lf 16577355927) (lf 7084333436405832597532) (lf 16577355927) (lf 16577355927)) (node (lf 1098999269854576788) (lf 698140414741495816) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 878300895061114926) (lf 7969885260326791331908) (lf 1302559)) (node (lf 8389107741) (lf 810734799445983262) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 9076770936559321677832) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 8707836058382994440206) (lf 4765048839)) (node (lf 128105521160359) (lf 123152819290179) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 8264952087519248678956) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1071946881670430756) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739465) (lf 107212584878104) (lf 134151559610406) (lf 1006739465)) (node (lf 7583834157) (lf 7896071238244798824472) (lf 7583834157) (lf 7583834157)) (node (lf 16040845455) (lf 98963563315252) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 107212987826206) (lf 9002902910864219226148) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 7896071240443822080028) (lf 4362543145) (lf 4362543145)) (node (lf 119311441649815) (lf 1130522262853320712) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 900827139937992756) (lf 9002983993249698086980) (lf 1368227)) (node (lf 516143) (lf 963857187447865374) (lf 516143) (lf 516143)) (node (lf 15101304989) (lf 1130538755930636302) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 91268860657676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 135249863294996) (lf 40134926082057)) (node (lf 15772000427) (lf 8264843990133075312664) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 94565516804140) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 1130531060959739942) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 129755526299716) (lf 14161207443)) (node (lf 64325255864357) (lf 1008889886931681304) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 1135012667535753280) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 1130537661385048152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560971784) (lf 963862690173468712) (lf 7969885243834116915238) (lf 10330573028832560971784)) (node (lf 499739) (lf 1008892085954936860) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 698140415009931276) (lf 5973401673) (lf 5973401673)) (node (lf 9335178535360133824700) (lf 8707610875103090622472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413499013) (lf 900827140743299136) (lf 8781623065464292442182) (lf 99517413499013)) (node (lf 140750441922744) (lf 8264916056523206393896) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826975) (lf 1130538756333289492) (lf 1826975) (lf 1826975)) (node (lf 3424565) (lf 1153012773467504652) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p38779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f5e1558216a7ab1ed49e9c807105248e2341c4070d06150c21953d1a5aa208a2bac5750fe54f3e42c87f0a79b4cac43853cb855a085a9e4c4050cb2107a2bac807105210c22b9c5730b7215d29e3c59326054f16341854b08654f0e04087b390b21eca9e0c18700c6024a1a6c69700ce110a1a5c34b072a0d329dfc03726ed4ef633086b0a62b075498a53b783ae4eda9ddc55f08854ee6002815ea76f19ec02d8218a76b09a424c8094864f07e40978323864e0e3419153b3833a17ac1f0878524d6070a9d8c5fb086e15b29d7c5db275b17d430f53ab829217f42b853a98242178c29c53a78bee188a9d2c4890cc61aaa9d1c3b3075a0ebc63153a1a74241c40b890eaa74305bc0ba9076a73f4e7c9d090c9049243b29d0c24d04aa42fa9cfcf5f1eaa092c7a8539d83ba0104102539b86c60d7c566539981f604c2375c5db0b36187a373c6eb0c5a1b9a9cbc4e909c2029406e53958ce208329c9c5e3036d147e28f85caa723027c05d538f8e2e1cc29c6c7170cda1cc20e7c391071617e40e7538b81a20082199c333065a0ea29c4c5db0c3d4e1e1f48344a70b03ec0af53838c5618b437d53818b7a138a0ddc19f037521de4038876a6ff1e6443841ed83aa00b414781ec8377178c0dd537d825a0c829bdc09f01b94de62fd85caa6ef027c05f53758ebe1e3a9b9c11926d94b7e1f292dea6e316bc2d984e0a6df176c98b4627871e0e5c1fe46258c4e16bc312536d8bc6496296cc3ed25b14dae3a083430add4da619c856ea6cf067c0dd53658bf2187a9b1c09f01794d860d2819f01794d7e0f0827d00414d76932837902614d6e1f283f690431ebc3ccc799104210c29acc0130c8d48e63438431880e10c28dcc0470a7146ae8dc87510e9e46aa8dcd1b90eaa48e29abc40700be10ca9aac05100be3e929a9c2f1075146963a3874523494d460ef86950c8d4d3e2fb84e2a69b097434a806504554d2e03080a28fbf1f7c9a4c89b0f611fde44687f6a68f1a9c10b93458fd221c29a1c0ef1fdd4d06779933f8e863bd299ec46b08a2355a99dc27b05754ce61e192f8a66f018427153358c8e1d8438d85caa667199c3b786e0a6631a2435641f183aa4b2c0f8489391461d643d4c7a911254cbe2e88766883b101420e4fdb805a00d47ed442d880e10b2996c7dd265722644105329a652436411790c8a653091c11d90bca64f07540f6532580c6023a28cc5190b954c8e030806709c54c861dc8768a63f1a24355531d862e14da98dce411c5a1d247185319880a193c22e841ca62f17dc30f531585fa194401881ee814709ec05180dca6274c4c07780e120754c4e7eb80e91fcd0316397877a8183030400380c4a4f30fac93c53118e561c9c323479d8e721e022d4c3bd0daa1db2261c86310ca203a0e6c1a1039912f625e85a90985100696787d487ff077401d866f062a098c105409788020e2c1ff4095812e001404a479b80061e743cd530f814202fa986c5670b954c2e30493098f0e4c1e455885a8f8722543e153058ca207b2981c50f0ae14c062ae84428a5b147429685caa5ff0be41d452fd85e20d1a400c88510014bee20681dd0092008297cc27b0535220644c88808997131426585650b954bde6ed8dd90b954bd69788872a5e719c40248426903b216440e52f191361f7a3f3c0fd07511e9e3d387e6814f069405352ef816202cc59c52ed8d261a6c15e52eb83ea0082971c4cf099a0b023d6c7db0c121eb443347d1a5c61f42974c6ed05814b9e33586e48f9b177c3e652e5879e06e2971c8ad10b54b8609581190041049608a812500414b7e13d82c08373178c0dc52dd86a20fe296dd2d10c114b662ff81a101b6073a96bc3c507f94b360cf92cc9037043c40d87b9910a1ee243ec88d10f91df63af877ca5ab226c40b483f915a20fa969c7c710b94b4644f885c908f219442352cf8f52210a961c19f25854b361e281baa597207442c87e4a5930f0c950484b902e226c42552c38bca4b0a963c27b25254b1640b889b10e54b0e1e981baa5831c8c1dc876aa57f09ec15e52bd8d161aaa95dc6610e6218dc35546b58d6a1d3c3a890ea8d6b43b43a991228d671acc31586b4a57343c4894875522654ade3d588a6a56b02a436292a0a51b0eec94652b391562272958c8af255f227c94c52ad87860fda94cc3b725314aae1bc83f6a5530dd493152a7869e4a961ce82c4a54707840f183a8a54309ec150529f829e064a94ec2e905ba31da94dc7450e86448a94cc5d90e461daa94bd28507e54a5640587c791421f1a949c1f307920a6a3fec8a10ff94a4620884130b954a3e081871f0a714a362ec86cd0ed94a2e178928984f60f241d45287833617640d65285913e202a941c36106ae2b3a940c3cb023e496293fc371032d49f62ec876aa4f7049c0cc52798342051c0e652778fba1fa644c87e890231eb440848698f3221a4314527581f60082939c1a1039d49c62878538913f228444f526f901249b645687d0a4d722cc3ecc8650fb122ae45688aaa4d30fdc933c38d068d49961b9926387820fda930c3c90539497e45588ad10111f361e781ba8f571eac3e6525da03a1c0480f525b87a617940dcc19f024206e292cc19f0371495e0cd85d3076206b292ac19d0bda0f640e1460d81160662305c60d0b4a182a929c6c30746172a928c4ab09c1) (ReplayFast.packedGroup 6 0x5296343805f055a4692a51c033083522b615c88aca8b351649e2451b8a4a146aa50c36f07ed527e1f183f8a93b181c3fa885ca9370bc418e46b78d6e1bd2a4cc2830c8d525e0808020a7a34f449f854958c6a1b82a49c3e707f952462c4857b15f5523e1f3888ca91b1a24a45c65f0d594c6625893188ef317743bc5417a69a505aa44c7c724ad0c5e18b8534a90f0f941fd54858bee1baaa41c5db0a6d4d16a0f870f268952063f48218a8ff21c4a3ed32b247151dea3b9030a78b00bc9e2547b8e2e50ea962d2c5083151e61558216a8ef03a48625475807a109aa39c68b0d6151c61e29258a8df0f9c0e4546d80664f22a35c4e728d3028405e546784c20194048514d8d1650528a4d14d22aa08ec8a45465a7a210caa31c5bb0c3d5186213866d0a711e6e04d879aa8bf019c442545d807a5112729ce511ca6172a953c3e9254d516e2ff81caa8b34b149ff5345a68a4ffaa2bd3ff0c9e00cca2ac87328a74b5420f54458cc6109aa12c4ad09cd507e02b82ab0cf6085a9ffc64f0d4d4f5e3498442a79f4f3c9ec53c589664c629b5c059257146968d29238a68f19a421353058b72170427152b9a4721a1c15591a4a4a717e493941b78bbe06da8d2c8290fe6085a8a6c251046e4532456c69504552286019841e9137176c9d348998f72000a44ac15f07d622362ff927291171a6c22148858d1a110a43dc16727fd21be206887a90db1a649b5486b8cf64d1a432c64b2849218e35e933290b31d8c92946b58d6a4ae242bc701283d215602893d690a7101c9e2484f8e864692426c1d5260903163af80c48f3b17bc3ce41ad833606b20e2c19d038907ae0ea81ea83d307540f441ef83aa07ba0d7c19b035d06c60cd81b08353066c0d441ab833606aa20cc4050831106e202841a8843101421041c7833a071a0e1c19d038507060ce81c08437075c10d421383ae084a219c4070865085e0eb8216842b075c10a4435880e10d2409c46128891f6e40987da8f9f204c3e747f990ca1fe241cc86510c520be4328838900f219441747a5900e1e923dac8070f691e8e42c87a2904f21644134837911620da416c88b10591ede44587b69057225441547ff912a1ffa3fac8a10fe90e264508388906b228441a47fb915a1fea286c8850a191e8644287a0895322342544279911a09e241dc88d10750bbe44d82ee8f2f22643cb462990de18a241ec86d0c5120c643586288b5b215c2d6480590a616b23fdc84d0b591fe642a85ac8feb213c2d6450d907a1432254c83109510e26402838885df1fe417747a18ff60bba13cc7f504f1000e3d080028f3f1e7c00147978f2e000a3d1c7a300051e963d28002a727067c9c953f180b24fc29d7c58f275d4ed60c793b4a7b3017c9ec434d881e0d329cac1dd272907b632b81eca473017c91c4fdb80623f6a98ac24b262951461f292ac8f9b067c3e641018346040238ec7610e3908ae0ef822a836b067c0da41b7833e06da0dec19f037908360ee820c84170774105420783ba081a104c1dd04111b0e3b186c28ef71d7c3bd47798ebe1de2221c40f088508160ee8204839706840e541d1834207420e4c1a103911dfe3af877ea4fb0efc93e4427881a109aa10c69728414bce20692f2a89f0e741cb8346a89b008431c822aa897143c2b65449827e0082152c4ad0b950a7e14f838f0549511e230942ca88b00cca1654438262005c05d534784764d1aa20c483081e15741a6543f8d7a1b829a6c5af0b66138a945c669061d0ade1f4928a856b077c9a682b5056e50f23f9c8070fe550961289424a87b0ca41d4543b8d221d029a3c1d7055a1c149a35439a68a1a9a928c6bd24a115d633c8574a61717ac9855437a79a1a9a297c5c10aed147e297851ea86b075c1588216883f101420f421983ae0862a19c679086150c60128171010150be0698020a797075c9e5542d880a193c20f48518a9a210e2d68843112a2142a15c0a10b9550a632786750e0a1a9aa13c6bf0b9521de43b87b4a84b1c2c353541ba69202029fac189283515a62b493f4a8471fcc314880710dd4eee03893ba8a37146c2e544db89b6172aa10c40f00e215ac221487b808e109a274c89b10f5139627285bb09d1220e4468882a83f0a3432a84b727f950760c5941b8072024aa0cc6f511131fcc4038888900722b44018388a7c31a349f053d783ae08e49eb54178bee1872a0ac7170e81504e32f93e4a8231ed44038829085f101c217540f8316503601c808ea7a7017c9e993d88a7f0604049453b8a7616c429f468380be1a0a9e9d3d30fe5502e33094098d161ab29f3c5c10b7615b240bc8171136017c9f354078d0e017c2ba5405871e0aeaa01c3e3068a0e341fb54018d1e09849f4c49127d14ffe01980f5083e04f440a87bb91321eea187c40d0086109a185c30f06160ea2341c683279e1a129ead3d501014ff635c86daa7f703d409e53bb8d1a103c24093baa7f318e431d8020a7ef0cac1d453cfa79e209a9f0c66327c14fd62b185caa603103c345848126014fce33f86f4a7e319fc21853ef80a610c21a0c71907510cf619e834107514fb619883a8a7d71a3423b93e98cc61ac29f3c82324714f9635e86e4a7c70ab437a53e188ee1aaa9edc40527b54f7e3e387d2a6934d2440b53dd80524f229edc029083d1a160eb868504314f660eb86870431)) (q (ReplayFast.packedGroup 6 0x10340cf9661051a598e4d080b111fd59866c88d951b0a1954104822d04b2096c69a8da100521194385867928a9597e0d181a51322263c010565d85163612b2dc1a503464bec6c8803b008a34d46bd846528ad59662678d94838304d40e040c58bc20f3406255398d3601cca9c5657862a081ab2ac0b5035d594e33486670a6959460f081df0575593e2f180a5013e172c1c99366ac9b174cac8564ba58600fcb08564982a6056401056478bd6066c2e987f4ac8b143c2c885368e5b0a0416047298e521cb4323564387d617f40ad81ccac8317f40a481ccac7f0fac0ab81c8ac7b174cb14563b8ba658a49698606ac73174cb149637a5a61822b1ac5c10b7615c2b19c1c52c631f44303562f8b265872b16c8ab24da0f84afb81c50dda031c275452f8bf614bc275562b8a1e17ec21b8591276215bc9d9c73302664ecab14c3bb015e06bab13d1cd1f5611348f85625843a0afab11c3d30ef5071e1f081c6abbb1794aee56118bca58428a7cf6f22ca09048a756138cde0832161c5e52c250afe1618397057d58860909392abe70f2caf945a98b9e56742d4561f843a0d2ab0ec1210a6d586e10e9619a89e0af2b0bc8110b5958562ef9280ac27047cb08c3d324b157be2ee95eeac1f02a40da560d8ba24b02955c3e52555582e01c80909e9b0f1c3c48f4cac1317dcb03c59d0c4158161e3877cac071a8461856018b6215c2affc3c5037157f63918758abf750844458346abf31bbcafbc3e10be61e1a183c3b503ce0d6c18355f5895a029aaf9c11f036956a608195a8abe30f9495455ef8f121df2af6c5d50ed957ae29595a0abd30f04abf55e78eb2560c3c241c7a4d6071aaf2c0c725d155ce2ed9572abc70f149b655e1a61e146aaefc21d05794c863919320abbb0f4c3be55db8baa16a2aecc3810609575e2fa8622abab089c9c355b78bde56daae9c71f24f9574639c95cf87b61e12a50c3e3294157364238550ab970db41fb55c983e60c72ae3c6ef0f0d571639981330695570e3c68624ab8317743bd55bf905e12e2adec5df0f9a496401f80b702220082ad8c3b92b6156ee3368426ab730bdca6955b78e721e12adac89d258156ce335820aab630c143ff88a30ed556be0f9831eab5b0f0cabf55ab8a1e15baad4c71f0641569e2cb9316ab4b049c19055a380d6008231ec62f0c7956862fb8620ab3f176c311559d914e20e4301559b8bf249e2accc57b0c15565e1f087852b2b49ac0e2559391561e12ac8c1090359563e44f92c0ab1b0fdcac5c397053956260969258ab0f1b545c15585a5661daaac1c7a9116156063fc88b2aaff0f941fe557d8bbe51c2abdc5b90a6955ce2fa9572aaf3547c25c5571aae212eaabbc59d2aeb176c31055738b1e1882ab8c8370f95211e42388b2905f20bc453556f8cde081aab6c8a30f521d7225fc8a5106e12faab5c7c70f8155a633495678536559613f86e0aac714e429a9561808e4d1a31ec63d0dc1498e1f1836724c5557e0228204aabb04cc3998348aab7087415d55598cca081aaabc5df259942be2ef93669e9b0f8c1b783fa8faf1edc3eb4f4ba15e3d3402f805d1e953d368578f7900b63d32857c04f00a2014c85755558cba53e2aa9c6652aa300ec104554fa8be12140a78092a8bf1214a2f554d8cc621ba93ac06924e9552e3438216aa9319ec0288218aa8f19ec32895458e1e1a9aa0dc02902ea506c9e455438ce2121c18748ad80d622b2a9dc0252a755506020820883d30bf40f447df8fbe07baa8cc0452a3152b632e94acaa7f17f4939553d8cc2097c998553b88c6107aa9cc67100925322a9bc0450cde0c6c10555358ca253e2a99c3e3255154c60148080aa5f194433a870529be53e2a96c55f08ea222a2acc4c50aaf15642ab85caa9a353440f7552b856252aaa94c473061d549e32e9327050a4ddaa92c66309120c3aa91c0492995548625f951f906e2012a8ec65d083d546e32d94f8a997096ca6555038cc6540a26dc4d709b54f2e34093caaa33099433295178626082aa89c2ff2a25545633086aaaa27196c0f7551185fa304aa87c2f1069120864108080aa1b03ec0e6550b8d02085aa84c663091a1ac223bc68d08ee4ef2a82d5050101541e24986b289031a3424086b0aa0b514c3d8550388ee109a186c69b04550a561868294aa03019404954ff8e1e114435354fd830e4c92a7dc05724ee51e2a1bd437086153e60168289264d53de01982fd03dd53d624c803b04ce4f02a79c66f041553c617883e9069153be1e492a0a9db1994242868d0d6153ae0939270a9d3050c08054e780c6061404954e584ce00ec03294caa9c7199410454e187ca499240bc6590066205aa6fd2f110e61a9a9bcc50f26f153762dc861ea9b700d432e841f05fa1e9e40f87a703dd536602f86872795535ea3e87dca9ab091c23094cc852b0a5410254d38a260402a68c7e30f72043aa67c03b053d533632e93272596107aa65c68f0cca5326115820b056e0822a63c671041553161e183f7072e0a82a61c03d09160242a60c671041152fea298822a97b00ec10254bb8bf615b2a5cc067090a024240bc817083d52de2ff81cca96b00f42488090a9670d441a55455a8aa4ffaa58c0350ca21a9c43992f1264e52be14293bea95b00d420f53458cf64d12a55c67b0482085aa54c6010f25529e02882412861) (q (ReplayFast.packedGroup 6 0x191c38e93bd08ee12242704879938a34d43798e390e021ae41538d5110ae21e444093f31afd27163cc803b1cb600f41c883a305420e6437982bd0f7638e40cf85bf0b8a27144438d91048e090c75c8e8f066e0cd49da8ec71c0e3ad42b88547166a02c463d49c587460e6437987990076396c2db85c9007a00e438086b90f760af415380230b7e17144e28d8510ae21e444080ef0dea431433f92e31ca52716380822d0b6e17141238243138a12dc75e8da11b1a125c34793bd276a14e24e2c6550d723a0436d47bb8de61e6401187bb138a221c1458657264e1f743f0888110fa36b46b4803d1d8136b6443865705160a9c1d183990d721c0437a86db0cfe35fc01e8ebd25c63aaa6bfc3a3073234d46aa80ef25c635624e2c3a3054e0e6416089c51afe1ae43808d9d1a6a03bc42b8d5910f24b8c44093f31aa9367601d8e0c9aff35a401d8e5e938b1954011828b264e1f743f087e5110221f440e89c51dae36a24e2c655082a1ae438086f510ae1b6c33f96591d79221e4438049007a3512443cd51007639323ddc6f30f32008c4438e5b0f76195c99387dd11020e8c1cc82a701e203ac6cc8da925c61ae438086f50cfe3652443c3a307321bcc16082a70346069497d80f101d636646d489c525c61ae43808d950cfe014c37a8431104e221a4e2cd91089a27126bdc4cf1ddd27166c88d9508be133c6cc47bb81d63612379cdbb1a8203ac37947118bda58ca379cdbb07220e8c1508799138a38e472d85b70b7e17242e288590046361469a8657048a4c9c3ee87e91cde1bcc6c4805127951bce35c87011b0a195c0118245264e1f8443e86db25e221cc3ee87bb03aa002c0068391073e35fc6d0868f04be36343798d911d7a10146bd88690e22191c3308dad063e0bfc6304d7b8cfe26566ca84cf01ca35e2379cd8d1b0a0754005800d07220e7c02386631af60c7432382fd0e22265462386f310d135fe33a86a7088a119422c846d1b2236546ce80472a5a222c6bd8d7f0a82013c0b193fa9cdf0e441d182a1034a06847428bf29b7736043cc803d07220e8c15089c51c72396c0d281a11cde36ec0f687e110fa215c07080dd1b8536ee01e81a50342393425b8c4d055e03746dd4e6f807a39bc72684b71e2539be116803d048e08bc78984b71d7236947374f13859a313276bc4b7084127164e28e389b4b1a3c11549c5834a068c97d879900760e441d182a10d721c046d28ed71a6a27146c4822b0ce61a3c6d082532cb5271611c89c49daf0a34b3384b7189a0b345fd4da5807606940d192fb00463694b3384b70caa215c740c87f103a10826d2c22d0e021ae401d8d35138a362412d8da10cea596a4e2c2ad0d020144a0c82168f330e441d182a103460e640d287991dae07740f28f050042538c4e2828d2cc236a46c482bd0e020ab44e949c58746067c1cc8da51e2659a415e8e81055a271405a8904a9c738d41c883a3054206940d18ed703ba00840f287990732598415e94e29daf1e641c883a30542068c1cc81a51cb63b5ca9e82bd03be0084b2e96631b521c044d95663881a12dc70d565d9cb6067c47f80b11b4954f672d94e3acbe4ae42e481a30b7e06946b281df0042103c27552b9834a068406e4e85855e03746bc4e5b9cb659746d24e5b85120a3472d4d659aca0abc1558e849acb17242df85b70b8a36f415692f68f330e441d182a103460e640d2953d1aca1e6415d94e32cc6077497d8f050042103cb368d891af236446ca80572572112c2268da104ce34d2b36c28d2cde597ab31c39907220e8c150953d0f320aec6b281a3034a59b414696632cbe0084206966f9dae12dc73782ab1b8559b66c48d791b0a0aac145965eacc70e441d182a11aca067c14688fd01623b5aa71d53d03460694a71828d2cbe0b3c4d9966c9e0b068c0d28f04a9c708b4a7147999aca0e441d182a12a7a134c3cc822d2cc6538e6c4822f04763614a718da0acc7068c0d2828d1dae3af425a92fb1cee08bc862479989ba134c0d181a52cc60a3476b8ebd096a103497d8e771d9a0084862868700be18cc0f684270fba11143cc566389a6068c0d28d990e1a598c6c2828b1dae3af4206966d935e0082b31c4d3034606940ee92fb00423af45234f058412077431880209dd70f641f94ed7834606944cf89a100413af675e84b50962364275ecd99096e3aba724ce49045e09146a44e499c9208e46a24dd79bae091c11d8e489baf395c1178e7c9acb0e441d182a1034606946b280211b4a077472d8289033e23f4058899e9acb0e441d182a12a7a3a046d2840d081e3af476b802f0d0e017c6b28e5b0512197411789a1264e12cc3ee8eeb0fd251e42698dd69acb18c410496631e0a099c6b25663845a3a042078ed700be1a1c2068ebd0896598c4138430acc7017c34381a503421fc4a0f82171bae0a9c06e553d834606940ef80210c6254f46d296631cb60824b34c2591acb03ac6b25663833e0a24b31553d881a103cb30828b0cae2684b348d911b2a00d4a9e8da10e1619e4225966b848e537ea6f884caa7b16dc206828b134259a46c884b11b3200d42078d950cae18c434a839113661b2c4dd877f2a7a4cc4a8a8d8d045a09842228493264e34d46ce87e500a605d49e156698c62103425b96651d724cc4130966781d63542b32c28b0e1626cab30c631081e) (ReplayFast.packedGroup 6 0x36046bc80e109a636da4b9c0350cba3c14aaa462d9b5a11dc1c883a310f225cc01d829b0c5a4f944b480b5045a0e646c08d3905820af4267826127f635e67188d811c1a54bc71c462d88ee197c316862b10f225cc6d68969016a360401c803b045a0e8c1cc8d3925c636146bc8d7e9b0b00e401d822d07460e6415e8d7984ba38c47068e211bca386c70a844b29b534e695c941892e7068c0d28973138718c4319802092e711dc43c8dad12d202d41d181a3072206944b980210c7e270c1338d38938706940d18973004218fc23b86e51b0206940d189730042103c23b88791b5a25a405a85c907460e442df8399053609641318d7913863c4c4b484d31b1935e66bc84d301c2374a6bcc40f0b920e8c2df83991e25270e20783a3073235e415e92b91aca36144e14d79881e0e8c1cc84d3057635e46c2c44b01c2371a6bcc391073228c44e182d307ee27fa4b9c47707460e440ee86411a7125a6334803d0916109a05ad3ef1b5a0e8c1c8839912d207740ef829b1bae259c05a828912e64ae426982bc92e7077c6c483992ca235e4155896a816b067c47c81dd1b0a02d44bd496992e60e441d1887912d200ec14d802327f24fbc6d68d9d1b02386c1448ec10fca2074a238e2d092a2fe46d084cf283303846db497390f225a401d93f9048e38324b4d3f910f2068c0d2802112d20944123808d0c62383470a836b041525a6318896912e6082a9fdcda11c3525ce43c8399011a2624174897292d3067c47d83a307220a6c4b48d81016a25f29fcce3127df36b443c84770b920e8c2df83990cbe125c35786890d1e1a34789c2bd257213aa782d2cb08393b5e0588bfa9da3103c2704eb580763c1274cce0d048638526f7d47f2a8d36b671380ef1b0136661d18399034a068406e84dd057925ce954897292d3068c0d2896712d200826cac5c90b7e52342704d918d1e1ab26b8cd711d6a117c7724d7188c611a47574d6d85361b9a6b4c5f32b2d34f6a3985709a6b0e641cf930127760d2243cc8791a6a34f269fd3bb069d34e614d86e49a6b21e46cc49c5849e3a6243cc8791c62364423b83a307220e6432f8d3f0536271469a8d690d5a096c15e80e1257234e26b4c1a503464bec6f781f5008a541c6d64d558d1e35526a4c39107320fda69fc4771a92271469f4d5584be1ab26a8c65f0dca18d43554d498cbe1b9431a93a49a7f364469a84770dce354469f8d750ede07742db85c51a923536022853c9a93197c0d181a5004218fc3724d3f9ad2197c6aa8d491b2a35146aa82891a7e35346ba4d3f8b7e171412f8337066a541c6b88d3f0ae235742a38bfc9a9b35343b78d6d0f761d4c6ae4d499a8a35a46a48e49055a1a04aaa87dd0fd208526aacd450ce61a3c3468d491c923554156805f2aaa36a693b82169b2311dc6c894131b513ae675c8457089a3ad275cceab08c63b426d4c8791c61364643c8d911c61365611686ac9aff0e8c1cc8d7e9b231a2423b86bd07220e8c14d866b07321ab412d8d7f89a6265615d86fa90f311dc1d181a30722069443c899527f235fc97d829b1dad35fe2668d7f08ca116475c4d7f9aaa112c6a84d599ab211942358eae9ab3356422e8d50932b26549fc4d3d9afe34d24cac8791a7a116407589949b1b03846e14d3d87220e8c6c6829b10f211dc1cf8d351ad23514382828901c234e42678d5508aa112c6ae8d511d02011c69e85271ada0c941818c609b1b21e40d181a525f6364469a8d51089635542678d8c9b2306940d192fb08ca03ac6c848799a824fe46d480eb10f206940d192fb1b22094c33a94291e2621c46ca932b27dd36a66a093fb0e0a506443cc8791b513b5e33493e490f321e476b541981d635029fdd3f91a8203ac1298d850ca23c4c6ca867900a650da9fccd411b3303c40758d98a7e7193ca2a4f13899e3b5e07280eb1af13b1e02f886a9d83091ca9a4eb9899a3aaa747c6bd26a10c5e29b81a3033e16dc2e2831702613a160ff829a9d0319a4737c487084d396e3b785349c0f014c1248e069ca708f4703c175010137be0d181a527f136ee2bc85368f77197c24986aa886b4f643f8882708691e66337853c88ef38d43cc87bb08ee17142db8d61807a00e429b44778f3211dc4e2839107460a846b08d7f09a636360708d389aff03bc6ac47bb87220e8c150879908ee27146a08d61007a386c01e8039051a12dc6bf87bb01de37ca3ddc4b7092a13346388def089637e434495150f7535fe6c68495099a31c46bf8da19c42112c7184d8d81de389a6bfc03d00721eec34493bd033e2ccc01c803b07220e7c043826915660c740848c5a9ac3008c1c8839f1a6a00f401d80391b22396c6c28d611b421a243dd8d7f1d7a36b424c93bd010e09a45598d8d063a0d7462d4dad8b6e171429b4d7f8d12125ca8a4d618caa1c2c123884d0fca4bc440e8873263236642668d95089619e435349c581d6360243cc0f109a6366242cc68927491eee2db85c50a791bce3658bfa88ef1e64005800d07220e8c15085c90b7e0e642db85c510b21bcc15e87bb045a11dc1228253049e27141cf85c51b0a36846c686650d1e0cdc43c49c581d611da443c87f103a107243cc6472cae1c7223bc7bb045a0e8c1cc86f3057a16dc2df85c90b8a21643cc800b001a0e7c4e28879082a221c12382431ac235343478663066e)))) (q (q (ReplayFast.packedGroup 6 0xfcc94a9654a8ab174c1db85890c0e4b4cb265453a5e64a2c14d5447a6ce592c05f5439a4b24d9c04f92e0a86f088c030826ea85b04ac0de541987c21e129fcc3bf0bb21f1c44f81ad2b5249f29f7c3cd024e1cbc19053c3843a4e1a755c5d71d5507461f680db03a14dfe2f58606a6c30f3cade53598bd2174c303531b82b6516a980c3cb037118b604d802b0c594bee2f8813503854bde2f686092616216c376926d25be031c0e252db8c0e4b2e9838784a34b0fa4aad4eef8b4e16941ed87392b9a1e12772c14707d60d1276dc39d071a07cc14e4ecd857a0b0404f95a29d7317640d74eb58f5a0712755c0b1035d39de2e786089ce7010414c820c9cbf199c7474e558052193ca8286790052193c2c19465083d393602894aa9be711fc6d04de78cd60a5c1044dd9890a51726ebc76f1b9f186c3c541ef860607ba6e3c03528a5085ea1c82169b87193c230886a9b7b0de41354db59c3638b42248e208b9319742e447a78cba00d43d34d7f811e02440c7826c809b01346bf8d409b334d8405a4d7fa7f2375a6b8c05f1ae1172601a85c88f4f4f2418187a69af700d432e93269ab301b46cc404d809a375a69ac01526b1172620e92cb264d0e7e24493468733372c0b793c30fc901360cf8005016a010c1cf8e35009a0e642e480c1050a010401183171c1a533470d45c98d1e001405a80431d721eec69a43998b9238d402683991af636d21ccc005073203946de45c9873e001405a8043009a0c5c71a820f00a2172475c8d591af60e646b28d7f0f5e1fa49e582170d0e3b6a6bfc005016a00fc011808101ca379c0b88dce9af71af43448d7e9ab3001405a8043073e172475c8e35009a197c03a83171ab2127498f4d718d0e46922e4ce35073e013410785c901e2389a6acc20f000a0e640728dc7294a37622e4c0050b9216fc3dd8689073213aa69acd35089a117c7664d359d56114c757439987460e6415e92b8873f001405a804d1c6a34d46bd8d5926024eec1cf8399041e0d3a6acc03f008635646b880f11be535c60218d7100a2010401183171b861ec496a80f12a3a43126e1d43101e23b926acc0f11d5d34d671a804d1b8634d46ac4dcb8cba53da6acc5c50b6e001405a8043007e14da69ac0050cbe356469a4dc3809a38d46bd8db581e239da6bdc68d0cbe11f43554d5984be1202026c0751c6a11dc0268445251638c422c84651ab2370c755404d9c6203c40268dcb08ee01340788d7b081e36d46ce80431d5e370e07284cf1b8536d623b804d01e235ec6da8e350346069472f92fb1caa43147778e770ca2393272fcd9901ca370a72ac6692a5135ee23b8d7b1b6b00149b04d7b81e201346e58db50c9e03c40268d9901ca36f46bd8e4d80a221aa6dac0f1009a103c23b8d9d007e03947268df3099e36d2726cdcb062e03946bd86750e0a515a6e5c4dd099a03946e54de781ca36d26bdc5c90b7e16dc2e28d7b25ed375e9b08476809b11dc03a8e351bae01340118029004e009472a84ed033e069406182991c9a379c94585290945395671a819f034a030c14c90c51c9a379c7408e54809b067c0d280bd1cbe01040028317050a0134978884d1c190136026882328663882026c1a50342014c028804d1ce6371c15c80dc9cbf067c0604e51a5aa50b26ebc477062e067c6eb80530cf239449b080c1004601041428e5f109a4cb42184e518cf20c5c0cf87051ca24d840608023008601041428e4d0ca2537a728c67900a60c5c9bf94289baf0c5c0cf8edb26c2375c060802300823aac1428e5128524bd44264e578c9e107242ac68710a934f635e86fa938b089c15d489988e64bca43cd2db0ed90c5e71a822d062e4c6c44c8eb51b2a02d4039822d062e4c6c75a8d95016a2264035931b0b9216fc27586bd062e08b41cf85c5113221e412982451cae19ac6ca80b5002a00149a8820b062a0cdc38e487984a6271218bc22d0b9216fc9f7868d0d120c5ca8384e0862f4fbc3478d3d045a197c6ca80b5000a082c18b8d4110f20c54a8c85c50b6e14e243cc23910f14fbe116948a9b2b01046ca4d3d862e39241168d3c9cc7011429d4e559caa14cc3a78e62a6370c5c6a04eb59c1a09347184e99829e0652708c18101193656335829904110c5e6ca8e1100ca0c5c11680b51d6a3a626cac317046e385269cc68b27d10c5e1168317031e34e419b931b1a7b197c6c84d39862e06140c7822d0b7e17146ca8d390cbe121469e945e9b2b34e4a0c822d1b2a4fbc0484d95845a125c6ca5419845a018403280671a7216fc2e494189d6b0a6475a5419a91a13aa18bc31727f300149f7c0370169270e0d181a513850c5e18b93ef045a02329f7c5c90b7e4c8a18bc969045a16dc2e28095092a0c5a789d34928613c1632d830329a139f613284809cd749dc9934dd780864d826e9c3a30722067c0d280bd0182010414e4dad889a10c26d0c037012136760d181a503be01cc0104313862614e26c6c5f30389362632582410d4d36162ec83bf0ed935e693783f2861b01cc1864d399c6208ec70848998472094c73e487790ee219243cc24f1cd518b644c810e88ef02d46c080e101d636dc0308d40816b11dc43c8dad12d202d43168445092e11fc69c82591b02386c7188e211c2203843278ec71b6e134c71c4d3988ee21e46d68969016a18b424b8445045a) (q (ReplayFast.packedGroup 6 0x16ee2dd80b7014d5bb61df8eaaad475bf43ea56598e664f1a742d38b28b539a639c8d688f3f0efc943427984460facb2c827919422f3cb738d0684f30f8c111424b84f21e7a111c24b2dda5964b51822304f60dac1b4822715c23a14611878f2de25baa125d6ed2cb25a8c5058a0f04460bc4114821d2dd65c2461182011cd21e4412556edacb25a8c11197052dda088ab82d6e5179d5ace1f085f32d6657dab51c3672e093a161e496a31d095c26b7587610ec6191ab83c44b1f355b961f096e49d0b3a140465705a8a2088ab81c2f106895bf63e1817c84475964b7e8ca1059a5964b7e8c2306d2088ab6dc3bf2db55c060b38f46adff0a441d456fd86ce088ab7bc0791a815b5e0e6806924e55a8e01b808caccf353c1288d629cd30f24734503585aa0b3462040a381464dec1504275886e17ec2704225873a0a6a111d65907920fdc5078a0b19425b5cb7b81f305e2088c112954b063a40d413a86612d462f3cb3380c91e5e36dc6dc80eb04fe0ea47eb8647007e1c5c9af80fb06915a8e178954b03e609d433083c9063a59641fb8a0b141e0684b2196a304fe34042958ae10c8e160c38b8739225540d6b2c96f707925b5c11183f719420984b7e8bcf2cce032481f90350e9635a2b7ec1f307920bc418e954b2cb20fdc50796431a025a8c570852b0b065be63c7912cad470684178811324f216f4b5156f787920fdcb7b8ca0adaf0f241fb8ca11416283cb7c81f304d609b41788347068a552c18e868b2dae018c38b86610072008432381a504fd5bee01b808eadf30f241fb96f7859a308ab56d6ad1f0539a61008661063d092e7538f11049639a2b7ac061012242f600380dc846308c4124823d217908c67a982311ea15bce1ef95b6ade301e46bb56c78bfe0734b639272adcf0f74b7356a5877e5a92b77c03705355bb613d80db05755bae15b8477809a11dcb74c6c51ba55a8e1e483a92d46048c9af56e584f60aec95f80c70dda5b946c656e78dde598cb72d26b2bed5b8e05c829aadc304cc0e656df80f6162c0bf569185e25a42b2bc5e32cad5b762ea84b50ed94c16982856eacb354f4b2c56ad9eea08d47e3565985d25a0cb2a96591a662dfc13d92930d8a0eccb56569390161f1cb4956dba50e49f4b39c1032ce55b6603c8f54adaf0bcc07d831cadab0ecc3b556d3a6ea391ab68c7c72cc15b3e1ca82f32d9b4e2c93956cb8bc21dfab64c7c71d5634a2b63c13f27151b0e27c8d2085070a0c36156c5886e1272b61c36b05e24fbab60c79301895afe0fc831cad7717841e696baad7b0ec475556bb8e5e1dfa6d4c05b1b515ae660680c917255adeb2788b4ad6b5064b59d26b03855576a0c955d038531f67558c7cad63078cb3c55e5abee57946c656af82920742b56c5d901521db4b55d2b71d715aa645387ab1d555a9644f87c7079217649fc8eb90eda0e74b52427f8ec609fc1d456638be6598aa24c14528915a9e0308090ad4b02a436282a0ad470f241d4831d03fe4d7a9c5c0d727155a860cc819500c602429d4c5930a1e4ea2b4fc5d90ed95a761768802ad370f740e2542f81b250ba944c1a305e64a22b4cc5d9077e5a5c0d6567d81aa59f2b11c0c907ba588ab4bd2b724f95a56093831cad272d1c7558cb2ad2304b418e4117822e04a4010568f873a0af2b46c14703a15a2e19194c10a754df61e5937cad1301e47b05687824e0c8ab42d64903995a0e16882e9197d5a061ce838f07465262b3fc39d071e0c7ab3ec0cf004126a64d489ad0c8d59ee52e8a610c8d2dce2ea85d916e51b0e25586c2acf30bcc0105677877a1764ad792b70ed959d66ca8324ace71c7c192567185c60b745ff566da4b259b49b35499a54652641d4566f85a20b74628539180824e42b36c03f017d59a69b39259007e4ddab33c0a326f64a4ab31c0c903890a8e15183249da310447685661986a3aac592565d8d9644f2b2dc2e905ba3222b2cc3c905a20ba4b2a8cbf03e65642b2bc12d0379595617182e9188150e62f19438aca3144429a564f90220fcab17c1030e3e14eab0ec59f2c39588e2f881c4ac0f0f640e255ef8f8e3aaaaf6c3eb075154f61e5953cab9b0f240f98edb0649571e36595ecab7b1a8489b55af8bb258a2ad4d4c1041200ec252528da51a176495b962885470e7415155a383e609d2acbc5fb09cd564613d829c9cab112c72a4d898cf63622ac4c19f2c9d394e0288e529c0f115c70354d5806a5352a7fc67929fd516622e9458a68b11749a2555b87be571a0f7c65b03dd36b60298dacaaab143cb1741c18be20702aa9c3b72b21552e1e495aea94f11b4a5341e9806207a2a97c2472a5d54ae028952aa99b00d4a66547980ae51e2286c40b0a191e860ed87a085df076c177427983b209e2254c409095153461dd94d0a83317cca0c4eb9877e3ae26f9c0671be534f63488d3caa8f017caa553dd88c64f72a9ec5e32b110a560208294a83f08eca0f485380ba214aa9ac3e724a546ae380867f055e1ae437a51a9a3561d0c3a58749235107462ff81d09ce719ac7394d9d881e3672a60c049298154b61e395eeaa3b1794b11550584ce554aa2ec49128b9222e039888aa72b01249ca54e387c249b445594e2a9ef0f9cb2054e38be650640e18733026615c2110c221257d537e2e784f50c1153462eb9654a95717e4b03548b8bae) (ReplayFast.packedGroup 6 0x524abcdc3d107515e5610e83711dc95e2e1db978aa28b1c8c8a2577985361af4bb4c66b0dc1598600c801301b9317e362829e97870efcbb44b7398be2dcc13d822317862c9460c83b725b22e4cb3087c52d930fa4b4952afad261f12675c3e507865de25e1cb7318be4abcb6482232efe2c4c5e18bcf076e0f6cbca8ceb07e55e4617c8346aeff08741f496e4aefb0874bb7c3e9257d5d261ed9748ae2b11fc04756d18bb25e9252eca0b05d22972b64d2d916e55ae600b800901795a4e93688ab2bc94abe62f8b7307865c4a67dc13303a133763768780992f1e2cad64b73af362dcc592822318320edc5c996b91b1a5b443e94b73af362dcc5a3971516252fbe1d6966e96e7317c5b9822319ba325c1db8bef19425a4cb374cdd96e6317c11183df19ba2fbc67d82d1199533eeb31926d10121f4c3e383b71d5659bc67d4cddaf36088c5e183b719ba2f3cb378ceb90161f1cbd44cdd98be2dcc5f7c3d117030f8cae54b73af36088c5b98b47192e33045da92992ede0f842f9889d24da22acbc84b7396e6088c5aa8ceb17860efc064977f19b92dce1ef8bef17022c4cb3187d3113e2dcc9604bef87be0edc9578bef2cc65b243e952af87be5df4b3192af0fa55df61db82232efa229c3d597a99d562f82bcdd79b04465ea45a38c9719420ec4b3783db101222acadb964319715ea6bcd82d104462d8466583b719f63aac3e288ab2de6590c68057a78772571abd2c355252a554abd1d2872c9d5e860ee81df04d95c16b4182d51a0d0cee1f581a10dde45042ff81cd24e613742699113224213fc9e990e306765c12bcdd79b04f15e7e01b80bcaf3b18ac37d579b98be0f9cbccc3c32b955e5e1f3979387860ff2bb7d76f19815d562ec976298bf317cb38566f87b65e22645c809115656da62fd75517fe317cb378c8aa78f17f49e35755af261e4cbaa578da4da22ac6c695f7018e5e5abaad7932f1a02bcbaa47a584da1e9413952a782661ccc37692a6af2f1bb4162579586ae2f3abc9d73918be4b64170961917d95c4e1f295caacdf0f941e395ca98fb1bb415e4c5facde5c4c59b8ba518a20f741118c5f076e598c63e87d287f30f8c1fc571385c25c4c65f5791838604cca0c87330e725dc465c570f8d1a191ab37d70f2cdd31f63e38c7c99bb3aac66e43f986da0fe2bc7c5e12c095c3eb878c8b078e0f9cae5577b843a4a9ab0cc3e9043a0db4bbd87d911665064afb87330dda5862bbdc36d07c217cc6c681c3018e04ccbb6d1a5073a4f0ab09c3e92ef5322eb09976d19160b74684576dac265db459b978d85ba2d82bb6c2232eda332c16e8c5eaedb0efcbb683db2f174abc405978986ae0fcaa21c03f28854a1e1df9286ae6b0bdc9e15613ae6a1e2c1b68096a4d308741f392688f4b00ecb094107820e042c3d257878dda1ccc3c05735ae6a2ffabc2c6ed0f395e0e332820aaf0349b46c6577f8f8a1f3c93688a91b1a5df694c8bc2aef749b4455955d073a5792bbcc27b256a22bc3e995e4aeef1f3c45492c0aeeb199414f5773829e5dc62fd93c6aedf17645639763aec64a62943c7c7113e4a1c180927cae6b310c1118c190e465cd2bb6d76718d54ad61df85d90f8e227c95a55e587c25792bb5c03902615da6b7692b72b8d5d9e3919696a56b3ae495a876ca98f0124a6357658cc21cc2bb1c8a70f56554abb0c00900220232bafc2a1053a5d7602094f2a06b11fc2b74279a06a09e4606575b8032002c05e57598826103429a5757808200fc18e575581823fcaba9c5ff25215c9e27584370a0d1afe35f84eaadfb003c00280beabe717cc1f081c29b1b0f846c64223ae4e4b64111554187965502611d72f00760c72111c22324c657cc1b48c22abe7498c11196fd2be62e9416e8bceabe75c9c1f495f2adfb498c1118c22abe70874b7e5541823e5504af9482f897a20bcaed575187824d6aba7c5a70aa15d363328661064518b61df92870c5a3ae2982c5fb260959c6b2d8c6b05c2341a611d671184631aaba5c6ed018e0afa611c2d918455d26b5b8786ae8f0a04afa574583c2077c15e574389564de2ba0c3cb2cae04b4aa05595abee0f842f99594ae5f0c74b978208ae7f1bdc37c8646ae7b1bb4afb573b82ae05440105735ae6a310ab9cd73917fe0b84620573985b20b9c64457379ebe3d4c11a8f50ae6b5a5c59256bf8a1e14f429c85912515211e423854c82530f2c09496bead9b17fc94896ccae671cbc9be57318faa1f0c0bd4a3b947628fc0105541ae5e550418e555d8be60f8493688ab2ab95cbe18e866f06415cb63998576ae470fac1a356cf8bfe5b3aaf6c2f12bd959beb379722ae571f543e18176ae5303246b4572784465c4c1118cbf05c23142b92c8b30fb24beab91cca1059231aab90c11b06415c7e2f78550a90352043ee571da50a49f2b8dc3e724e55c661b1817cae2f17fc93c5715adce2dfab89c2d505923222b4bd6972b5d5c462e185b50a6d5c3eb8782c9059a2ffab87cc0d05b23142111d2632d82088a94ad29507e55c362839120aad755ac0bf56ffa6f600149b15655acaa308c1738d06828b0514a2d55d582965752184c3c906125bfab85c3c903fe5b8a1fdc3e707f55c2634a86faae0b1a5413f86faadfb17cc1f082f1068e5c0cb5ac73302665ad2b78c0b1035509e616682e7197d088e11183e904f1))) (q (ReplayFast.packedGroup 6 0x1b843b19426b0f70f1c3c483fcb0f3141498b587787664dfc96d885d10ce227c40896d50e8e0fcaad2c2f106d65692449c8932da95f161e194a0901f0fccbe2880eb0eb0f84adb5789875a5e22c39c6a121d961c62f4857b0c0d61be1db81acb0db01ac6d245538e72154aba3c3df25b549a61b69268ade3175cb78561d8bc6587272ac0531ca9381e0138e06a68b08ec9a2572f87625cbab41c3712d0559361e283faa957176ca5541ef806207ba6aac6611aa91bde1db964c8747034cba342838dee0a0a1c8c3a3009a1b141c882a0ae8b009c86252f787c24bdaa93c0352a4d3b36ba28eccac5b17ccb1654b3826652ca43dc40510f521e62e88878abf701c4afd529587624a52984c5eb2612181ac35c55f30a561a67c6845d1f6d619e2bd8589152561962c48a86b0c70ef43b558618ba2174c498585f877606bab97c3bb2e5d51360ef944ca52b4a540d754e9822653a2c2ec52706415f4606497d0a56f4adcaed585b8eda229c41c937eb0b30f6497d538580de4e12b4dc0c92d35615e2de85c709cd61562fd856eaf8f16e4be3585380e2110ac28c69b0c8d613e2f687c50f8e49b442e81c501d21822c02d7f71e5e03ac7eb503bb00a3cbc078903ab06360bc7c698311f6d604ec09853cb09b0eec0d6584b879a1dfa965d2cb0c1161262f595ceb08f0e541c5831eb08b12dc7f35843845e09147bd583383ba60cac20c5e50efd60fe1ed930aae4316f42e384e0ad9f17442e78c38ad631d5471940d78ba2174c5b740d18792034418f832303c604bcb6740d18792035c06881dd03fe4e2cb589720ae5f0efc637411b80120bcc08d972eacaf0f2cb2b583d88ca472aaf6c1a12bd9522e1dd948aaccf599c12782531d3560ee08b9258b0731eb46c658378bd61822c1ac3b1035d60bec1791d9089a47eac19c1e1053960c62258f9cb05f116423291beb05b1b14026582bb0562cbc1688b2ab0570b741648b3eb053161448a58278b0a2c7ac12c14f2e05608e145828920395f2627e97c8a88f1794961809f288d608627b84fd0b122b9ac0fc64f1d8d6076968876aafd30124bf4581b8f521d6ac0cc2dd12e1605e1cb81cca5b717ac96d581587965ac4190831f03ba045a8a5d14b1efa08bc7b6514b848a08e48a554e98a2653a2bfec1dd2ff9604e9798322b02302c4582580f85ba0b444c7580d973a5344585580b97462fac36a8bdeb01318cc32086e8aaa319acaa854e985e653a2c00d2f33001601ebab80bcb00b03940748f5ab00717442e985cf16ed600629b831b0a690376003800501b914662918518afff13dc6775349a692394abfec1df04d55fee3e394d0aff347bc90984591f515fde07280e11e4d374e6e980b4afdf5fbcbfa97f71fcd525e0c48185292d5fde06f8f5aafeb038c0738f26afe7019cbf8c03b01215fbe81d8fd701da3cbab18c5ed2c62070abf6c0b3015e2c3abf5c03b2d4d5fa61e48043008e0a8abf3d7e71fce03ac7ad57e781de03c479345638ac6136abf2c1490b3215babf1c06900d65c0abf0c0b1165d5f7e2e885cf17c95f762e896d4afb70b2464f57d58a1e4de4262856eaf875f0cbea57d98ba2173c67f57d789fa344ab3cc3cb033e4a8cb3c83a8a1bb0abc15590dcafab5f5416682c917ed5f5662482d918095f4e2f683d91d691f463e881c4afa30f7438857cf929e24e4aed8964af9b0b245ce57cb89fa13dc65357c989ee30a2b19c5ed07b258cabe3c5c109d55f1641c860aaf870b7416882e317e55f062c4875aaf7f161c03d84fd08dd5ef62f4854cabcb22ac936827b07d25792ba7d74f25815eee1e297b6af730dbc04b57b787c60ff2bdac5e126221deab4fc2290df20afa62fc3bf0f8e227c75c969f0152317abd9c583026a5cc497d555f8a1e538a9ced39d2abe06d2bd8c3a906520aeabd7c66f0e6155562f19554873300a41cc5727acc25c9c32350bd80c242f404756e383ea5b8abd6c5e30a6d5ce605c811d03695cd60c281ccae5700ec0464017802e004406e57279a6a006c06e572589ba134c24d570584da09ac04586aaadc3036415f56858bc214d2b41c1412e69596eac1875aacab17fcb70542d8bfa5a1213cc5e3079e02e4a1640cf84f2033cb2a4279acb6033cad68278ace30f9ca5b566387be598ab2dc0cf2e712dceb9581c2819f08b40674a5d871a06e2067c0cf16e659c4b2d968304f65774a8e866707a61d7c1f7819f2efa0fa452e83a905f20ba4530973ead075a0c067565bacb6033ab38c0cf05d2088c6748d33075a59bc405889f2582175469354938bf6538aa11c1d72846085299ac3b30ed94a9e32d93269a0f4b0cb25944726ee1cb2665c5e326f13286b7e96fa828b4e2c0a28020979f1a5c99a4a0b8baa4b023b4c495281d033e3b480cf1416341c5e796e719425dfcb384c6b818e1392505cb7307a60fe219dc3e12e4a56da06ac5fb2e4e565a067cb730ed231ac6658a0b141e0f4c2f2875f033e0fac19d827b0752469417b80cf01aa59f497080b903790cee683833b1941332e5b987692ce231ae1e994928ed32dccb8297ad1a0e2f3cb738ca12efe34246838c6b0d9a2f3cb738ca107c217cc1118ccb077208743918769113a49b44558d8d03865064afb80c7254d5ad61f4821d07c217cc9e196b5068d5eb65b997ab878a0fe2b82d7a925b25c1465057a9878a) (q (ReplayFast.packedGroup 6 0x8b43b0875f2a8a63d472b98ef0ce210343b185c7074e16f42da81dd267e193476f8eff179e1d247904e57b1ea63ccc588e56b1eb63d4c7998b131fa3b143a78eb6b1ff193cc7e58f58ec21d7cc7788991dbe1d3c7695545aa921fa443898ed0cf6071c11681dd31e663d420686712a8a4cfc24392f2b1f73b7c3a18ee0aa8b192c3268edf1e2e03ac23a928b1b5d4cfe99f846b2a894cfe3b185c7074e16f42da8ecf1de62f3c99f58f5838e63ccaa487e910e21fac96a98ed045a62c4c7d8e579cae11ac2328eb09caf19ec3538e570e1e3ac272bc67b0d4e01440148e5709f23b3c43580e531ea3bc2c7dc1c731e655243f592d531da62c4c7d98fd88ca4f6ac7dc75f1d96186c1b6878eb1f3507c9e598f79de23b3cc7ac4dd1b9963ae02483a5072663aac79c7610ebe63baaa4d8ed045a5522c77c3152f5d63b60e382651c6563aeaa18e8105416356a528f08aa5319c40758da32a5203c477458bd8ec21d042a093ce838f63ac719839b074263bc0ee86652e1e63b470b98db0ec61d84c5f864731aa04cc3b098bd0e661d042b0815b029e3b4c0ba80e5118a50642f981c6b1ab0e6c1d098d5068d63c639c93ceb1ab63c4226822d0ec20e4c1cd875f0e8215049e798d51d194f3e9e79356b1e3635c76558edb1d6194c0ee8d630cca63b41cd83a131df1a2c1a358edae1e355c6a5822d27a61114355570f8ec61d84207970eb1d7194c34e8272b1d31d8c2e383a70b7a16d47648ead31cf103c5e758e582ea05bc6fb58e38d2235aac61c7433186149c75058e1b1ae3a9a6e7c75f1b9e630ac6fc7630df60a9c6b858dd896e1072a98c4652a61636e1d0839b06896366765844d1aed635e1c9839b0ebe63561fb878cb1a7634c6af8ed3089a3adac69d8d31aa6115c75658d38892118c6ab465387360e8412c82630ca60d12c66d8cd1d6e117477358d19d2e115474958cf8a5637b2c66c46108ce3ac2c65cef50e963a52c5bcea70e963c92329c653088a098c12c839b074262dca108346b17b0e6c1d08346b16f194cc5e98b6b183630471158c99c3a112c71158c7b18e114422e8eacb18f3b3c2258eb0a7e34fc474b58c5b18a112c22a8eb6b18b3b4c2308eacb183115471758bd9c46111422592f31c3962de1338e328ca7099c32998bd316e3b52c5ec65304ce630412c947d1cfd62de3298267045a63043f482591cfe62dc6ea82138556015c10958b784ce0964329822d31821fa473f84dd1e125c9634082ad04293b0e2da85c33171194e131825907360e841a2822d04b2098c761887325aa194c33d98c53179194e11698c10fd25c9410c972504b263049958653086239d2329c25904c639b41168ec310e64b5432998b6b18b0e841cd825904c60d1c329c40f0ec6171c1d385bd0b6a077434b9421179e62fc23f866b0cde39c473c8e830ca63a22b92c22d04ce096413198c11d8621cc96a87e90ec6171c1d385bd0b6a077400098c5318e103c34b944128422f3cc5f866f2e4a39c49e48e88ae4b507c10a82ad2e4a37149e48ddcae4b5c9471d58c784b2388c02f8e12b18b0e841cd825904c60d1ac61c74b0e923a5ac60c87104c60964133822d1d8638cac5fc7630ec2077420686710c8d194e32984b1083162e63378534b1672f3c1a34ec38ec6171c1d385bd0b6a0774761840f1d3e19c45e798b29d3f1d8c1d2839b317239b4748867b28524ffc74f870f0d261bec9718e94b173103c3b185c70ec20e9c2de85b503ba62e45e786470d2662fc3a58ec8b17f50a43a58f1cb1773c54a148ebeb17319ac33798b90cf61d4474458b990ca1d4478b4ec3874a0e6c76198b9317a62ec15382bb317e630473a8e710c9e53fc2698e78b1831d444328d711db23ab476f93ff0eaa1c3c7698ee31bae3b3ac5dd8bd317662fe7498e6d1d22193ca7f8e9509a64dac6e058bd8cf219ec73a58bb8ec662ec34886fab1771d44432874b1d9244ec7908ee10c9e1d54a7f8f011dea375c79258b98ec61d840ee840d0ce2191c34898b2b16f1d2c74558b3b16662d63aa87491d4562cec598e971d46149c3a18ea0b1671d4478fcf1f27e31d2c7804f1f8a4e1d2c7904ec39d863a4c76e94290ea21d547568edf0a4e3b4a761c67927e23a7c43287511e2a3c6c78f8ec30a4e1d5477e4f1f8c9e1d54a7f8efd1de2375c78f53f18cf21c14a1486a70c9a4fc4a528e70a7e352947368e890eaa149c73d4dc9a7e237246df8ec71bb54fc699587e9283e3a1c9f88e74b163193c3268ec4b15f1a1c117947924ee35eac3ec3c730f962b6032825d0121085e11d805f042d62ae1459326b153015c11d82ab042d3fde1458ff6b14f019401d82590121629630a8556b14719b4938487989ea1b2c43c58a1878a06d210bc67b042d627e44584c526f161de1ed85d130ed6276377930ab1370ef43668878b13317b443c58978bf20f9c0e658958052195420f41f18cba07c2c49c4951b4104360b280f500660432baec3152eb914fe03180390a7d62463f493d8b11f018404753578d0e4d5ac46c2671b29221e25b802f110e215ac45d0bf21a608cc7aa58898bb614d2c43c5ed0c124c1ca0c58858bea56aac41c4fd09ee3442c40d6a709d54b2e2f592ca83e307c42104c038d9e300ac3fc5890c1550b61f3942cb0fb1e243bd52718bb6163c93842a3879207cc1515427aca6) (ReplayFast.packedGroup 6 0x4ebca3d913a8837012c0ba85b50b862194a9b85351bfe21b401784b3185225f420d8591102a4b5461987e910e61ce43848e011d4253fc6fa4e018ec61d843af81dd0cca191c34586e122751c2602587091c0237d6786933f1b1f4f6473f486d9bfe05d443295370b8616d429a804b0ebe3814750886d096230a420c859b25aa21cc384878b1e211c2633c870927fd21b60ba95371c0a3a840258d8f2a2e19ac783886d29fd363e0ba95371d4e381475b8d951bea363a75bce9d0ea23c1a753c1751e2e36546d74ea18c9e19647854e059c023814a8c866502ea0e6c1d0849929ea51cc1a44e0582ea37ec6ca80f11acd3806332804b02ea1d8c3b0875f03ba12c4614897d0b22166c3238c330d161ce43c58f249bff10c4714486d90e621c496a932b10d937f601798dc9bf703c469b4df58ea2368a432c4311bea37f402581750b6a170c29e97110cde37fcc798dfb10ca37aa6fec175096212cc6fe8d951af937fe61485911866453439c8dfe90cb1d8c3af867910ca35f4a2c87090dc237f2432c64f009605d46ca8dfd09624b1443245758e9e15d2218c4310af24cf42188579102f16d42e185348aeb1d5475044318aea205c70084310ea23a5a218ce01102e15d47028575086138163a88ea69bd319e46d64dcf80a600946bbc16f010121b620f80012865205eaa28e911c8d15d640b98f30aea3a4479145759b9e390c40b8ec900961d84748886d1aee19e475b87410a82158419b85751ce237a4702946d00ba519275bc8171d221a64746881700963b24748886d1aee15d640b98f31d22017c025943310464b542ba4d779d7637eca368815265635dc34c92391cfd35de3b087410a820cdc9ab8e7e90db3b2402581752a2e063431583371aee21b46b18e7f047262f26bbc495012921b66bb8e8d048262f240bcdcf0852012c0ba87610b7a170c75b8f0131e63bfc40b8df72a2e18ac9b48740902f10a43b085c30b7a21b440b8e7aaa5316d42e1853ca823221c6d14e019d9238ca6e7d5292a92373ca0845759e463b2c2ba8e00aa2f0114a8b55498e86551699e8efeaa533b2477c8e911e21373ec7987331b9e62daa08cec91d223c443a18f229d933b2424985c30b6a14d499ec1752a6e5c42790cdfd2a6e3c5a78fc6cb1c6d3b260ba86b284030ab4603404b888a012c10092f331a63b2478d8e9131b13c6e78d8453089a3ac278dcd5b088e354a764c201088a4bcc02598d31aae3ab422f8ecf1d8b3b8c748c61b0fe5353634486ae8fe71d7c3c5455da67a356c22c8ece8403012c2228175007615741009783298e1fcc76a98c5012a0194031839b0742063c7488e928fe705d410094c700765e0c2ae806300ca111404a8e1d0896112477c818f31b50806222817504020252189c17531d65302100c55d00c216f400a804b0ec6171c3b081dd04020c4c76a86650fe6191a189c55d00c6012c032839b07423a44749818f062508062ae839b00c601941d0820108963534748c351068935361c983a10626063c0c5985d1d210c4e02585b50b8663441ff83128403157403085bd0096171c1008e330fe71a24275420187360e942ae806100ca0aec00a81750ec61d840ee864704024aa4be1455d888a05d4bf8404b888a012c2ae87f28097012c0e38d4d1d76071ca944d4d809611ac23681751a9a5304762874b0e86630cc798ef331d63bfa762c5bd081e07742da87630b8e0e9c3388bcf02ea530478098eb1de935363b08eb71a763c847644d3b8e961d0c74898f31d8922663a18f1a8db71ae437e86da8fe707740258d530ce216f420785b50ec6171c1d38bcf1ae6071c6b187f31132356a3f9c4671abe149c314c7431add012e0ee87610ec6103c02586470d2616f42da85c7074e2f3c3298ea308ba11942228175074a0e6c2ae8d5b1a9635cc6b5843d099e0b1469d82b104761ce4605455d82ea5fca025cea308ba11842328415088a05d4337804b1ab66334779803b00ce024c0c787511d29012e337866b0c9e1014267855d009601cc0338d4b1abe359c6b78d3b0cf613346b586b9056218a47448d728c53075c389862904371fcc10d455d8cde10542da85c31a9a18ac22184cf0cde19ac78f8d5f1ade15743a18d729e3f103c0ba83a50b8e0e4c0ee8df30126029c150802129d20812751ce33038f0774332970e82eb05d40e3825704b60774329866f1c66551471f4de19d421d3c74b417582ea388a329c7630ec2103cc28417582ea194c0e3825731ae35da6e0c52930b905d60ba81c704b638ca218c3930736186c1fb9374863750440404175838e05d4c5f869906361d443aa8f1e8637071c0ba98bf0d32095cc618ea282eb071c12b954902ea3a8421881f903e603ac0728d8f26ee37020bad549038e095c0ba831b31ae3c8a18dc053038e08b4218831b1bc254c43d88deda5aa63fa6f0c16f02d237841a1874b1bfd10c63b0875f2f5d05d6aa48ec5086205d40b798cf1d6d10c6aa48ec508b219e4029822d086220a441387b510ea02040758865004a364c75f8ded063639caaa4c1c704ae551299fc761267d55163a898e0a67f1a643a04e898ec23c8272bc7431d11071e0e38e128aeb112ca3641c78ca6071c2ba8e571aed3c8634b855d0e81395e3af836d0f1915d6c7695491cae116402885749caf55243f488710fd64b54c76867b038e))))) (q (q (q (ReplayFast.packedGroup 6 0x123624692f2883b10a4276841d1ac518a6025862901e2352c6b5823b294925e6c4887ae8c5303c411f98bf0d2205d4a638d730e96353c18a8628913311e49794869838e1072432c6912e411c4ea8b85388dff4bcc11f441b8b1261da11fc23f01e21c4a11fc71309da106c0ee823f0cca071c75686ff12f23b6425897210ec61d843448a470c8d1bfe20d823f038e1c4c3868df4847f106c11f8e22855f171c2de9336847f08fc15786ff12f2359a37fc6ff267a21943a789791e2d219620787630b8e0e9c2de85b503ba3bec77f866b0e862f3c78046ff807605d41cd83a1102d0abe11f840f0e26012c0ba8763074a1d841cd85b50b8607747838ebb1ac636543358da30ca6191c2598e7f0d263c2415e82ad194e302424182371d3663cc29a423f855e1bfc7198e1d007605d41cd83a1047e205e03384832882024c9e0818f069108fe0ee823f1d86194a3ccc18f012508fe71d87130962384c0ee87610ec6103c34986470cde012c0ba85b50b861e6411f886518511e660ee87610ec6103c34986470cde019c01d8175102e120c049818f1c2d1bfe157840f0ec61d840ee8d631ad61a4c323866f1ade1b6e3a1874f1ae63a246af42af8e260abc6a984b11ac61bfc3768175074a0e6c6e48cb5186e0af4b33833731e618a46b942af8e261bfc207804b02ea0e4c2da81dd0076019c3cc864b10d212c44438d1109060abc44c86db1b3e19bc3a78dae855f30dc37683a507360b041868cb5055e35da434c64b00ce1bfc376840f074a0e4c1cd85b510d222641608dc5061a62a47384899813e4d8c046802102224962434c6c5074a0e4c1508d93096a0a3463f4865890614d236dc41b03ba34ec01d817504120a142de840f03ba16d43b185c7074e2f3c32580670e2612c436d887f103a4f1498c8db100661d24aa48d7d090650723ccc7130dfe3aec258804b0b6a170c68884833172012c38984ed1a221bb40ba839b03ba194cad48e7f257e0ab465a47138836012c0ba87991132219438988691daa3aec6b186551be650446cb486982ea19940e38d57092e353469b8edc8e2721943cc88990836012c0ba8d8f1d5a3b5420286550cca2624a8c98f31be23b7ca3688150d5a19cc344868b0d1e3b747708e750d721c4c0eb88689313106c7498ec51da62624345874d1dc1262620d8e930cca22640ba87630ec21d7c0ee8647049e26344c486cb12f9363e751886590ca363c3cc4dbf80c638426c7cd8f1b2f133471d4d8f8836388a69bc03b0dda05d42e385bd310121963cc81751b2e363c3cc8d970cea226437e864b009605d41d2839b1a6e354c12986a710e21fa46df88651ce136fe1568e4c9a6f1e6444c864b009605d44438dbf1bb634dcbae8d6f1bfe4b5443994291b161d0c19b8d729bff012c9e48743000235cc43583371a95376e0258253285221cc96a98949b7f012c34e9667285221c444087991b2e19d444c86fd0d7205d46df86f51b930a9c156830d1a9536fe0ba804b0f32226437e94291b2e039443888810cea1ae41d2839b0dea133c97182ad061a36fa6cbc8990dda192c20d804b1d5a221c6cb8ddb285221cc43892d51b9262546ab4dc988363ab444c864b009605d46e498931da6205c40995371be1372603080651b91376e20d82510476094c7498e751bb6355a44cc41b113237d64bc8ed89bb70cdc1ff98fa913305d40e388991e0e36546d180eb1ac6363e23f97f2913313340ba83a5073622644328d8b8476384a44cc8990836077475f866b1a7734ecc744899881e012c3b185c7074e16f42da81dd1b1662eca14866b0ca62f3c74f8f1d31e622626c5c8710fd207746c58f150cd6194c743941f099e376a6c5c87325aa012c0ba8705185e11ec4bc81751df6204c3a78f2090cb4b8c186479988363b3c0e38ee90e12106c76781c71dd2103c3b185c7074e16f42da81dd0cde2f3cc7998ca8e133bcc218c7430e9e3bd47448ee6883737fc0ba886508361994998441b90ca106c218842902ea1e640748dd5115a39fc11c82371ac63a6c030972b0e125faa3ccc86501de10c421485c70b7a138c20d8431085205d44568d8b0082363c12982511a961e647364d8f8476106a3ccc0610f325caa6c5c23b1b1535de6ea823b1b7d25e63b1875f2ed1219621484312e41214e2e393808f330244384c18f0935106e20d8e1c8d8f0164a19441d8d125c8220dc407009605d43b187610ebe077420d80330e1219543cc866510a612c461c897d12f2107432388150ce61a243458c370dfe1b1c78e873510d1214e3cc86650e12195420d8033020610c4025817510ca5c4420f98f3102a207c74a932b0f6a35dc6ad803b09324f04a398e0910a63bd26bbc0531aed219608195288f33106c08185b50b861e643848655083600cc218804b02ea1d8c3b088651dd212c44be841d186e205437f87e91e124d446c748658cf21c2420d804b0e16515a384c4310ec61d7c38497691dd91c2620d81032e22106c0818431009616d42e1853d0cde63cc3848175009621942c8858f185230b427a8c2e90cb63cc337842902ea1d8c2e387610b7a0e6c1d088650e661ce44c1834726a21382436d3512e412196025817510ca365443680ef1b6121b63b0914d267e1d0473f869131a92196783914d22751c263b1875f0cf2515c38186e11e323a7478a878b0e96) (ReplayFast.packedGroup 6 0x1aaa291c4652e0d143617883c92b91100e95b94d085470524b76413783b2076c1c440f78bb256fc6c240ad9b62389c71486d1224101de03b80ad0b361b22056c0ab00ee277c05680f70b3e5d5447340ad8156368c056800d003e006c00a80ab147604dc45785b70b6a01dc2cf859111ce2944b7989cd0bb218fc31c86310c86100c45387ab29a2554c15144038c7e18e431886432bb64b04151c9a9056e27ba07bc40d08261432055c0ab015a03dc42e81378f8e227c75c84b71b0903de07b85d9306d04162c488ea815703dc03b85d90a4602b403b85d9081a217442f87c7113e1f0c3cf8eb924fa3614019898d0e3e1b1445c88150af2167c2c892c111be28e44f1879f020a3ae405481031176100cad780ab13421e5c15180eb026e5c644be4149816255c2056c0f7081a43e405680f71b2e052403b85d91d721f2c3e3883710ba18242d584bb0a4718242f38d9e815b02a429180b1015e02b2291c7650c7e18c437040ad81ee365c0a480ad0b5e01dc2ec840d1342367c42e88b9092a167c2c8852511be28e42f48daf0a4651544be82a313c536be03c8f569b3f103c209860b0c1256642c485ed1472237cbf2894e815b02b4081879f0f8e1f3c42e88a90c1649f42bc871f2eb102b62068413015a229c41c8dbb0c1502b62068413015a49f26cbcd9f1b2e103430986191c3a386c94841498292368e2ec87650c62190c20689df04464b0439888a70a761eac081879e829303dc03b87650c62190c0a489df04461c8c398859f034e007c006840d11ce0424098908a9b3f103487c4d938c72190c3a04149881a367c87c40f780ee364c07b8149147d1b4630b8611252105260a480f7077e166cb5485d92582277a07bc1490af2176407b86d110ba4dfa07bc1490bb203dc42e8da281ef052427685d9081e368c42d859101ee22ac51c978526e1368e2bc937e9b27166c0a4c6c902911c561ed83f2829310340a481a70eca18c400f8015001a190c00d8a3b0e2a277c05e80b104461c8c398900e93bf088c4f74977896a43fa0a4c40d0bd625dc0a485d90c0e15ec27b8a388da30efc3e3889f2dba3ae20a4c4ed081a22e4457841108264ec4bc3827480ef1b44514807709ee288203bc6d1145201dc2ec840f13be182c30485e70bda17a44a58a252b5605242c488da93bf01dc206897790ba22e63e3889f1b25143628685348e2b12cc2588d9c8da301dc364c40d0826176c108850d8a6e12be38f81032d3108462068413311101de1df81a7001a103400d8579144201dc05e80b11d561f1c3e7885d11524d646c28a290422186c30b86111d7a360c9484211881a40446d984b11b46408a07bc40d08261f1c44f879f24fa040c056c71f0a7901de2bc8a211b5e22e42ec819b0806007c00a800d081a006c512858f1452181c42e87c7113e1e7c75c94d124fa3614081802b015212bc056899d0e3e1b1425b86d10d921fd438a80f70a1a20f4001859311b6554c4ef82a329de25dca26809300ee08447bb4daf8bde28942c78dae9b63186c7228da29b5f17ac5144da38c36183c30a8e472521367e30d8d969b3b5aac6c24d97881a44126c9d27d2c5e1e7a197c32f2879363e31586350dc935f603293f49aa7013c6a94d778ca21a9a6a9c02702d209240404d4f9f6e091c7b64d4d878a55fa69dcf5d01ca40f269bc72f2b491db61de86cd0ba21db25e7c3c5287125ce2598972931b19546fe486990d2448c88a8451221126264c4909f0a8e44424c4c5450a8642aa4bcd4610a6d071e32b81c690db1d44887486990d2445c22a910690d3119c227910a90cb025c1fb8821878e1e2a389c247048643b237fc2471c651a0e27684e48aeb194412394fe874f1af4bce86e086271774c3e41c78516090c99341758092012c6ce953880970c4c0e3804b1dce08fcc5f8175298e15d474a83151de61d3c3a283a68aeb1d343aa83a79dea1a2c774404b82ea08fca6383a72a6e0c5402592f308e6122424598bf2d6237ac74d8d4f1d2662d434c8e6d294e09044bc404b82ea0e9ca9b83131bee08fca6383151d2e62fc339804b25e6122c24484731abe3be476998e5004a09540298820874f05d411f8313074e19c4a8b85b50b8614e21d3c313047e1bfc24483a71bc23a6a1d3c23f0dfe1224189857506260e9a2bac7510aea3bfa1d3cf0b0ea63be2189c31302ea08fca63839307423702189c1c7047e62fc0ba94c7062a0e9c34c868326820c4c11f4683847e62fc1d3868f1c650e9e0e3823f317e05d4a6098eb074e21a477443a7874e071c0ba823f298263ac77a94c7062a1d0c77943a782ea08fca638315047e62fc348868b0d2e071c0ba94c1009663ac7678ef31cf23ba4778864d1d8d071e11f81c7074e123c97943a7847e62fc1d3869709da219220ec3bf252e36121d3c3a7083a62d41d393f1083b071c11f867102ea16d42e1841c8c533b7478e85431df90e9e0e3823f02ea19c42da85c30dfe123c1d3841d87fe1c4a1d3c1c7047e1bfc248848f1df23a8c76a84ed317e19c4206804b0ec61d8474d83a710da39fa1d3c2370d06529478686911e11071e0788175047e531c1d38315083a355c6b781c70db6358a1d3c41d047e19c420687630b8e0e9c2de839b0b6a0e840ee80f11aae194cc59441d885213b43b1823f081a1d84338886d047e62fc31480f10839)) (q (ReplayFast.packedGroup 6 0x253a78cc50109ee291a788c5e32eb13c361e283f69e171274780c6390c62103c206849b01161ab277fd85924de3baa4bec97d081e103487c91070896445a77cc8f100ee2302773c5cd1232067c94849d7920a01dc4eb47d192a6271c2f683dd0fa2181276fc50131053b6e207840d1db6589c2258edd88b23e2a76dc40f081a46f429191f09dab20dc4304ed38a5644b2449c3570e461ccc4494ed1825a14f26fcc4c307e52996bfd885c94c3241437b89be94a3173c5024a29ab1e2172507c5d10b9e29324f7c60525a61bda4efd16d045e464a4e6c10902f524662e985cf123126b62c4857b11c5261e318864312b354f4398492580965322473c75f0bc24a4245dc1ad0f8e202c38a48a38f8e202cb374381824e3ab2183c3570e460ecc96095b111520e04b2742cf878a082e1f183f6836306c453082e1135906c6530820b059e06c44928e93079e17fc2fd895914a20ceca5088e6859f277c17d863f0c62190c3988a650e461b8445d9138836329840d8820b85d2283a0d8c20b036227341b686430c6218e431f967b059e261a105c6430c6218e431f967b00ee29941e381b1139a498c4f781a71452007c00686fb0dde5284473813106ba421a0d8c631001a498c768820b130e27bc1db81a7145237e453285d90e464a6445188a70ffe1eac18381b1135a02a499c4df993de261c1ad8631001a082c31f86390c861d7c1e3967b0d5a1a846fc945122aa079c4d64df98d4228a400f800d06de0b6c09889ad210637e413d822f065e4212768c3e506da2192762d2851dd536be1e98730945328a447381031d8a36ba764c373012d3b160818413081a178c29e86310c8654f47624c8b87b6322a762d6110e613b0e20684132f5936be49281091b5e27ba75ec3d303793aee1b3949e9d6f178c29e4daf9d5a36ba736c3c11cd93ab620684130e5e178429e4ea78d4a3d7a645c3ad191659ba751c793019d3a8639c92b128313a768a882391ee528a632186310c7218fcb3d8e9d0b3e164c51486ab14a21d0434f873922693a7e2fe97e49d3b040c3188643081a088c74dc53b0e623a5e20684131d2b178429b4e938ebe067c2f292909d0f3b6caa54e75a3ae12dc8114e6d85e20d9c1904e2985e20d9c1f183449c434b4c3054e118d425f02704ce471c8a4a42702d12921d60bfc8634e0182661ccc2b942318462622a6ffc4f70c1137f698386028423084431c86310d5614149b74df7944228c431f86310822104c51a86e10d9638d478c85ca9beb00540068d989be302cc7f64deb809639747838f152a5e369a108c6c9042237ac4ff82e9146137ae207840d1bc3141424d4ddb8bf255d24e9c95f0192274a6e4cdc9148e1b544d94dc98d961b344d04dc59312428a6e0c5f50add084693186310c860f8cc3d8731042136ee2c2858b11cd36d61f3953e9b670f0cac64a3b87ca4cea364ca3b1b66115436484450c7218c420686ab21f936ce20686c9081e43da364ca3b0892118420786c9221536be03b8a649b47177c3104d9f8cae62aa6cbc28b1af5364e14598ae947f16bc92c4a3b94761b248914a3b9476112c20690fa9477103c88449e38512409a4d4d82f08ae11b423191c0931b112422a8f8e83e300d40f848bb8c7e18e431886432cf628fc3658a6491731034209968490db103c20994ba8e9711847cf4659a1f644242268f5c8a331404535423f80ee1d9431f86310cb208fc2ef86e1123224ac36584f9223108fe03b87650a3219643a5823f0b36196498b423f860224542ef823f081e388c3689316847f0c0431f8639081e104420684130bee172c11f8e0f2e42138c37d82b91c2608bcc6f474b8602146420884131c8e18942cd89150bbe1d2a40dc5f71da1196628283010eca01dc28c89150bbe104420986590e9717dc2e546598a0a0c0451887650c7e18c451086e11e3d146631f8631001a103400d819f1c3602f448c86e11b0212dc71a4301881e103428c4077881e103403b83010a3314643a586591b6a388422380ac8e97103c711844b0d9238ca32cc6590822104c3a5881b0c22185c2e5481b881e1b24434474b8822104c30986190b95196628c840f222622e422480ad225914666cb840f081a387488290f71c36113c36890fa860301dc222840f081a22ec364851921ee43f422c84551eae43ec180860b10ba227c93e8659031e1d448724659802a0034047430193be1464206840f21ee01dc36490fd08aa43ec22c8f57034e1d9417d865920e6042418088e7031e439232cc01f001a062c098430185f618c4321840d06021cc4880451980ee22ec3648445002a146422684490896448c7af874b21da19640548eb9281e1f1c3e7907910ba22a4305927d0602277a32cc0770a32112c45d86c9088a1124891844d1ebe1d2c8768765003e0054006801b1fd600bc436940f29fa023c83c90a502c203d44c69287103619624c6c85d0c1628ea32cc89f24fa1964210486d8c7e18c425b86e1225d1d2e00a800d0ab5146603b86c9088a103c00a800d221611942308f5922121464873855b831e023a28cc077081e1b2488584612212388c20693fb082221b428c874b2222156c6c9486d80ee103c364886d221522ee03b88bb12fb103c206897d21ee114487e497d888e117488548bb8d9201da45cc40f081a441422391128d9311142dbc6390c62) (q (ReplayFast.packedGroup 6 0x216c93684d112be5df417389328c7f36c448a81b089a308fc06184d125bd16be6d881b1047e18fc31c8631081e1044321972709d613942f385fb09da23344d6937f10b649b445585af0ee2032419d89c68ee307043e845af9b6206c43b8893c8037274c2d78db1036224e400d8dbb135a162446d962b1189006e6d881b10b5e17ac49c801b25b60f84462895f11ee498c28089ef128516be6d881b1003624e411f840f082206842ff84eb01b6239c77c986113ae1624ba3401b8c7218fc2d786430c62006cb938733127208fc207801f002a1044466892b09d617ec0af88e387c63a6a466c8eb118a5b9c466401b9272238c49c85af00361ccc1f3892b14c30d9c97e401b87ce030c1e1801f002a003400d95cb289924ae6d881b112561404c3f885b10ba22ac3e38a611e3317acaad48e38e661ce447149f58b122932495cdb1036223ac49589f514ab17aca2a45af81860f0c6d8823f07ca09ec51885af03420ff41fb878b0ebe0cba2d7c23f01864b7c0638a3104f60f946d883c30c7218c41fe83f70f1629543af8f190d5a16bc1974f1987ca5e640614a559b6206c4399892b12be174c1f087390e2229542bc886c9e0314046fbc3df313928c61f292be8563438489f82b1208d24e6be280c2922b08fc20886070c1226b427682751bed23262f58dfe818728c4061892b05c223fa37ec1031d59030e6d881b10dfa23242e98f0110ba1f1c42d926d2c52030c2fd85ff134e291c49c40c39b6206c42e980c309da3c0442e87c72c52216c48a823f081e104479280db09d5232646482e111d53c0606184ed1b6260dc0d84e9b86ce543a73ac5fb0aed291e1f092fa9463178c1e2801b2cd92886b568233049a46324e9cdb1123206c24d9d1490486091c1179170934318c4321840d1d351bf6b8b86fc933b3f94861828f221926460578ff28dfb030c2768db1036257fc37e83e506de21923b8c3df2ab6257c4e987108dfb1dc437e497da58215ecace46fd8dfa24562f5860910b6217445587c72c7a26ccaad89908ee3174c37ec90512565b9c47b45b7878e528224ec2f106ce4df2104c589036104162c48606818736c40d880c31bee041488c863f0c621b92082c209018625f40824209818616da082c99d14421b3c51840c38c7e18c4207800d081a006c2228f190dca041424f80c3218a082412c80bf0ee2127437e91cd110e406a24ec23f203e0a3424e46fd8c96003400d80bf081e1bf452389b30166404c7638ffc8ee308fc207840d23e648848e7921b303e4612061c63f0c621b9478c89151cea10340828f19001a006c0618771239a0a2c4d084b7017e406a3b8d6650185127611f840d23a2003400d89a1096e02fc80f40c3881a18fc31886e51e32473c32e8105243608fc910840f23e6111424e9223122a1dc4082863f0c621b9478c921b047e48841e3840d081e126c222800d003614ac92c80c32a5e407224ec7510e86468489d83371d8e4612082cf191b6206c4839840d081e1274a8290c50c7e18c43728445047e003400d8f01017e4044082925d0512403a73ac00d081a006caee9225018639d47909022a0e7126483950838bd658ea839c00d003602fcbf34915922a36c43c549158c7e18c43728f19122a18fc31886e52f1d404611f840d2396485490b88872031403e2c488c8910f19544434f2385660cba78ccdb11e3206c2790c28f13413c7e025828b21893b9e1d28ee69e3b11442358f889b6308446d8823f10353b6ec2190c49d7757dc95995da9d6f06c42ce82109c430dbca284df789ee13f45104df587823aea471c40f0826238c2fe815b0aed3726ac5979294d7103420981211d6d293671086f693773e644dd8fa68b930a2c2e44a35896612c47f649bb88963f1a48ad2251b9229ac4dd86cf14991b46a8e852b2c2102ae48a80ab146916be026870b1c61137e87c9845223113460638d8c847f18e431f86fb09a23c8c790840f0822137c6fb85f709c60ae478e85af0b42165411f896514b60cec47845af9bea00540068f1f201e291c2798edb0b5e023c368818f31ad403e6fa8015001a3b6c27f8d7f00961b442d74f1f9462288427c80ac9db73b6c27984ff148d3c7631886390b361aaa773c04b053937de26f84d10f1606c478c91208437086c41445af881e10348eb91f90896487a26fc6390c7e1bec6fb85af0bee06c426f85bf0ebe134400d8f191e3a0f4cb36827b22421e4c1f297b128a137de3af8e931bea4a442ee8f1e89a33c842688ee70a0a18546fb875f1bea4a426fbc6150c3637dc6fa92910c7218c4355840f081a63247194ee79dce18e431f86fb25b206c426884ed1e4215e4376860b1e3a3a4c64b900e9dcf06c42768f210af218e431f86fb25b2182c42d84d10dda283c2078411261658b41ed8946941f3b9c3af8a0ea01f216c42e88ab113e57dcbe74f25881e1044b1689389e17103c2068f0a9e47103c20885ff01b6138a790c6ed0c7e18e437d8f211e464b6410881b10bd63c9445987d91072403c2e78f190c11403e10881b10bd6103c2068413129e0f840e1813330aa28e497d961d11bd3c9610881b1082617ac3c095f70e664ec43ce89529e474b6410881b10d9228c44a585eb2bee22cc41c94df14413c861088f1f83623c7678c863f0c721bec96c86ed123217ac985860906fa0f8442e88f72bde) (ReplayFast.packedGroup 6 0x1c3c32e824708ba18fc33b867b22760cdc74146438cba18fe9ff86319b8e21ca2d7c5af04be1aca314c28d1b0d16be7238763074a0e6c2da85c30c521a3431885af1d224e94a8a85348c631a3426e89948b5f1a342da85c30c6216bc318804b0ec60e941c9839b0ebe09a431c82bd053a190c6b58efd1de23c5431f84690e1a31da321c6430096431473c8eed05160ab43808c528c87012c38380f11a96351c6b382ad0516314a318ce8907420e6c69f46299c8e18a43598269045a3a4471187630b8e16f4270931f0d12198c37d8f1b054e35c470946299c8e1d8c1d285bd073616d43af86290d121e2c37d82bb09a6187a314ce470c62388c359875f0ec618e4134822d0ec218a43c683732eca190cc6994a51c25190e2da85c30cc646e4213462980960e941c9829d0b8616f42b68d6b1dfa18a431f845718e518fe0258e6105163c5231cc65f0dc118c62de85c30c620ce42b78e231d2218c42a0868b0c7218fc32184358d0e017c21a46439cf2114c2238d4b1ce209a469c463f9d2208b4a84863f045e39e42238e708c7f012c86284471c9d18e60258e0f1c2608bc9e746318ec21a2c3a045bf855a314a2d7d3eb277a14d2209c03900c6060404744118c561d02207c3d90762174cc2781ae881b0d5477f43818a1e163c29a432b837a14dc29c8301808656ea150c00d05420a7404f92ea847f00341f4827b05e20adc94481a507225d5c01097e31389084621e852e83631d7c3c640ab81562a7c1ab8a9c81570d741b08c1080ef00343358e8e803f00249dc401b83320cac0c94015802a3d7c11c90d8802b094c11d8f52801b36c40d8801f002a0034207840d0bd6006c03b82110af21b244a588e70f8a555405598291342040c92b4211842208fa055c077003636c40d8800d081a55542c981270d923a5c055423f860235a4063823e84231ccc03b800d081e104c108430180ee006c00f800d1296164c3644211829e39d203bc01b1b6206c400f8015001a01dc4a589530b0a322cc3b89430702259203bc0771ad2031c108823f1b6215ec0d8423f9b6206c400a85eb2b9e22cc41c823f081e1a0c30542119b6206c400a801b07b628942c2821125b501de31c86430e82006c00a8db1036208fc20784110e7228942c2987714b61d7c27e860b10b658b493685bf24aa3634b3180770266031c2d789a72ef60adc4c1835f0c7d08466d881b10b9e28e2104c57b25b5006e00d8db10362003420684132c3a246200dcdb1036200542f5820909da182442d88ab30921ccc180886d002a36c40d885eb041213b4304885b11566124433881124da003420684130422495400d85472c3a247c3a68714803736c4180801b0ee10c062cf800c8423007c1084209802a0f6c6d881b1003e003478585790b324b6c104963304231ce44a94209847e103c63540ad8a96442203bc2dd0029007e0068eb7002a007c03b83b10ba60824006892b10b6219c4558811015a24ccc24966f07d6051c1a887332a1e27ea00fc209003e068400a800d30ee24c43af85e1252217f448f8c8b07022422104c209003e003420784130af660a474f891e841315e436481a1002a069c1d880770af608243af85e111723a5c948872f020617f44f488a324ad0826006840f0826296c74f80aa815b06843af85e12ea5005600a801faa7a00343188643037236bc5354015803e00540d8401f801a006c10885a1060227fa00ac01b001a0054b8b8946802b006c48885eb0ba60054304885b115649b411f840f08220f846c680c709d617ecadb8a08802b006c27b8a04801b00340d88211015a00340d8823f103500360068015003e1624460401f802a15e478880150af2007c0968ec2803f005430086310c8626b439888cd1d26179c2fe8209003d14664048eea803f007c00a8579081e234446283ad1dd6239c404401f92be005600d8015001a244400f8987003600540068911003e286c2e8892b10ba227c96089dd081a104c2f18ed0803f006c00a85eb003e2944303401f801a006c00a89110dfa3a4a00ac00d002a08fc16e82d105c623fc00f8904802b61dc00a88f106c21464305953d0c7d005674988eb119a18fc30584ed0bfe005231fc3db047e219c40883f305ba0b4417183ad132e26fcbbe896e802b006c96188cd1d2608fc31c840f002a190c2fd84e50e824dec31f90e9223e0dec39c82dd2efa269a31fc4f70c7d1bf642d926d0bf617fc46f401faefa23ea006c01b034e00344a7885d0f8e007c49c88d71266495c37e88cc9273180400d86f712725b044ee401f834e006c00680771df224e450d400d8af200342c48ef8801b007c0068e9711721cbc098495f8036162446b494f8ba624ae11f840f082224aa49ec58912730d84499c5d326fe130c38a492b8c0e182c2f384ed09c12456280860a91ef522442e48eb825a3ab246dc3ad11b5239e93688ab24aa3804ae748df8036235c4a38a471411236e1aa83f2903713b440d471587621c52466c8cd00360d841ae89dc919b006c46b835711a10e6612483988fa316d42de86228ee31e4c89645af8bf6271a268c85b0c15030e1be81ae8037006caff8db10362030c2e784d10b5e17ec31fc94f11be0cec51c45af9b62283c0d844d19b6206c42ff8a0e8187006c0618db10bfe3a4c3c585e31c11030e0618db1036208fc2d785eb0c7e)))) (q (q (ReplayFast.packedGroup 6 0x866013823300a239ac10c429785220a5c1d4408581120214010490984724f2a482c09f007e003247fd27307164d9a47dc72f2d7e5aea478c5dd0bf20f4c92c90af2c96494c0e6809f001923ae88f904701ce3d9a177c0f905de1ef409e48e7913a229c93687ab0c5a071246fc5f528951abe32f86ae801b003493a48d7801a50b2468c00d30752336006981481a3003406848c5801a59e2460c00d2f69045e006811691730034b9d4145801a0512451c00d289121b60068e8490d30034b9f4853801a5b1a40dc00d285d205e006938a8ee30034b3e4729801a5262386c00d2d011c2600694388e0f003476646fd801a3a3a374c00d26c119de0069648824b00340924653801a1ca2323c00d25c1190e006935e8c7f00349884639801a191a010c00d004118c613586b08b8f1e2c06745c3807a11e421345bf808a532a2decf132a7516be2d78f5908923d5a2d7c46308ae43da2aec5d10bd64b6c303837d3039156e2e8985a89c300345e744b5a5ea4c52218c03f2a4d0ae63b085b50ebe170c398866d0a6d0abe15782b918b61b2c63042b98daa1b3466f42af99c2318c3678cec84031d8c3af863881db391c07698d683630194130941c81db0abc07685af1c8e012c15c81b100ea09bc218820101ca134c6dc42019b160e941cd82bd040110c6748846d1c5d06c621885af01da0ae426681b1074a0e6c15e8d8b0096352c1378d6b0e0a0ab460741b19c8e0e4c0d894a106da0252218c4311c8e03b474898c088630ae407684311c46384c15c8d8b31e110c66c5804b0862352c6a38d731aae1944c5e8ec731c510c66c5804b1c86384c21886510c9e192c72789691cb910c671198bd1d8e1a4471d42b99c8e03b419b8e911c861d2471742af8b5e38ca10bc25d0f3103b615c80ed007a4d1c10b42019c26080471d4217857203b401e82af0862085c12e8d7d0126063c2ae4431807a16f41cd9735011d085e25a85af05721bf421883a50736138415382bd05761bb406384dd0b7e190c1458f071db23a0c328870f042d13862d782b901da0abc25a803d08621d8c270855b30ae1a4c37d455b8ebe13742ad86291bd631dc63886cb18f1138625a82af057203b401e84310b8e16f427084e30dda031c2ad86290b7f56545cf42af855e03b225ac0ed0b8e16f49918e470b5e0ae4076803d009612d42df825d1afe12d443445bf807a024c0c788688abb16d42e19460896b00f41c985bd0b6a12d4049818f0c3e52849ba44b58dfa10c41d2839b04ba12d47748f071cfe0a2c386855d09ba3c2415e85be8abb3ba40748dd4896b097425a8e7908ce39ec74485271cae3a2a25ac6fd04ba00f421883a5073612d415d98570d26157431882ab1b9a119c6e88e890a4e377c3a18ddc8c6300343b18761131e191c33686311b9a37742338dd11d121d0c6ef463181d21c222aec28b1c6d12d61d2839b09ba0af42ad84b50e1e1c2c776455b8b7a0e6c33b44b58c5231fc62982ad1e2a3bc425a8daa81db0ae421885af009618c4076855b0aba43140788d468abb012c31f855d048e2fe4137865310e621c4978932b109a000401394331aad194e12386531dda3b3c38586db8cf235da329c2470e1e15d46bb8737066e3b82076c04b0ca64a2c36d90c51a8e03b46c346db851237ec6cd46538c8603c43414631857216bc025855b0c621a0c3298e5905163c1a341c04b1a8e0a2c6b346538b5e0ae42ad86311c6e190c23582530e1e012c145865304de30ba329c04b03be194c3368e650e860cdc73346439e3e3bb2318c429009618fc32190c51ab6091c01386311099190e0788d428c7f3ba40788d628c53012c31f86291cb918fe14582891b4d18c63ee87e90c6239e40ef86530cda1a0a318c05131f1156e21887630ebe19a4374443180960e941c9829b25163b9a15cc5af1c6618fc02582b9218a3ac432e82470c863bc4318804b218a091c3218ef10ab6631c3b1875f08623bcc33386e88ab7012c86282471d6200d41d28393050a0a6c42692f110e650a4c6398cd08ca356c01b80670ab5190e758875f0c86356c36d82850dcd1b6e02590c5006a1d8c3af884d0fba0e9c37087e9054e199c72686839de61d0c38346438c861d8c3af86830d9318cc370464380960e941c9875f1ad90ae631f804b074a0e4c3af870f1c3a117415c8643145a35b4341c2af074a16f41cd83a10b8600dc34186c910a60aec445825d066e0cd440b85708d93003401b83a10b86027ca4b808e855f019c15746439c761bf433a845d0e1e091c32142b9801a16bc31f8e1d08ba1d8c2e387610b7a1b2407887711ad6397cb848d6f05721b6c27147718096351c123864f0c611bf60258e0e8c6318c4a1446c9809609bc709845d0e1e08ec61746838ebe0e9a33bc08f2e6a4dea31fce1d0b5e18fc02583a507260a7436486830cee19ec37e8707096231c41458e67066e392a383cef5066e39e237ec45d318e63347448ef48d93012c1d28393053a16bc72c8ee9051612c43868c7e8d07195402583a507260a74385868308961174c6398cd08ca431478f8d5b006a091c4268067031e1f743f087e910fa1b2425b8d9b277e00dc6e6809328f2097473c46c99e3e2fec9fe825d31ee51e473c46838e1619540258683218a12c463882d9258a1a9a341c70b0caa00d4145966a8c7f012c7768e5d1e0e) (q (ReplayFast.packedGroup 6 0x2ec528877692b30f14005801901760f04c0489592f4219140ee8fed21de432c608976513260bfc89c4959878a0f04005801d03ba0de49ae8fed20f6304439448d38016004c00c819f016b02ec05a48cf83c2078c1e19833305a0ea2466c9f30e46299a463c3e7078e4a8a462c245045e3e0232cc1df002600740f1972302bd16be2d786589003177cc3c47ef8dc260ca318c2dd05d226ba18cc633001611cc21342cfa50a236a138c5f70a0a18720f4c3b72f4900b6320863303be002c00981e303ba006401688d303d21c7c1388631068a0b3c18f88cd06460f341e080bb03023f747f086e31fda0a2c69c42cf8632264c3f782cf11a60c644c992d903c624fcb5a87ef859226f2318c31903d21c7c46981dd07c6611c4b5431983d2234c016800b03ba006405f83188c1b067c3af83d325450d9631d81df0c8a1d041a543199fba0bfc7f04271859e234cbfe41e991a60b3c01681e907c60fac1f49661071609c4bfe97a1088a08b4320863b03be0c62138c63b0c66077c0ee83650c6209c21b2c1df0016004c00c808f037202ec7ef8a011fad0c6624284970df60c645009043294a40e218cd03301d243520f4ca3911a60b3c116802d03be002c0f181dd00320d1c1a288c501763f747ef8fe103d214ac2938fd91fc63f6c32e8dcb0fba1f943f4881d27b2107c7f28445284107a6016800b003228e446280bb1b0207846c182cf11a6078c0ef8347068a0ea47f08fdf03ba3f741168fe906323f6417e8173118e053c3068199069a3f949ec87eb0fde4bc440081e905ba0d92463c8cf117a231c397969711d90c6618c853327323f8c0c080350cba3c9c231934927b523160ef88d303c60d1c3198645118a1d7c4ac48c5833e18cc00581e10026078c00c88c507520f4c9c74a3991a600b400581e10026078c0ee80191fde38f48788e3f219a02ec29888cd14720ea40d9907d05fa25ae4b589929473077c86f83eb07d259848228a01b01e0aac4e04971a1ba4122469c00b003200b4167836906da0dc405f86330c8a234c96187311fde25c44c7c9930e4626da4b8c6330c8a1cc47f7896b0e460b7450b4935919e1c8c47648d3801600740988fd90e5225ac49a82dd11a525ae16e89d8926b04245e747299326231c08488fc859f0b3c52d8966859f00b40f081e305b20b3c6c18d8105ba25c41f183a9078e0f043bb4531833e2a72167c00b003202ec16c8531059e6062298c2d9005a14c46c08d83059218ec319864503c625ac1f48729126a0f1cc0c4935859225ac1f4802d0a62360c1a8893506ce28e44b84935805a14c43bbc96d131618cc32287310e463fba298c00b003202ec16c9819033e18cc0ef800b03c2004c32281e303ba0f8c1e2836f06ce0ea4046875f1c1e384c6a18731046638fc28cc96d0e46262a016ca6b005a02cc4bd802d0a62077428c836d051242fa28cc02d0166280416e802c83db322c483402d8a6229ac4b3802d06d20db44c98999075a07b43bb92d9126a14640ef81e12f191dde5358967005a0db46a541ed87d2603a016c02d131e0b544d7402d83ba14c485f802d03be434c70a8e1714d6259c320863b0c6619140f182a707d24f0c394834717f61fac97881ed264e43bc32d90f10eee1b8a5fdd3d9042a439c33d80eb284243b42428f548a63190431d86330c8a078c0ee835117f614c463583e91aae266437183570ebe264c1e68729063e1dbc7224d578c8218cc1fb83c70dc531ae5fd835103be078c63589352c860fac1a38d3f8c7619143a04c6b97f6263c0df80c92cc234fc4638c6b118e36dc6dc800b003a0f8c95183c5078223f40988993021240b269fc1dd17f6263c06481bf2cc240c46db8db906a2355c69f89a32c461f4c3e3980f13320f8c95183c7078a0f044db88fd13260bf43cf4d57837e59844c780c903be0d2c823814f0e72268a298cbfb06a2077c0f18531068e0f8c1f48d4bb01e2662298cbfb06a214c431d86450e8234fe39981df03c63b9449a814f270e5ca44c7453197f6231c1a880a903c6077469c835d13260f0418e831f0a62040c38f936711fa5a64b5d89b69a73231c635c36113312fee5fd81dd18230a3414490ca97f7190431986e4979f0b744864a9d87c60f149514a6b85b2296e17389ae94a3259c05788f894730064009800b03c2231405d81df03ba3f847ee8fdf06d20dac0468f2704660b744b3407787d209ec160819f079e0ea417b82f900ee02dc05c8020945b1cbca754a25843a4bf250dca1b234e1d148d94a1b8e8e1d3491a4a0f85821bf415d4a09931a3e22502c7c52de127feb49885a93f7003c00280bc93df0f9cc3d49e99af2070a4eec2f106d60c824ebc5d701624a524e9c3b1115e22cc3e387d9035e03846c649c786f2521a4e2c4f71ced26fe1f68930935b538c40449a7a60a139409986ed2d6526862be813507c258c24cbc85b020926562be860692a70f142ef90af12a649624c3c5ff130749ccb6b870892df15f49ac496587b60d844afd5b724be1c524a9d897120a54d24a7c5ed2d35252e21b9854928f0f6c46d407784f60aec95080770535034e13d80b701a657d245dc3b11175250e93692549273143c9d846ff87b60eb4b68420180963b9c70782010dfd24c62fc9253001a0732495d7310385247e1a8871492331f1c44f879f251e1daa488c3db25b5) (ReplayFast.packedGroup 6 0x9c416b814700263a8a0a3c1e30c1a0f540ef82d105d2273c1f681471486256c2e797d32e964c2a05ac5d709ee5af400ec5eb2c6d004e3af853100261d7c05a83e5119d004e0e982d70c8218ec3198645002627244aa96e72cf5004e1f181d32cc20f1c3af86410c76077c005801325461bec0a38e391aca007449d85ed2c72233cb2f4319876e3aaa16bc1e30c1a0fa416b82e905a2273a188c59530f10b5e188878905ad0c460f1951d0bba0b5caf5957c85af078c306827194220b541f489c083c75d6c0f081dd03c61b8c1e8829a83c707840ee83c7053602d20e9c1a10ebe231a0c1d6110bba54742958620828f13dc2808a42803b24043778926803327640f6801913d627dc0c181df03c6074c1f58271126a051c1a787331a7e007440488ab309109c600c89eb083627da0e9c1ed003227ac4fb81830ba6074c00c89eb03da27dc0c1827107b210720e9c7470ea624420c1c5d3116e074cb4c97dd113a229c454926d10722044c3889e5003a24fc1ec85ed12b2071492a805501ea239a00ec1df03c60fac0ad891f0689006616b858f0c62006416b863300160074322818306320c4445e81ec863300640f688ed07b60d842b7831907620fcc40587c712350c661ed8319136d15be16b80190ade0f244db801911da0d841ed81ed0633522c524431180320b5c319800b003a19140c182d706221ccc2fa85db0a1e237c9c48319263a0e02188c1ed05ae0c441ed835107620fcc4c5880b0e3e2332188c31105ae07b41ed83510bea0ec41f988090a1e15c40ad895e8e631c7c4624659ac021872188c35105ae17d40f683390e6225fc188850f2b5619640f087151012538c4b089212bd925fe1a882d703da49c408183db0e2a22ec40485a52b251cc600c82d70adf18cc005801d0c8a060e398813124e1006616b801906d618cc32287310b2e17d42ed838124e2060cad583192711006631986450ade1cc416b81ed12fe00644629698803307b416b856f12fe18cc32287310016077400c927102061e7c3e788a91b0a1b1416e898f017a0a7a20ec5d9076207741f9898b083a4a54405828d18be263a4bfc6330c8a1cc44fb835707b60ec41f9880b0f8e49c4081986f0bae29224afd4e312c123363e388cc8adf0b5c0ef856f07166092496c59d271122f61e488bc923729242eb83b103c207740d780a90535241e1b48a24917b078c0ee84af863e12bc18e465987b60ec40f181dd0bb2262cb3988ba85af07b41ed86450c761d040ef81e305ae0d441ab834b068e04cc32c838b07d615bc49f89e52b6e49acaf9456f83c60774b4a42d787b60b5c4af8a5685af0f6c1d881e303ba17642b7898b11761c7c391810313ca0c8c1928369079225fc16b89a28adf0f6c4af41ed925a0ecc0f688bd06c20f6c2b7891b11e75adcadb456f87b6241c49681ed117a0d841d985f50b1e176c28783f31012538c47981a102b64c6c2b784db124310dc0764907925a07b445e841b124123e639993b09127202493688ab12d907b60f6837105c623e20f6c1ed1236053c0ef81e3270e0b4448043658ba20ecc1ab8ec5258107b649681df03c607b44798ee52b36051c1f5836b12420d3c48385d10af6224a0f6c36506d607b24cfc5d12fba23f6968987086cb15041b281330be20f6449683b311fa241c1ab89e891fb078c0ee8127063a0f2447e82df124d26669c485db2af50a2614494d49327557c404498bae3a0fca4b6cd8d2e9657da4b3cfc12172058c84949598bda1624469c5d10c0d23363cf88c5820649c23bbc0af03511ca62f28ebc8dc718c450882e1133118a61de8878816b0f8c05a45198ba2618a138c723127d02ee2cd8270816b002c00c80b50176146405f86288a3302d43af98088177498c3198645016a1d7c3988641136e263c37189af12da3c5a05ac0bb0c1a002c00c801303c2078c1e380b5075102ee31986450eee1ca446288d312ce0f041e285190e62002c0ee80190176267c49a89590d9a233228cc729118a259c1e283c1133e234c3bb863b0c66077c32281dd031e0de4398898b0a3214ec9f49328931718cc32287310016077400c80ba92cf234c3bb81e103c60ea40ee828b1c19234e93188c50e5207840f1896711a60ea24b3c6330c8a0f141fa8731131e267c4c9896706f2262a4cfc00b003a0624098499383be07744ef48c58eee23144db89af12db1b2c4cf48c587ee23140ee81df136608b431d86330d5925660ee89f713e624b2462c7770c6619140ee83ab07820f144ac89bd11f225b42ec87310a324a644c988c4937b1b3432297a12eca002c0ee8019119a02ee05d88c492f71614841495994ce1b3c52448c5851a0a2c7fc47298eee25ec4de8097078a0f043948959118927ce08489f2918b18cc0ef864503ba1cc44628967051645b24acc1df03ba263c28c828b1eea08e48a947298c66002c00e864503ba25649ae87310e52263c14590d08e5307748b68729213127ce145906e937b25ec1fe472985161ca24bdc77703c2078c4bd83a912f60fdc0ee81df1c92067c319800b003a1914706828b12ce49944ac935d131e1cc44c5c72920f925ee1fa897b03ba077c118497b87ea5ff44c589670daa25ea4c9c0a9114e1eac0d748c5918a3a724b5d1570512401a3bbc04d0eee4a8a4acc1df03ba36f23bbc959078a0f04535800b0032))) (q (ReplayFast.packedGroup 6 0x41fc0188247045e0aac43992f11d8221347f8828500864dda155cf67226a091c2e191110aea0aac88f87051031170e7b39135048e170c26e86d68b8711ac267911e8557116436d422f83ca438489a82470ca200f411787e125e221f443985c322761c2c145863b222219e41558d7721e6111412e96a68c7744ec035869b09ba11e4221913f099e1ae436c8765228e4ebc3c545c3848e19443348969223e53fc2e19110845f091c760884d295e3fc20bac025226a05d48678651048e08bc0728f6708f2122c888911f0c764f34a7f46d7a27e19d43828d76855719e46bb8455055508be0ba90cf004a44d432b80e11fe200f40f290e1061e62b4336822e82eb19c40248025226a39040728f670dae09640328175124a444434a8059227e4bcc222943301c220947f888831b2a46ac89d46d781ca3d9c012913521c2507c3f888271132444431d911f09164bca35bc9092255195e0728f66804b009488f95251fe2517432b4025804a12360749046804b00940308f6701e2447ca92830781d63fc2012c307219e0094246912a89131e648794025860e433c2448025222112260249502804b0c1c867945d1ece390444990e1047241fc0b8802500a2115c9ea430783ca4384183911f2a4a12247f880eb1ece098401e96a68caf03ac7b3430783ca4384a00890085d703d4782422f845e43ca155d12b0a4e08be3a89142841f060483f41e58556440c49d8f670cae4444175904709ba44fc117911f1bb244d401e847900ce07941078d7f0dae119c89542eb845e03a488f422f92763d9c32b91110556440c6ec91350ca208bc2668969227e44ec156870505161ae435b9047283e1fac3f684e925e21fdc9fe86d91b3e07ac17585d500620c1a155c2ab208e24ec7b3822f12b6447c0778ff1006e257ca93497f89ba44424afc2ab208e195c88887dd0fd2257c4b0c4dd227d257e117972492b70aac82386b78cae133c88842ab806a195c888893b1ece019c11781e5041e0aac02b80e11fe200dc074911f08fe133489f868127961fac3f692f11106367c6bd913b050a0b8435b91351afe370c89546b78cbe1adc3724955a23e133c49f485990b244fa49fc0e5208d24ee32b911101ca24d682384cf124f03c488f4859899a447a40ac4cd227d195e117805f0cae20544938f6708a6113422b911f220644aca928ff110b244fc9e587eb25e2149ca8d9142924f205422286570d0e017c1178927220600d42238449223e44ac9da90f3126a1fac9788d9f1af6544c89d82852286363ca8a4935a79651e489f84d3208d249ea2e86569033134c89f48158852206232bd135126a195c7b380f1102a447a32bd135126a195c88f892729ae3b0249ad1350d0e08bc0f2820f088a1164228844b08aa3d9c88f91032256249c01e8d7f1d8201843ee90470fd251e2493d13503ca083c7f88815088a116422584551ece440c89580371afe27ecb7e85e3079e14a492c48158d0e08bc40a8f6728fa009c32887dd10e24c9c17086a6902b1944343822f28fa205443886a70e1644ec4b494ad22052486a0f90468caf08bc32b8def2269246ea3f94fe8caf08bc9b5904700c2246c7f8803728fa1f74a93910309224a2ca5a913b04d2195c6cf828b21e600c40f5907f05fe247e2999142923708bca52913f12e6440c24894d70d12546ca8a9142921b1f9440e94ac90332064888483b8ae626246154819845e4f4a381c4cf057d1b5e03381e5041e376423c91350122023c328886b04da061402d90aa8a074ddc373964b018110b63a890f2883312c4381867508ba193c20c86b9102a2064995888110fa20ec21686f50dae140c1ef85d1041124263aa90f2920303c47b3482f8daa20ba47dc3d330810c5618a94f291e3118ca0d48ed80765402473c6f725a625ba46fc357002523461d88809101649b43e3925502ce06b2467c2f12e81154e2f78552852f012c14b48cd8b2628b2463c5e111f510361d6840c918b17acae845bf809616fa45ec033084122de22b898c8a47117429148938096548a3f7c04b29951c762ed95d68e1b176c05d46e380a22422364c0391b7d1b1e2c788de8c1b1834478464587c629821c0c5db070106c624c81b08c8309746be463b88a21b1a17cc39705f118ce02594e48c63012c6a3456f87d25ec2298c1a12d99106e10794b2874b0f2c468430980960c2217cc3a50e1909c617c871c83c30784b6785d30b9e16942e68b2104e25f2461485870c16216c433926d115620444a78c0908360f841e9819f0ebe071497d80c718664de425695f70dda4b7cb36441b983e0f6446d953d182909c62e781e12c560cec61941ed8a1e16444a541e1ad9e174c2e785a503c22c846198aa30a1e55549d48593024257fc336872f0e52307c60a804307b20d5c1d6842713d204cc4a541e18b9e2a8c2e785d3164257fc60f96cf07a634dc6458c1483bb5664016c85b003322acc3a40139bf2181a005c02d0016004c138400b801600b40f081dd083660cc14f926107a20f3c054801903da285c298890c83db006405482d103da2754298c5d92eee3ae220ec75f2f35002e01681df001607840ee841b30660a7c1c583cf26c60aea20dc013083509c61e182708837190436442d791263baa138c6410c661fba0f1c65b0431074e02d93cb276e44c20a3c7932bb9004e0f1860d0026) (q (ReplayFast.packedGroup 6 0x1a24a36904727a244fa0b4c0291ece014489594f500920d2a040c0291ece014489594f5009254641a54051810241fca8c8050810300a47b3805d0102447c24b86b2810300a47b3805d29da4444027804921c20094881923910464b54a5184b1096644ecc468ff080a343cc02e95370c75013e02e80291ece0094881844500a244ac2249111009e5fcc867405d80523d9c024867121c10146028804f219e01240148f6729ea0d2a028c04921c2196c0148f6704d200948818665090244442239507223d00a602490e1004a440c02e90f30052113423191112256079486786651cf900a602490e1047201748798025220601248708029036241fc0e390cf04ca020402885bd0caa05a20e3c0510cba08cc2de41b180ba43cc02490e12a32196a0b4d48d2275020602490e1047244fc014805d21e601248708051009e433ca8c907f28621ebc3f486e280530124870865b02d242ac02e90f3009243840288025220600a4a8c826520fe058c11c80810f624b54a3691432eba0c1a0b4c05d21e601248708169009e433c33282650dc64cc489f4169a2564eec8888049280e438202ec04921c201440129103005208f402e81b10fe21ecc4138e53010244ac0b490ab2776071a02ec02500ba440a0d8c04921c2014411e824300ea077c88881b1099a23aa121c1df2222012487084dd0dc644fa0efc04921c208f49ec41c7a47244420d8d0e1227e0ac4a85404f8ca201260129103009209847b3804f00bb113422f89552221013e027907f0092096c86782611ece097c87981df01d63fc40d887b125e201720d8c0e51aa6123a02ec0252206012412d90cf04c23d9c0758ff10052097c879822d038e35ec89d82850a0624fa027c025220601241308f6704be43cc12d90cf045a06c43f287b301ca411c2ba844d1b9d012612190cf00ba013c7b380252206012483f80e5048a411c2679111089a014c1cc87a721e635548a14243809e3d9c72080eb01ca3fc4823804100d61fba0d8c2491b950176155804f809e3fc402e80e1208d01760278ff1004a440c7208633219e1974347804920fe22b489f80ef223e125c357913b096e215c43f881d1179013e01291031c8218cc867865d00ca36941f4804920fe00dc0d8804f115a0acc38394b928ce023488884450932050489590ab00ba090a0d8c4971b41013e8238037223e06c40279111090a1aca027d0ab00aa00948818e410c66433c32e8065009241fc2148447048644ac24c8217009e024a121c98910f5013e7208633219e012483f868f21e606540278499277a450a0d8c037004a440c7208633219e0194024907f066a43ccaa79111088e090ca6d404f804a440c22382430f4d01260248541009e3d9c0d8945f22561b244c4404f924e012434780252206013c7b38257092611f489591111312014c19a90f3049e23c48a186610d59095e12b95072255095e0278f670092150444581df1312039482380eb04ad013e02485410362125ca2f912b0a7e2622024c0492a32433c18d804f1ece125c320404f804a440c01a83352156013c1a4881f0f6a541c895846302d609140404349804a440ca838d5522564f748a1431b804a440c0249519219e197401a83352156249c7b38641088a1214888805d297e10ba024c31b208e012432b431b863601247b390f30d1e00948818e4100d622b42df913f049e433c078911f099e1abc888913b089a014c33f8d97265a10ca18dc0491ece0c6c888847d124d0c6e0248f6700a61114879802522063904127831b00d622b42df913f219e19fc21980eb10463fc497884308637012447580491ece014c22290f3004a440c249912b085e208c41492d50f6a4f7470391432a6e433a024c6c900ca36941f48e410c66433c01c90f303be0094881834905ee00840248445092e447c0749047013e3fc41218972809300e4a33402586363d9c0249135004a50048704025804a012489a831b1ece124435b853f215607948679519083643ca35bc049226a0c6c7b3867184ce196e0f290ce8637009402491350a520c6c8679519225643cc299863b8ea6450a18dc025008e012489a831b2a06444218dc245004a14a4895845700a610a4013863b215626240b5831a8c77079487080250a5244ac19a90f30c76247a328c1e521c118ee32d80271c0e0bfc12487de891f42ac482904684af24147f8422f895a147a024c0250a66450c02481758e9e44aa024c529004b095c11790cf009205d48238025226a18ec247852722865a9c131842c891308b412884888c9744ac32589088c77009489a8257225608bc867863b0c970ffc2e1463b8d6e44d22e1c74f2285095e0ba904704ae15d688884cf0557249c7b342579ece249c012913508b2095c870805104a641fc11790cf02ea411c155913f0aea44ec3858d8910ea03ac2e145758ce2012401291351d021af489586e10e9e451c3b7914285570144024886b01d6192c7f8913b05324dda12bc025226a094c83f822f219e0aac89d864b0e16095c89f86750aea444422c80530d4e03c40758875223e170e7f887b32a8650c4895457582ea24d212bc2ab2276009489a822f219e05d4823907f115a095c879897f04a6116433c88771b9d0c568a3886322850aae0129135045e433c49380491d0244ac3a78755228643cc12b8314845f05d48238025226a) (ReplayFast.packedGroup 6 0xad600588b8828b002c0a242b18016228a155c00b10d90a5600588688523002c4294289801614c212dc00b1035095e005881684a7002c3b8424f80161c22126c00b0ced049600581248493002c32942458016191a121c00b0dd108ee005863e8473002c31c40218016008202dc05b0d0908ce1a0877a845700c4175421987865eda10bd14f042e462c1198fc2842f093411a8f7e841f28d47f141e589be28d44bb41df86b64e6a0eaca212d5a454c120916683a717ac0d841c78cf60862083c8ab24da17cc08381c283631404c4d418b8e7200020bac1332e5905a628286ea821b1684c3c4107ab8a506204cc50f0b1e15c2049c1f72b210206a608e6280bb147c21289c280b3087cb704053961a5a5c5ee40518b2a4eb2014c7392b6e160cb2d402584e600ec136400180a200a489a8025220600042328f67089644440338461225611140494051805244d40129103000211947b3845d223e112c88884cd227e111402c806708c244ac02990f300a2433c382805d0fd61fb427488830ea2451c8a18dd722761ae442b8ff11b4209649f190e080bb00a489a8025220600042328f6708ba447c225911100a2433c26684612256111402e855f2156074cc5390e080bb00a489a80252206000422e911f08964444222888b21c2133c490405180a643cc0008025220600a489a845d223e112c8888461225611947b3840503aa00d402e8187031642ac83f80f5262a0bf43ee87e30f7204340d384cf208e014402a8ff10f2e00dc04c80bc80bb00042228025220600a489a844b222211947b380672df63fc4028c029226a0094881800108ba447c22580512221014e0149135004a440c00084651ece117488f844b2222019c230912b088a063cb7d8ff100a3038402e404f80a650cc017cded10450006012910300023d9c0149135005e21c499580e5208e013c26984cf227e444433a8dac809f00041554049947e0732017c081005244d40129103285244fc017870f223e134c000893f1ecd00be017912b010200a489a8025220600047b380490c9e1a9c33c911108f6249a017c081005244d40129103285244fc0148025000201242bc84a5099a1282000c049005244d401790e103ca433c000911f092a192a000c001227600bc87081e5219e00a489a867b01020094881870f28b24d147f8904705324efa000c029226a00bc870867b0102012401291030c9e1c2c35398a910e621c482392d528fa444423f911f263200044358960805f02040248029226a00948818e4100ca00bc3398679222211fc241911f22560144027913b096217248678259124a19bc2e1404f805244d4024802f0cf24444241912b0cea44fc01491350e9e0c52017c049005244d401787050e161c3c89f913b223e451c35e849522561d3c9999142805f00948818081005244d49f98029226a0094881802f006600d47f8907f219e0964a9b8d95228644ec027842c8103041c0408f66820f00a41299134810300a489a8169010244ec08390e1045a00a489a8e411c8600ecaa88de70522094419790f2820f00a411d9134810308b40149135004a440c129823b048e09447b390e1219e43cc0278ff101c2221c82388ad227d013e1ff9143009200a489a8e411c860a5415a913f009e44442418174809f00a489a8049009e447c24a8174809f00a489a80250832440a024c0491ece00948818029226a37b4027405d899e411a02cc029226a19d440a404f90e6208c3d88025220601247b38029226a193c129942901ca44fc82384dd22223954029867929fe44ac2199531223e15040b085a30c36451a024c025220600a489a864f080a013c870806500ba444433c8081036201244ba941d20fe00cc0e3882310e653fca14911f227e368434a88ad228e3fc411590470c36016404d84330a82168cb10818f030e107c58f94f1103e041c60941c7804a440c0d8804f21c20194024941d20fe00cc0148e51226901260d8804f21c200a489a8259219e0974879875122860124295907e836300a489a804f21c244ac0d8825d121106c68958051010200a489a805d1076539c4844081805244d40408169848e433a040c04f21c201940149135004a00ec128848921e60ffc320853a80bb013c8708065005244d402e80810127091c244803b219d020602790e10102629c867408180ba013c87080650126507483f830d1116157c0408ff1006e085c87994f12a21024e02790e104b2433c0408ff10126447c0b4913f09ba12320b4c029226a1c3c01291030cea52c42464093809e438412c90cf04ba43cc02e8065005244d40129103099a44fca079429096a41fa040c029226a0094881952f12e6216202ed12b00ba013c870825d21e600a43aa913480bb44ac028804f21c2222c0329773012501460149135004a440c01b803b1fe20a24867404f805244d411d804f222201449b5904680a300a489a80252206193c02791111d8e44fc02884d3223d01460149135004a440c327891a809f0144027904680a300948818029226a193c9a28057223e21ac40a404f80ce0794867803b005244d401291030c9e137489f886b2852016c43990ab25aa2284107808e809300a489a80252206243498a40298092438432d804f00ba00a47b380252206199401d94ed222201448958499010241fc0b4818f07fe024c358914300c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c631980f7143d11be15185ef034e066c31998970266194c2aa85d9108a20b427885790b3a27bc51988ef08de13fc53444f18bf21e5a151c0f702b228da07bc19b0bae195c27881590336175c32a86570bb617e415193650f5e13b452c80f714a5195e32a8633081610242f786470ca61fd42bf8133115e625cc3a89488cab05640a4863313fa281c2bf86468ca7102c20485ef10861552323c40b080e10242f7873910a113c60ac8633144613c44a842a38af2175c0cd81590c66625c0998647144627bc27982a314b1191e2f786788c7f02543598f5e82b3163c0ac44f189e617cc2eb865282b3052431f81592c8625120acc1490c7e06742f98a030292284c31989fd09e2191c50c865b02b2195a323c405081610242ea87988c7f19540d385df28e20d242fa87af0c8e18fc319867b1292258c2ea87df02b21dc233dc5f50caa177c30f863f0c66069ca3887af0c8e13b4aab80a9081610240ce85f30cf61b5c2ea86cb2a411b5e519815911dd19eeaff86548c8f18cc51781590c8e23a232ac6330c7e1d442fa87970f5e19543d9867b01ee194c0ac85f30f6919ee31f86550bea1ebc3cb84050c661d443d9840b081224bc3d8867b02b212e41bf88bf106653dc3fd85f30dad1ece53489290547101420482a28ea317d43d786550c7e18cc4898a3301ee28ba32ac4ed275d194e202840b0812066c05886548c7f55cc52287e30f1218cc50f8a4b122e18fc34f87510c66287c2c587b30e6217cc1f08653115e04cc3fbd4190fdf1ccc04c4751880a101c3a847e38bbe17d430f95570c66287c20287ef0d3e162c3f147efabfe23723f1d0fb2a4a448a3f0c807112d1f7e1dc867a8f6b23bca7b89628f672534a7b88dc8f631b14365952d125d1ebe2ee87890c411e6636595788f2f1734310863f829218fc3c4890f0bae280a31fc63f125e175c52546798816101c33c414985d205245224771918658544a04731913e1f1c3cf873124f902662fa80988e1f194c357c54728310b3e07685ca82b305840ac42ab884e0e020a4c63305d228bc0a482cf0d5e24a492d88e902b3162c3b8414985d205240ac81490bb60ba4155962125ca02a43878a688eab15fc342470f859e10143aa89370e1e20ba3aac5d5080a102c204819d0be6201441b84bb0e1f13b498b42ab8c661c3c15587968e1f18cc47a8913125e0674204840b0baa17cc40288370fea1f4c20284f30ea90aae2ea840b0812066c38785f30b5a1f3cb5e415992ba29a447485f306c2193a0a4c7990bf2176c16782e90c664e242768149145e24a496c953d13a20b244d892e504f20f3c474937324b2160415581bb02b2294a3d3c57f0b1623823ccc2cf05d218cc51786af12524b644e882c913624b943b888e88f2f1e5c51943ff879e1f3405b925901720ffa3cbc6af125d1dc6202840700f63d7487d870922111d566c680e109751c3e4a486af89e60522237c405080e01ec23744018be61fea167c57908021dc42c787550e1e0fac1b086af07b61e5c306953d14b2279c2ea82cf25811e5e1ed89d712391dc62bc85972b361d5634a8950880315e42ce858f08021c3a327c19d081610242ea96170c9d100620082e914a51d4687d912327c24422387c69511c11c2601e8067011d1726362871f11f510062f885c908026162374c3eb0c191b6e08881448db3177c1e787cd016e496405c83eb074919be081866e81ef101420480f68daf10142048949129a23d427880f68d7f165402886250d6f17743c646af8b061a52353c4232c891a561ed86858816101c39c95b70bde211a33dc405081213e436595bf2b8d19e625a88410a9d19deaed86d50983229441b84c08ce31f1cb76466f8e5e49c20a4c40508125af42eb81488aab102c20387390aa919761b087148cb7101420584090bae02c43fd87c510665af425d84f91425195e46a925b121d1956a8f84ba8ca7067420584090b5a1f6c0e1463b8c76031c0e28d690fb21ccc459973d0a0a194621b93e704e9192e20385830962192a327c3b31dd5192e0ce840b081217c42c187f510821722323c1211251038e0ce840b081216b43ed87cf038a038c0d74641886e247231fc5d90baa245a07bc6cb01ed18ee21b89a68c730eccb6a87471dd518ce2ed859b30f112c625892cf116261d22e4c40b080e04d42a745c38bfa56aa2dfc07906b205fa2dec3c126a51686b5d872f2ce915d61f4821d057a0b5c1ce83512d6914fe29f91e7089a482229fc46508b24722298d7d71a51140e21984e9a5a60c62270c5d5119112d6204840b0fe9092e0ec8287049512ce1f4961a8963169c2d287390a9912661e985e51a0d016614a8058891f01b4442420f8bba1dfa0f2c1e5041d12362fc82b5039912261f4836d2c35120e1f193c32c3e08741ce873319ba0af2240c3db076661dc2e883f30e9a1d4cac298488867173c464443187a6511a217c22319a906ee0108131016e06ea216c3952549109604a96d88437017c10d9238883f1404b1c441b8d7a1afa121c03700c24d8c12196fa84b30964476400b8016261a20cc00b12090216005808487ff002c4df43a5801624c203bc00b00ed0e6600589828693002c4a9423f801608fa150c00b05410036005800c8683002c270431b8016235a18ac00b2e1d0c1e00583a485fb002c46041178016045a175c00b31cd) (ReplayFast.packedGroup 6 0xbf62e892e52c4202a433b89a484eb181c42e889f25821b5a0bdc1590682039c0bd8a5904ea238451b85eb09ee5844081812d0b92279a0bdc27501ce17ac1a0817b07321d5417e88c30eba25041ae894d070e13d44ae4387ac22040c1c344b98e3e39b217ec2fd11ba1014203962b0a9e287a1ccc34102f618144b18a4b01ce0bf62e7865282f709d407385eb02f628644778a4b0b9e0e620bdc27501ce0d0417e863907b617ac202840b081205ec3d385cf0c06216c42e87fb106a12e436288fb0a6614ac75947a791ba182c433875d1022236c4f0417b87b6040c2f2875f033e13dc46e850f0eba27841aa88db1012203445587c3309205ec39981330bf64de42bb84ad087e0912327c4ad04890e661b083988c7309d417e810301ce17ac1a088d5140613dc3ae89db0b930d741c3c5cf080a102c204860310b621743fd87fd106a0dfc1c384b90b920c1217ed611068109d631c80e70682056417e81210bd6102c2049611143253dca3889630b6617340ce83e114961fd4457885d0f0e180c37684ed09de09d4519463987de0d040ac82fd0242584407b85932df10bf692d8a5881cf0d040ac80e6842318144ab40e781ee293c07382110c7223941b0835d05fa283231cc0e701ee57fc3ae86d11419084607b8a6301ee293c07382112bfe23941ae82fda4c627b2108c0f7149e039c506821112ae17f417e953d13d90bf607b835524f22392108c211101222742f9819d0d2a12d445786392b9d08462f9819d0816102434a87fa81cf03dcb2189570be6039c506821114c6193c51e42118bc603dc0738a0d2c86255c1f085f3033e1d7c1e9875d13da0eb44f48eeb2e9204cc40486ed24da22ac6c695cf26f2031c39984ab04221e4c17e40e781ee039caff88e481cf578c07b964312ae040c3d3819d0be612d43e98d8d0812102c3fd87bf02fe20cc07b840501be039c25d8a3c8f4f03dc2f1819f080a101c34a8a630ebe17ec9bc84ad048a057421f95ab0a5243da3ccc5fd080a101c6da83e73142027c0e6831b008643ec2af90f68f2f496c47247918b224ec23b8c7290bca5afc47d475d825a231c39447558bfa36d41f392c32c2210640e647518b2214e236bd53d13cd195e0ad814f1185194e2058409033a17b4a4e46058bfa11ba1a0c0f71246195c1a0454f89fa5efc305882b10bd0d061a0890f01ee248c2f58159123a10142058407081252743038383033a216c430930925b623d4455882d0dda1ccca7b88bf2f7e244c2a789032ab624a22a7c91d033a23d42fe8405080e190406d97c70ada3aa424384e4868303dc49185eb0a9e23d40ac891d07320d041b088be868317f493c41598c0a056447a9717068105663028653037e0562329c60501ee195c49146058682496c30281212bfe194c2f48695080a102436b8a0309ee180c2d4885d133620d41e7960f09751b5e2f4840b080e234c1cc885b10ba20fc44f97bd0e8e5f72329d5ff0242181434a80f7147a03dc50685e30ca6130436a92e513551b461ab89ec8983101420484c12669194e07b80a9016606f41e789aa8c0b292c09080f714c6173c2f484f7080a1024329860510ba20d425d80b313720f3c0da465381ee298c2e785e909ee101420480a90ca51a5607b85d10baa28f233bc405081219da32dc405081224dc33b894c87ab0f9c14841c987da094c0e44341868203dc47283d50b9e23722a7c40b08120674a4e43418a9e04d41a088f507d659521ccc40b0812181c32d885b06fe1fea1a0c54f026a0e641a0869502662514342c3eb296d19e62e888fd2581196e205840900260e0ca4e4341878a4db409a8341129a173c1ea434182660d04a3746538c0e3b5425d4341868201b4202840721ee14a4884454f8732196c3298407081617a42a792cf10be181c2e886790d0a258c2a68a188d0b101c20585e90a9e4b3c42f86070b9e25342f484070816153c967885f0c0e173c33d8a028cab1ce432a467b87a613c233cc3990bd2101c205854f259e217c77786068cb7101c20585e90a9e4b3c42f86070caf173c48b4653880e102c2f4854f10921f6caf9439981ee0e644914647848a4e4a258c791019d0e662f780f7080e0e644ab819d026a12c433c455587d6002a2a6c3c509e30f9c00543998bfe03dc2378a0d05ba26ac1e783eb073111be1e283e707310f5632383830d09056647a819d0c8d0526262851a81ef056431984050292155407b8a232bfe54f447087a713ce0d741ea8a590e460f8c237898108e30db4786446f880a101c03f86a508e21f843ae43d5aaae1e24a9686d12516478207bc1490aaa0f5407b846f0c6657fca9e84f10ca615fc20584070e721d542a683e1107e230c4a0888f06ba57f2329c94906762362278d5570c66101427887892a5a4a2c88244f1946613c44b1455587aa03dc0ac86331226247447a84f187c21d521eac0f7029211bc0ac9897069204cc48e8555259e22c496c96f31205052607b8159029218cc205840713fa281c487857f0bde1ce42a6883f111e13c44a2953d13b6194c1ea860d1432566c39188d50cab0d743ac46538292056450386330eaa27f2278c1590292281c2f7840b080e18cc4fe857f0e72153496788b1283111be0ac85ef0be624741a48950854717dc3d740f7829203dc501846f054603dc0cd840709e215fc32384b11299)) (q (ReplayFast.packedGroup 6 0x32f4b738d308c83586461f463990b610cc57845c9990e17244ac85fd86ce170eb09885a8b5b16b4b0c85c306ce233a2e1c5c905b230fc60b96cf0b8517266438c5d0ba2170e51489588b5b17ac5f58ba30a5616b42c485d106e6181c42e889f05e24df438f85188b5b2e8c16c8b908a9f4b0464a452b97d62f042c485d1070d130e5d182c91765130647193850c8912362ef90af24b200fc1f5848d013e494a20cd61108324b0a238c3e308e112be1e481f305e212ba25ac3e70bfe10c4939447586c2004a239c80b090110ee26184808817202442d889d07e6234c3a997dc88130d9c1e082f127f203da203c35705ad0206102956f0101100617883692d690dfeb0987c4868349b4455821d12d9042e93695f30216363218ed6932b6908463c495ac83731804b60415994ca537a09ec3672ea1047e1e781f32b2209ecb859293023e0ddc191831d072a0bcc17a86672dca1bf4383410b81c61c8c02a975525325a6445380f502161eac09e8eb90f361ef207bc7d3115e5064af980e78e6604cc47140e381ce03dc2e9819b081610242f59647293a2174304821102b206e41bf83e106825b0c4f383b701c50d06205840901ee039cb2388af0372506439987d32be604ccafb85eb0ba621743048d8d018e1bb4276819b293a0bf62bc8406837308440dc80e701ee102c204964710ba0bf4a7b843312990bf607b85eb01ce174c20584092c8e2174304987109ee28da0acc211037203dc2f580e70ba6102c204964710ba18240cd949d0ff2229c0ac87cf06821004a7b82fd077e3ae4b6e9871146d0d0607b85eb01ce174c20584092c8e217430484ed033652742bc87f9114e1f4c45795f71b1a57cca0c86ed018e04cc399840706820bf2200c0f70bd6039c2e9840b0812591c42e860903361fe445381590f9e258c1df8eb92dba25321a0c74524f908461a080e701ee174c20584092c8e2174c3888e104220f841ef88c30cae074446542118682039c07b85d3081610240cd85eb293a161446c964710ba61c410888e0868303dc2f580e70ba6102c204819b0b125272108c60909da15e41a041b981ee17ac07385d308161024b23885d0c1211d407b85eb01ce174c20584092c8e066ca4e880b115e0ec41ed98490e9a0fca0acc0e701ee174c0cd840b081217ac2d640f781ee28f407b81b90422239450683db01ce175c52f81e913da0564b608a6282b303dc10888e5037228341ed80e70bae07a44f686cb098202a40ac424f8a1e524a108c0f70372283410885f30bde255c52796af05a2272a108c0f70372283407383db04220d4438a88091156573cadb87332ee6293a108c0f7037228340738211130a0d7c127840110121c52200c0f712ae06e4506816107b622acae795b70e66293c32b93c6849f03dc0dc8a0d042226141af80e707620f6c4f487150266202445595cf2b6e1cccbb88a4e842303dc10889cb01ee06e41688a0c842303dc0dc8a0d01ce0ec41f4821d044627b4108835712ae5d24bca86ed2d1d084610e80f70372283407383b12d6a0b5c17886d0837303dc07381b90bae28f20dcc409081603dc073819b03721fec3e2822313da0c6451e41b981ee039c2f385f30bde255c52794f711ca088c4f6955302121f243e1835d2dbe289c2c8843702b656aa0acc0f705be0b4c17289ab13964b1c4c241198e8a1daa073c0f702b2033c0ac80f70232039c527411981ee056408c89570422298c491864b0f2d039e07b81591246084453183d30bca1d7c0cf80e70af2592c9b981b911ca162c51393790bf610dc25695ab02ba008208cc0f702b2248c1088a6307a6039c2bc81b911ca160c2c58a4f0232289a108c15901ee248c07387650f1e10044728583149e084407b8159124654f44f68695049e56d2200c15901ee57fc491424f833a102c2048400836717bcba4412b836604ac13a8419049e01b42e1415982b210ec07385790b0a15ec489891d0c82143c0a79854887705640738589117d101eb1a9596880b1a2c1cdc6ad0707198432f88fa82f710fcc2a415982b2039c2bc85eb070605ec2c488ef1496173caff8a1927525554287840b081254f497289f9271a4e8c1ab93ab12c60674b0b8eea82f7496c07385890b0a05641c1857911b205ec4618119823258420bdc0e70b0a162446c850f0bd615e40ce83e111ba173c25a88af02f50e0e17e85890af6496c47042fd8af629620acc0e702b215ec17e437f881610240ce958106fd0bf62c488e105fa28da1bfc3e10e1d05660ac85eb0ba2102c20481b925ca58849d4838b075602a438f96410ed622743fd819d0cb50566073858902b10d06457824d8f0a1e1c39986ed0ca104662fe850f023204ac13a9589049a008421d85c284eb17f428785e3033e072c93988ff049a0e6ca15417b91f21e120acc5eb0ba203dc202840b080e102446e84f709c2216c3fd8e191c3e3894239850681cf05641a080e702f6174413a837f0706590c32988c2870717ac1c1447589ee280a1c1c5d108161024a4e85931c550dfe13a85d10bd6101420584070812194c1c1949d0c0e0dfc42e889f0ed638647158e1f08ea54f49798e0b0a521e646f1830312810e662f1850f0ea10e0e2e882750bd6102c204949d07064b6c39998770ba2181c430882d0a1e101420397bf0f2227f213ac5d10bd609d21c3ca290c0d) (q (ReplayFast.packedGroup 6 0x2c16e82d1190e32f41ff854f16f9034603780d117d6192c69882e70c81137e1e183f881a301bc1f38d3105c2321c1e182e707ee0db461f406f81a2002c0378af109be2a4c16e8ab505a21dac56244df85ba2ad41688ac507fe29f45e18afa81a301bc06882e909bd1e1e17482e318791d463b092fe81a301bc3a880d10ecf0ba41718be92efe30f23a8d2d901a10ffe2ef83fe84971e349d340e381c6092a316c0e30c591c1e07194228007038c00146d781c620c2368c0e3107918ce07187a281a3002c03780d105ba1e9a068c0d1022e153eb5e87c70a57202c32e40d181a20ecc1688b4519622ecc2ea83611dd6202c44f854f266a5b5409686c50e3e57341718c0a81a30b4406844df85ba32120b4c3d907ae2eca068c6d9168901be0378af115f603445e18a7c81a301bc57d800b15be03441a495572afa2a4c01f816905c22ad20b4c5f307c20f1457d8af10baa0f9413d945102d222ac3c386ed26e61c1a0b4c89d05ce4b04552837315a503460378afb05aa2b12037c06f01a205a221dc3e5078609ec9fb945083cb079426f40d18876034496c863319d61d44baa87c70f9e22a46c280f7055d034621d800b0da21b5c319953501a20b5469140d1adda2f0c20187cf0a563214454927d0e3e0d9c06846d7acc65b9c36b46d199762f0c658463397d22f0c5ef461d85c22cd221dcb7b16e21b2c21d8b110c3a2dc459a86e7018237c230ed6e7168a0f9413d9693113a571c1dc8b532ea20dcc1738b2288770b543cd416980de2d7c6818bc319f101be037843b001605a430e86330da2345c03d9619187a1c3e04a86b31d4d1b463689619012a1acc61586ff80f21a847af46d180f61a7c31fd6190c7d18765f482e708e22e420b4c5f702d2555c054861d0cb601ec36884ff09e6348a368c6d1019232ec173847118151b466c687d701e5196e68b96e7195118765f482d5176510ee005806f08762f34368865b0b36002c2ef806f179a10ec36885f70f1a187232dcd0319f21b2c27c8cf100f61e347da92250cb60252368cd030a0a33c434f86d10c3654f489b8cc925764512368c50519e2162c681869f19f21b2c3c69231246e1acc32dd77f0dcd12c688284738c3643ea21dcd03179a5b9c64f406fa5b2002c1a48c9f06921b641648c688017002c03784b083a71764aa9411785a232c2037c79700de0b7403787990876045c1f680db03a60e861748c8483a7174413d92e9307d045e17482d1197501be3cc8473001610ec32d8d0300de074c634406f9a0617ac0378cc9077221e467c406f8bd6034c28081d101b60fb40d08cf90ba2182442e889f04f60f3c36588790ece0df438f930b0dda0b1403782b7022e0e8402583248cb7002c3cc85d1193e3c046814473801610ec2398adf05a24b6456244738f32002c21d86d10f664b6432d82d105c6302c37f8c9503e6317c239465b8cb61f1c42e870e8f672d7c168879ba5b22d12368c79b25b21b443d8cc690f4f0b44627479b96be0b7459a47998016195e32b8d04801710ec0058d2f0a9a2be45bc85d904465d8c671400b80164b6421d4751ab5e1e62368c5eb0eb914aebaa8ce489730dccad1400b8a5610ec3a8852b08760f9c25c800b14f912e62e886d110ba1f1c44f879f258249f408184b915a51d461f3878b00161e5c6fa87508f335bb463d47978a0213dc6914791877221e23a8c5d10ca717ac304885d0f8e19dc6fb86528cef339437b8b7a8ca72d1437b8c948b5b16b42808c848b5b313c6fb8c848a5717ac57e843b07ce498c673945516fa002e1e2800a887714ac21d8af917ce34041118ce306aa34bc1d983d90be60b44ba488db19721bb4404926d1b1a031cb1282e3187510ee3a886530a5616b433b843b05ba2ad43b5c2e32efe2a9221dc6530a5616b433b87510bd610ec3b589588877174421d86088ed7216c93680e91b191d4629585ad0ca619dc2f585d11a0614040d8860918d2579442d470f89c233e233bcbcd0cee1c3c1718b908e1f17445ef84f70d2b60fc376977c8cef0b745d1465397d614ac32985ac8caf0ba469846539a0a194c643977f05c630fa329c2dd1a0916b62d686570ca62b7c1688ac48ca719dc34a894f05a249b43298cf88cef174433b8c9f168a103e20780e101de5f4a33bc94f05a21f4c5af87c70cb70efc7558cf88caf2f341688bb28ca30b74bed45ad8cee2faa295c52b1a5e16b41f28d2f17ce088c671865104f65a4c44e86568ca3320c5f3961905b230ea31cc2232ece338a2d6c65b197114ae32885ad0a55172628092f68b5b0f942d68afd0b9229f41e286388ca7216c27046398c7249b4455969312da0a042f18227048a49622e4cceb156a100c57845ad87ca16b413d865313fe25622d6c5ad07ca172413d870f19d61d42387c5ed16fa174cb4989968b931c3c2f687510b921d762c4963a8ea317444ac885d24c6227c9608b528e1f321cb0c82d9187d1bf695a885c8daf1f4c1df87c71d56348a328c52b0ca22bf4562966324da216c368c4e115e11a562e8895910ba227ca9e854e8ca314ac328852b0cef32f4b31926d10b610cc692452b8bd62a4c931852a8cb7088c6718be72cc61f4c44f8657a5821754690465387ca09ec5f58d252d26216c21946518ba2256442d885d24da22ac44f96632be6506496081330e66238c64a464b97d6) (ReplayFast.packedGroup 6 0x5b12431c36d046d1fee96487fb053921861dc8b5690b34e8479c8f5502e63d7242bc62b2929214e1a193b084fb0e7413e98068fcf068c3f34851aace0a7a424d03b2626211e4fd96fa908b01e4b9b48438ba2173c57b48419f820394830483d970e37dc5ca483ba1ae44249b5903c8c734dec0348638906f2a6c2708a84906717442e78cb6906309fc11c482f8a0213dc65a482d8a0213dc61b482b87720edc5b2482988da11847c54815902a44da413c5e1119920965f18f011761208e3468572903f0b445a4481b8a0213dc5ba48198b0a2dba207c5d3081d205e2e885d316c920562259112901b1644287815b1295201e2c9824e900b13dc29847fb80824d8a11bd4a9046d1fe601e9346846f143c3fa8591086e444c22293b112960ce41a190f521c608dc9e944ab8bc212ac256823b024a14e23fac6011dbe5c323f8c4fd09a11f8e01e80470325080e101829c8fc30f64bc441bd879e00841a0811d03791f7e1e792588fb717b475a47d785a20ba456447bd85d20b445db47b582ba055401047b38a1e61523d8c73f0e7a34d23cdd6270a463b748de45718a2a15c229fc53f13751e5e27e97fe814f16cc053474784f61d1a3c3c0390e511d9e08f88fa8e8f0f3cb7146c3af8e615202cc27b053607dc02c469589ee5f4a33bc86710225e220a1c14d02850d0605b83408ce30bdc20e46578bf661549d9856c8ca7019cb8a41cb811e53f403081ca8ca3089c12d8a3a8c7310fc2b94143828600822e4c35b0d4255b22ddc29b053e197cab245ad8b221aca1bfc06f028a56b40a297c5027e01bc00580c50c7101be0a2800b0f1201bc696837f05c2320a037c37f0016051409f85ad0f1216ec2e48c850bd601bcb1c45c986de0f8c2e985010bd658e4304885b2e2e2e8caae82f118ba140c63d45ad827e05141bf85bb0ba617246428ab50b5a14044fa8c5d05ce53845fe45c98b921404a4890828b9317acb1c437f828a002c3c4837f1a5a1944a28836d05ce30ea1bfc1450ca238840a2800b0f121944931945106da01bc09f837f028a194409f92d90b9119460a2800b0f1204fc3288d2d05aa32e2328d7c524c618e632886390a022bec52a8ce48ca32dec5a28a7d1e32140432845c982d217221bfc37f10ba1f1c3298ad30a062bc2329c9f50cee0b9c60b4651a60e61fa31cc5d30ca62bec6fb8ac48c1b07cc949829f0ede59fa09fc13f0c1a1b0a319d87f260e3c6209fc60d00160514b259611033e0f1c3af813f07ca514413d856f075203f412d460d88e20512037c06f0f2e34b2158c3e728e2592c144c5ff2a1a0a22129c76f0a750516319800b0ebe1ecc3068d2307b605145bd89d704a60d441ab83d1047e33920a2c60d00160ac43d983ed028a2fa2306c2e90c650fb61f6860c8c671ed45e687b3028b0514129461d8c661fc2203c4ab04750e8649e8b7086ff10cc305858915e10d0605c8020828b5dfc0a242b18562094a16bd6110f261624769951c85630ac468082e91a590ac63d9814505620ba43cb8d230b9e1a52158c1450f66340c2f5850105622d7c96c85d3179a18241a0885a85631ecc13d800b07a21d7c0cf85e519f210cc42d96c9179a0fb43c995dd04661b7c06d8a0e82d3174c2e78b70823f1b7c36e8238822f4e64838400b822e002c64382e11a61002e00597c50cae045e005811f022e05a430e83e50d860de49558f0d071a0e3cb41821d234a0d1c15e86912876096c269862f010e5f9c9c8970482d305a41d082b1080e566c1b8821d06fe0ecc16e8ba308020b5c1ab8c5c86ff31a45af8bcd06fe56ba203d61507420ac40b4959b043a18e41d982dd18ba101c5d1463986e22f3452e96b489870fa4aef43a185c60b6463442b197fa0b7461042538f7a0e820b4c6510f61045e00597c5022e051496c816905d25dfc5f44169a5b20514bbf8bcc828b1e1c61082e71a05045e158814504a6176426182d102d22ecc4e99419022e1764b5e89d70f9e1d1c45496d4898719c464f42b18f36047a129cb5f05a22d1208fc00b023e0ac426183e504a6320c16c8c3b06f23c3431c8b7884a7002c08f82b1098657fc96c876705b21f5cb3b825330151f5e588961916451d9e59a825317451b0e3618bfd05c230f2361c2e705b23212261c4c319060b2465c44c3abfe1b0cb8b825309851b0e59a82c91689187630e8cbb05c2313a30ec2d5059232122ddc61d16f50ac6361811e84a717b42e883e1309e3ae407780e1307104fe09f8c0b05ce32ea09fc2d5059a30f208fc7b50f661ef41d08767023e1eca024c3ed04f60f3c3b580490392094c15885bb24e5012609f811100911ef616e82e11a051ed696c87b287430e8463447b38f66327c1748cba8f670b4416a8d028f5b0edc0d747a7a5a65af23d1c94f24da216c2f689c48a9f03042a78ff28f37566c0054799824e0f244ee4671979a598c67c86710fa51dae1e79738828b4b940054101816e16c40a282b102011b0ebe2800a8b932dec2e48b10823f34046818501001633e496c8bc30d962f345af85ed313206c41dc8c6919920b9c08f8c208c97174430492d12bb51906b4d93df2c79153e2a780b301622cd22a7cc7b015e2dc2270c5ed0f5a253a068d6ed0f8e2174270406f8a021b0a005c06f01a234140058beb05ba0b441718c87197a5dfc61f400b80de2bf40688d051a4a)))) (q (q (ReplayFast.packedGroup 6 0x12d456185190ee220cc3028bb10b1210fcb1581752f96134228cc399096a20bc65a8015189a08dc2f581b12c7232dc5a18755104a10fc2e044b5873208dc25a85d30fe2210c53d87550a1e2a4421f85190af2195a319c5d3103618cc5ba47f18b12146611b8399002a12d428c82c90ba2320421f8755174258ac0ba87f118e114662e9801505922cca25ac399002a234c11b83df156617ec4388a7b096a1614573962b08de2a4225acab307be21c453d97d10a322a4425a8af690e317acb14963b2c721f142bc84ed10e1234e46a8399046e234c2c483df26121bbcbe88d2b0eaa209246ac399002a16241ef85eb0c0e4c2442e86ef0f8e31fcb148b7491a7234c2c485198bd617ec303885b10ba49b444f969b0a321c7c237849dac1a12745df48d38bd600542c4860710b649b4b4d964317412346aa98c5a919f161457348cbac562d9a277cc932aa62d0a1ccc4f709de232c1cc80b3097e0b8466144bf8b9e12fa1ccc8cb002a13bc11b8aad18a631545e186cb165661fc42e889f2c1a4cbc1738c470e3e2fcc1b9850f0bc604b41cc9812919708dc27788ca919b162454c48cb802a173c2f58df70c12217444f84e1118e0b24300878b191a0344b068b3918c20d9cb2648c981666042463cbf12bb62e9a461c589152d23063c59120917b10dc0ba4861877e218245ccb05173627d454348ada2360ab486a46c39572576c58045ab8d961b3c55d45878d961b3c5d4456d887e05d2277c6c30ebe173c11b85ab0af2178428784ef115a0f7c96585fb0b0e1ccc2b681a109b65c6a456c5890b0a2b02277c4ef09ea162457645878af217ac304885b049e22b46fb8bdb0b0e2a5a2d5c6c31dbe182c42d86010a0e08dc2d588b9002a1d5421f8175176e0b245d348b9802a030445c45ab8d863b7c3008507002a173c11b8df71182173c6fb80150eaa22f421fc75f0d7a12b42f0819f0a5e10f421f823b0b55230606088a31fcd22fe1e38159160e2a245268bab07c65aec397836705e20c7c362804d052d20361ae89cc8d8713dc21b85cf0bd6182442d8175002a08dc1e3880d02b2067c3614175915649b42fd962d2be605d4a0c48bd8b9e17041708b988b8317ac304885b24da17ecb1698872be605d62e0817491734bbc7f348ad8b122a220acc5cf0bd6182442e87c7114a37dc5cc8159160d22965d394d11629228e05880b3165522861ef8a888d4f17843534899875e0ecc640487190e2608244bc16511ed090e12193be8db7047436d45a1879a16823fdc5d311a10cae2e0832a841b08343fd478785a21e1a431c3cf10c5086e343821a8b7b0f8c2de482b875a20aa1bfc01506fd1c2623c8708912709ec8d2488787d2241a43fc5fb2fa921f61ec89e8865716cc195423f879208fa43dc93d161d21c6455824c90cb17441d9801290a70ecc1d88b7688eb162423a483b8ba60ec400942fd8bda22bc3e9885d283257dcaf98d8d0c0e1ccc3768133018e0bf241bc589261120c6b158cee8f731b2c99a47718ba6173c5a145ab848a1dc2001c7b9000512fe32595db0daa16ac25f480f8b120d84407482d85922afa3fdc78719460b84624478785aa0b24636473d99fa0b8463340a7a4e60e5c05388fe841b0ba416882dd18a50106106804500821ca237dc3d30d871794b259367261e082a139c0370f0d09b613682730076023a35ec19f19951a462c893028d130134b7483908ceb1a342b64639a35248b2297c7632e8514561e18b80866f1cf4bc84335a5e6514c14e431b8ebe57742f2831a865b3ed485b816321210ca67608675055a36a211ad0d7046a431a18dc233023d0c3635e86890df508661f18750802b08dc00a821884ff0f0c6e440779476089c03b420384f60f0c3fd4015802a08dca2883e504f60f0c30084770f161d7c20e87510ade0cbc17b825b14621be414a811f0405005600a97c5046d028e0a781ec802b21ec0f680a30c021e2c00a84c900d24ae4105c75f0c71005643d84370bf608dc1e18601002a0f8c432833706520cd429785772e12171413f4015846e082c43d80a309da0c3421b83c30c0200541f188650636615436185730b8a14543489383065a20c218dc601046e0f8c43283391271005624a849300290c366da8437088a0c6c186850f0b2207b4429883a8c7317849bc45998a1e3a52271c65f2ee90c6e2e781e1171d0c362c488368147082c271887b046e1804186863900c210dc2fd83c329ee02242cc934b26f6028c9cb829b2b6634f41ba92a90ae60e54364831b064118e6271830d00c2082c046964301b90c6e3b7878a861b082c271830d046e21ec2228437105a00542c897e72d8a0c6c31c8663281120b62a0882d220e4f3c86a430d8bf6590c18644e390f610dc105823710e24c4c81d84e328e21b240f6487b8c02141c76f820b046e1acc2fd887f10fa590c18680152fce3d6c88b887b26f611640369106861b0c34456806b272d21fe1058237078621fca50809490ff40ec300850690fb5bd4a7b809490f7301c61796e71719218e9b98340841708dc1e18863041521e60fa96ee90ef143c6b0808f10eb018c03395aa90e72d2c9608b3c84e314541384871886e4d32138c73d04e121b6139826b0cca4c7a435c0e5206d21a682280e51ec9138e2fd84e3095a5e7a0a9c5fb039a054c12b431b9b6a5f9c04f831b0086) (q (ReplayFast.packedGroup 6 0x7f6020802f02da2f7c1f08d230c02121c3c58cf9106e35343778cb082db600c017816d13420e745f1885b10ba22ac3e38f19096a2ec409e82b282db600c2f5802f00822dc45ef816d01ce33e206ac1fd01aa336a243c1191a4912065f287390936157223dcc8b16a110de21b8b5c88eb174c19d8b0e81cf0f842c4945525b658c40738cda873b17a44ca439986d25c0a1bec0792e310c861be8eaa85630bc409696572e660da42d04289913e1f1cb6d427d850221c211bc39d071e0c820fec57d0e72244206ac3ad01a907e625f8c48809f0f3c2aa402f808200bc0a2857d0c021e4c89687f5088a13dc890849308f6121c24a9137222644140278f6882b31d7c2f2964b05125842017c159005e1d7c2f282b1005e07f4020813f0b9e2684219885b11565bcc11b85eb07c61e7437681f907e6087400f82bd057e0a049bb800d0e5107e61cc82e103f108de11b82e1176d07f6219885b115613dc01785cf008204fcb7996112c961d7c020813f13420f141f1847103fa2edc173883c83fb09ec03b87e704b500be1e284f103fa13dc020813f0b9e17ac2be860710ba227c4d086010dce231c2c3878b244a48dc2838493092a11ec24392431f9a482c8f4802f1bd107f62a68041027e173c2f5857d0c0e216c45589a10c021e2cb7995ad10ba227c42d88ab176e14c45dc415988ea13dc0fe827d02b212041e383e70a9e0b6417095cb164d153e2e785eb0afa181c42d88ab167237dc59580db16560b9c3ce88bd163111d627b81fd0b9e17ac2be860710b622ac42e889f04fa030424086e70a9e11d459d454f8bd6192c59c85318ac2571a240c5cf0bd615f4298860684fb13dc0ac92d902b207f42b585cf0ebe0f0c2b685911bee120459e83672bda09f42a7860d1d9112062f5857d0c06217c3d4885b115612022c8c5eb0afa180c42d88ab2de62d222b6c5eb0afa173c29886028ad713dc19b81fd0bd615f42e7860310ba227c42d88ab0c021e2c29896f310e62d24764854f85ce2c6a298c85b115621743e3856a83fb010429841598bd6173c02085310afa2684303885d0f8e153c27b81fd02b1153e02085310786173c2f5857d0c0e21743e3885b115626842a7875f0ada13d46fb88bf28a209ec34482190ade0cbc1018a310df2047a2b6cb150ad73aac2b0c37d2b6d153e2e786010a9e13d46fb8c97160e2f0c5dc454f962a03445f8453180de0dfc2a744d18e723842240c7390f3a0d7438297c0846f5bcc5cc41058e725d1a020c04102ea041456e801505ba2aca08cc3b307b617acc3b84810816202c455889f02326122082c175046e0054082819f00821bec26843af875e0eb462d44d1802a180444c878f07b61624c3b880f225a16442984237802a01040ba873c820b04140208237002a0b7459942378082041411b816d25b2005416e8ba0820b05d400a8041046e319c5ae85d32c521f1c42e92d9020a2f2a0b6c3b10ba617b41ec816d0c0e004c44b9630886f554c66341058bda0412159c87b179505d60ba804115ea17ac00a8ab30a0206c4b1c8af714f61d54548856d10b658ac467860a82eb08dc96c8015008205d45f182e1174105d60ba858905661804305885b0ff615b446041758bd600540208175161e1d745d042b3ac563b7a0bac5890c0208dc1f284d10c16216c93688ab2d2605d43fd896d056610dc42444d18b1217ac020823709a213ec2b585d30ac217f4303456b8082232a2b0c5eb00825154b158cd089a316242f58b750ba6515430385fd19bd042e94c810b113903be0778ff2896b2c3caa98bbe893b2344599449b8e3e1272241c6cf1a1511d605984b51fd9010611b92d900810fce1b6848281ab17ac1ed8474808303540208a9701aa010400a82e1150d0cde3008c9681ab13dc3008041002a173c2f6860910b61fec42e889f066e15b42e785ed01aa182219bc6e70d8616ac88c42f989ee192a124cba70daa2fc20aac76f2239010602087f10cad0106020849b10ba227c00a860107e61e4c2d492c32c9610c4a8e95dd261e199c268404184920b841248237002a21743e3849b03fa0f140cf83e50bd6216c455860103f20db410e8483290e0cdcc6b81550f1617940204249846e005442e87c7093607f45d382d908e22e520fec4f7114a07f4a7082e1117107f60fc94d105b22c0a0fcc2e7170901062b0824904b609cc13581fd03f20102124c21d2d3e469412482f9289d15862fd836d0ac2132426985cb0ace12222b0c21d234a1e94a27449b8c0a035217cc73f043a469415f976d05f2504c0ae85610ad619a424d826c8f4b08742fd82bf2eda131c986424991f60a0c124823907061e9245ec6ed2c49181642d856d0c021e2c30247fb917a141a302c60510b5035642d8601115649b46c695f7018e1bb40ba80d5086e13144244605917a1fd22d4c6050bd613dc2d482dd0ff521c61f49352904b0e3cb4947fb97526194c3b4173844e09120b6c3b102e61fec77587c502da250a0b9d25707621fec0b98eea87e7195c42e87c7301a0d841f946578bd6173c32b47f18bda173c0824657a9be230c3034605919a576cc3243f38b1217ac2e7860710ba219c3e38811301a0f6c1f98933075e2c122d4cbd30b522e72253c4a70415170625386bc8a3317ac6fe878089a34f9406a44b58d9e561a1cccb9505b22e9a11bc2370732) (ReplayFast.packedGroup 6 0x188a222d5b7115e227c960953d159910e60ff8020886f54f4541440784f60f9420e92c32c96584407e865106810e7639c8ac4866b1ce457e430794de0d4c53a42a7877e246214bc38f050259b206ad6b72b9d016602c80d515e60a5c1538307158e1a2419a92d915290cd61f2827b04462b54b4996e50f8a0c6453f832584f60f1c10182190452089c1a0811f25910c1e02c82d515fd0a9e02c8aff05c22ada14bc0591d45060e178832480b3035402c83e330f5054e2fb818280b301640a98ae304b30b7455c415385d20a5a02cc05902a62b8c1688ac882a7054c02cc25900b22aa41718ae2843704cc3f7405984b2016456e82e31545016606a83d104b209ec153875f00b2067c12282e9153e13e435082b7159a0d6c87683830d66364435684450a0a10e48b7821b23350a2609987ef0289096606a868905122bd457183d107b609ec3af830713ae2a041ff8258860f0d5c4388ad685130a241ff82e92efe2a32159c43f0d8d0a2602c82e915b90966bbf8a9681771d7c203852c80b3035405d8059290a141402c423b87a21dfcb5d975e84670f4436f86610efd016602c815283bf473490984631f55016627c81df00b2186c34f91170d6608cc98f977c84670f44144405987a209ec19a823b00b227ecb7d85af07d24bb202cc3d104f60cd4950876f133209ec14d8637066a08cc2d7809504b20164133826304d908ee1e8827b066a177411d42898dbe024a122c87106f508ee1e882450efe0a0c11d42458ede594408f42338df21a6c381420384f60fa433841df85d22b6a05dc15301aa177405d85dd03be1be48a08705226e5df435941df84f639141e8877d0ebe047c1f4823282bb60c44d48a088157077c055415385aa1f5c55f40d582a603543c54153819e035606a815302ba2bd41708ab282bb03540a9828902ba2ae43618403113a2a0493688ab06922a5caf99875283204cc3f78afa82bb0a240a986e70d9605742ef9557078a59a4b7e90410d9613e488c85052df605ce0728f6082bb1b2c0608fed016602c453841538512054c57a815d05aa2b0a0aec15d25b22a420aecaf52dce2b0c675868914f655f4069815d01b209120aed45104f60f0c238856f04022a8a0a9c289056617540a985df2aae0d2405b8a9702e62b2406496631ad21f4c3ec8733113e22cc96096f315ae2bec183815d11c505ce1a48a972aae02dcabe83e502e65b920a9c5d515025bb405887c50f9e367493688ab11521b1493e871f073a2a5c1f3953504062b241ef95b725822bec56b81532fd20e021cecceb2cc62b22159c2b3073a10dc1a482d5151110de14482b305aa2f0c539439d85660a241ce82d505ce11c454d439d97865b9c53942b385660e741d083ff05ce11c454243a1a5b229b21cecbc305110ace1f282892dca0acc16bd5572afa02dc0b942b384f60f94b498ceb113a5e9c09e8a7485132c0414482e115750a26580828915324b6416a8aca85132bdcb738acb07ca09ecb7296930f8a0a2456c822706322a0cabe80d304890a26a7082e7155507f607a862c82d3224c3a3825a81ab05a406a81fd05122b82126c50504990a261448a8d07d6123492983cf1562036c416428985120a5e1708ab085135b9c55f977f05ce2a7a0fec2e902d105b613c82452b7200820b4c0d515c62bfc16e8ab9079e123454b82d115925dfc073c2e31551035607380d505d22b9206ac2e901aa2b72073caf515c62c0454083db08062ae4b5e82d113ae1f1456482e306a22aa4b09889301b62a5a06acbc314ed013e07380d5009e180416b40d582d2039c027802f008218043c980c501aa174c23d8b5c81ab0e7406a92d3086d05a6073802f00820e8467c40e782d2039c1f3804f02b200bc0b6857d0bd607f42d385d30c662d0c28087390c16216c41f8cfb0aa107f6017816d07ce06841e3875f03fa0d9c17895ed2d761cbc360831f052e4b9a0fec39d10b622ac78c885d0f8e15f42f584ef0f3a1bb417380db25be1274b1d9625164105b65ba85d312de21743e3955319be2dd44b7885b115604f4b798cb482d301040178d23027e2dc40b485eb0b1251543038cdb10b622ac78c813d1961039e02780e702da00bc0fe857d06762454017885f0f52216c4558f1917620f1c238935b171e0d4426841fd86762f8a0b6c0e7008204fa073c02f01ce05b423a89a1073a216c42e88ab0f8e3c6425a813d176105b65f18b750ba62682073c02f0bd601040b48bdf01ce2dc2027c02f009e1744695816d05d25f620b6c04f0512600a027c16d0082002c0fe82b3005e0e74433881110b622ac2be84871e32013c67f8cb712220b944a387331872221c670404f805e0e742be885d113e121c3b68481009e319a243ccfd023234aa159c1fd051315340b641fd808200bc0b6800b073a216c455885d0afa07f41448b77127a33fa144c89f0f8e06841598f190eda12045ae8437193a319c17882b70792012c14442b399fa24f45ba41fd805e01040b6800b073a21743e381fd16ee554c9318ce083fb0e7442e889f0f8e216c45586010f165e5c0fe8f190eda3134af4849c83fb17ac5ba945524c6337a0b6c02f008205b42e897df1a563494523857d24da216c48a416d805e05b40fe857d13420e745f18be510ba227c1598bcb09030f6c99a870126110ace4d0802f073a217444f857d0901))) (q (ReplayFast.packedGroup 6 0x2cbcb768c6688172e748418b0a8647044c61142ed96ca58ec63742a9aa7a0aa4207827c85530fbc96c8601018209543c78ff284fb0b8c16e8b1884ab2324bf68ba0847b100c5e54123809e0dac091411385e257540c881128247013c93d9751009e5b0c0914191834a09f2091c04f02460bc41f4857925b218043c78f6921ea049c2c9859f05da06442f595fb220a04cc889844d01ae181c42d926d055208f412a90e3226e08a4ba686b085db149c19142a9971a495460e404f85f60aa40278601027a5b4cb7542df800242842a5910685870104c33409d833a181c42d926d10ba0f8498492db1b1a57cc09b86b90cfa1cec2a486d7293a027425442b188022c62143c76d0816626a027c2ed0372013c42182870bd261c442e889f24c611ec15882df15761ee45594287809e01041438af105862ad457e85ed0c5106e693181b8863f0bc4438804b063d13d62e985cf14f50c8ea60852906450576c18815d135222dc3a54437a43242dc2a291f887af114c8fd438985ba3002046c06501190cd685b91a302ca4242176c2fb25b20aa693182a885631b0c57a42a9816a07e402784f5020a17342a082a9056210dc19a42b185da174c2e782b114f50bb61eb820885530ecc2e8819d07ae17a42bd899f30e22194b1996310e3e21741a8835f058e0aa406681390f8e04dc1c4862d05da4df4538954b14dd10de2e984368b9b0f5c10485d32a7a29b227ac0b5009e041454681f907ba13861908adc88f72b8c5588ae5313613d456e440b89da227c17e43bd80aa070a07cc3bd01f107e693181f9028909de0278af083f309dc05a87a304ee138423d81f906fe01042c98853016a0f742f6824f058e102c64044e18082209cbec8277016a11ec24084e08b5316145ad44e196ba17b400a864118cd120627b84e084ef02d4168827688f74c040204277820a02d400a97cc81f309dc1ee85ed033a181cb1892db2612156c42d87370e6a1bc436988030da203e43d042ef8ba2174c58b42c3809e2bea143c04f152507f60b0804e83f3209c02040bf817e028435e40b5805604145d581fd188e0dfc05a8c8f03f22cf42e9802c83fb00ac0828bab08f607f459e85d32c7a1f143e388ab10ba61c42408c9483fb00ac16e8c8f03f357fc23d41f38ba21db427d959c805b00b4c38402ba4c600aa07ac0550389038e2bd800a805700ac2e881190056038c2bd8c9d01ea2cfc201837f189103d6b2b837f015213dc0fc40e3820a11ec01580e30bda1744303885d113e4c0459f927d0e3e1e6462484031939015602a81fd0359038e2e88119175900ae23d953308f6041401580e32d8615ec2c28cbd2c5632ba071cbb90af6209c5d9402b88f6041407180f503e6329465e83d9041217342e992811695000e015800283e711ec0f982c30ee107ce2d483d9079a17b423d860710ba1f1c1618287041207ca143c3d9041217b4303885d0f8e58cc1ec963100aa216c23d8161168a313c1d89835050e0bba2d4cc9f0032216cc3885cf193903d65d68bb307b608242e78bb081c711ec0b081050a8216a42f685fd194a0f649808b4b0ba60ec430396332c62216c42e80550f8e495cc1a80f50056026c98480e305dd07ce5a2860324ae0ddc0f981032935180e5a28c0b06be20ea2fec82708f5038e35d80e28b53209c5dc447b8b520414027847b2a7a29cc2e9820900822b121cec4f703b90c862e78208820b5c5c08285a9073a0414020804f15862b142e784f70bd215ec301885b10ba0d9c45587c70bfa56dc1908a72873b04141ce8c8f1946140455f86010bd61e4c2c4987f10ba0b9c60283692a7a2cfc062963b194a5a94624402f95ae00bc66f46338b122aba082d7170209183605880af18b516be5ac8b2d03622d5a082c1050b5d1816366855a8b5f013c16a8ad6825f04bca4d456f89f6626a082d717020911162e982098e720822082c105073a013c2d784450bd619ec0208a7b14fa173c27b96f30ade37f22d7c04f0bd6010456e81450b9e13dc2bd8dfd2de511162d7804f14ee2b942e883df0082111400545fd87ce3c322d7c04f02ea54f400583df0bd62a0cadb856f0ba222cc41c860309ee29ea082c04f0bd60104082837f0b572bc455a84f72c7104162bd85d3020916a60278abc8a3315ec39c85188b4f15ec08245a199c200bc56c456f8b1215ec53e433582322bf419a857b2e8d0e7616880b5816a0b74623837f0af61ce448885cf192502d616885a1016a0dfc1ce82c30ee215ba1cec0b506fe15ec00a804f073a2b0c2e78910816b02d416182dd009e2ab205ac3ef30560b7405a8c4c8b430b442d0837f0af60f6c39c883325b5168616e8c550ba2046462a456f8ade61c22c8c04f14e915be42d88ab118915b628084f715e915ae2a591128ac35a74aae455d8e461d644478891107e227cba744d189a215562aa882903bd155622d846708d23e3a2a7d1251ec205c483d44f1a0ee41ac0b58f3889df3eacbfc84551f351346c348fa884833ee49158241231112d63a18000893b0014098449b8dbe1cac47d423b8bc208ea08ac2f7022a534a24ac5d703d11236327851a890f053c2c9819685df0674455880328321cd41774481829e17ecb2c941882470bc4aa041138226048c01041db887a043e2c9944a8007000c08741d983b2076c401447b87c2228223ac5dd0f12) (q (ReplayFast.packedGroup 6 0x4b0400588a7113e20e430484ed05f9028e0018b9b160a140c5d0402b8ba6173c599401d803a028c01585ed083e58e4b1d84f70af658ac69140a38056007404295ff05c2206cb1581dd16f500ae015801d0bda3b7cb1c402b803a17b404295ff005602fc01585d10eca021400e85ed2bfe000c05185ae8103608c862402b810a020400e95ff00562db4b739619168100ae0428081003a57fc2c280cb0056182c42d926d129e2d2c04283e50c021e2c41289c681971614aff80cb09fa182c42d926d129e58645a440cb8b0a13ec305885b11560f1c2f695ff03ba556c06589c7100e01ba065cb450b2607e205fc1b116d9028e27e81fa81030aa4042801d2bfe000c09483b501460204c1380be81472db45b780d70eda1814065889d035a2da2040c2a9000618040519395040a556410394bd01020014315859308861e2c29f40a380060214aff81290d66028a094cb5705b62c72051d5ff03ce0d6c16d8b6d0d4a0dbc8aa401d803a0214aff971705c22c542e9963d0f8e2174c3880a317d1007604295ff2e2e04a415c84fb050e0bbc0f9801d2c790a1e04297172bfe04a415c828709f60f1c2c2860b10b622ac2f5955b2556107c58342b992f62c52143d7170c021acc154878b2b7a0a1a154c5b701090a1e2f58b970ade2e3211bca1b227507ee514860883e717ac0fd4129961a2f6c2f5841e817f17ac05f412182420a347fb412193c6458a083c68f0735032e2f6828716dd02fe5938b2903e62c7a042d7170006032c08380bf18ce2e7462b85cf0bda13dc304885d106a227cb068c6f010a048439480a90b9e067caaa8415094e12ea042c0bf020e5c5c5ce8c670b9e021205fc0cb000604840948579017e17b411b85cf016613dc304885d106a15ec1548144846f02fc09481070af616144188144817f04a40658121020e5c5c5e580b309ee15ec2c284bf028a2f245e986a70ebe02fc39441298196048400181290b9e02cc27b860b10ba20d411b859305534ea4aaa82b9082a170425d423782520aa427b860b10b622ac11b42a9ae2e041c09480cb016613dc25f925b17a504a606580032e2e041c92d8128847b0cf41624129afb22f2c6638cff0bda0e1a091c6d50905041e00182dd0246041c154823c820f048c2f685cf020e04a46ff41078b9e048c1ec85ed05ba000c27b84810c1202d442d82e317ea0dc410e81068553048c2f682dd0196000c1d78c5b06ae21f40998c8b028a164c287843f30a908f662d83651901048e16e97171742173c11e82dd2e2e2e842e780cb0ebe0aa40a281230b0a04845cf87290d4e02fa091c00302462e6a154c00319162e6a127c14f24fd004e2f58012846f61d40a2401387b6004a065c24f018e08dc16097170552174c176962901950bb6bc087c4858f164c94f42c1846e093cb8b8b0b018e3634936885b08662d7211bc237081e5c5c0a0c2dd05d22e9a08ac141022908de12780c72e2e08dc16e8b330b9e1a5213ed5f70dda15d2127d7170006093c13e85d305822e746338c5701f317b427b80f885835c5c127827d01820aa42f680af2c723f5c3cb84f72fea022c16c8c1e8553000c5dd8503179509f61278b2f05c22d8a127d7170006093c20782dd1742140c5cd424fae2e030411b83d905ba2ccc2e784f7090210ccc1f87db165609f4bfb86ed057e09742e1423785ba2c12105cc8b028905360a6817a83f3093c5a241b99a22100c68f41af99162cd20d6d26d11561abcaf9412987b219da091c3ad0bd60f6c46f411b8a1e164c255820a81f313a430440e399162cba066cc670d9631ba065c00318ce140c62b404b86e2587a015c5011705000e06582fb009604140dc800305de07e42d3802a80070bec02581f90af6000a065d301009d000e02793010006038c0dc82fb009600ac40b82c70951000e027930105f6012c0fc85e90c0e21743e3802b07ba58c409c885b0e22033406580e30372013c0b0811b058e000c5b2890b01f1000eb978129309a617c50a800282370f7417d804f02c2046c59d9877165d046eb978129035a06bc4da800281c754cc0274053819239a2025c0e30246013c09392d900a6046c11b804b05de046458b42378236013c029837701c60fbc30085d3046e05143c790f507e2082211ec119175108de0278053034e0ddc093859329d2065493d8063010e0e8c01040e38246013c96c95f126022e74585823d009e180407141fb962e06c458a41d9913a229c93687ab038604a6936819d038a076402a40e3abe25b02025c3cb06ee038c025949a82471004029411b8e5e013c093805306ee0c9c9f79687046e0e5417a82f303f60a5412d82c081c70ddc1e582f12d060644aea8129004102160168c6880a7013c09180530ebe0f34178836b0645014ea9e804f024e0bb42bc82a90246180420580530bda038c1e0837502365a2c38f82f9010a2064402963885f3013c2e882f930c65a5c45388390c1213f40428b6681c7013c30080e329d202143c780c1132216a2029c40b009e049c17685790552048c96c847b07820dd408d968b0e3e1614042805288f72c2c11ec23d17a5102e17682a90246102c23d44a98ba2174c59d447b809e15ec2c2800b18ca53a4042c085074703041d142edaa7a0aa496c82ed081757c402742ed902e102c2f682ed08f60be4b1d8b5c88f717b4303885d0f8e) (ReplayFast.packedGroup 6 0x1d2400040a789a2035c05381df08be4762053c46b3079028e0018cf306ae335204ec0030b8d02166858c6f0d9e33fa00ed5ff010a177c92d801c810b57fc017404f8f2a0052020c003044500be0018ea2805b0b845ce401d8f1a582200cc6cd0d96319a00ac003019d004e32a888f112222ac3fe95d90f09000e0098003009e029caf886012da606b2009c013003a00bc00a802d00320344009928d18b50056016801901a2007400a801300822b42016c01d002600b42c8404186fe15f404e401d8362005600c85d10026005408c8ccc802b005400c80d100260ba466340198026029c02085d3003217ac00e8ced0a02107c63192f725b22f1a00ec5eb003a01040098085014618cc20f858915ad028e0208019078e02142f58013014e58ec63082e72e262fd2042c01d00820dfc2e9801303fa61c4568885d01621f1c0618208803b06c400cc013010a00740098019010b07f401782e91599006602080b526b2216c05a85e9014e0064b468013005a07cc5dd4041802600b45ac802d002600541e38b57014e0b9cb898b1c802b004c0168b5705d22d32009c0130bd601041bf808503fa00542d54085805a004c02081fd002a29f2009c01d002501062bd8012803b15ec05a4013803a004c0428040813b029c1bf83c30dfa4d62042c5d3010a174c2f5860710ba1f1c37b87ad01622bda020c0410ba202162f58386808300b4009801d03fa2a0a009c1b1014e00742f580410026174c303885d0f8e1bdc04283db126624440f3930906a20d4c39986ed09662aaa042c5d30bd6181c42e87c70dee227c016801d1056029c57282570ab6034493e837f0e4a027496c82c08027004c020c0b5191602d433c8041003a02d49ac885b1156029cc3a968d17a5010600e80b5191600b433c8b64803b17ac00e80410ba6181c42e87c70dee140c2f5963b0ba6181c42d8ab3014e0fa413d969325b20ae2020c01d008200b40fe8a7105c22a02020c0a7005a0dfc0fe812903ba0e82009c02d03fa032c0098a76803b029c00e80411c42174c05a935910b618042818793003a029c13d83d107d217843bd877d0e4e047c114978d2d1a034c5e54041814e007471080b5191602d401680a716ba10cc42d88ab2d1a61d4585401387b60eb401680a71222004c984873306a20d5418386ed096500b60fe8041005a029c0518129010a60fc37680d92efa0962042c041005a028c2f581290c12217444f885b1156005409f804f010a168456b853115a1021630080410f16005409f802d0252028c2f5811d04ee0774bd597a9010a2a641618110808301040168015027e0f6c0278c8b0412173c56840d985d2039a042c1dd1509010600a813f005a04a41e985e50ebe067c05383e900822bd4571873903ba173c54b8519010a1bb414b8431047a0002020c0a725b20102042c0bf0ebe067cb25843b0391010600a813f005a04a404281dd05c20102042c0a707d2005409f802d04f607745468a910346173c63e851880930db4bb6402d805a02141ed80a7003a012405a80d92fbe0822069c20301a5036606c808507b60fbc053801d0092180407c85cf2d822efa07cc209016903660428c8b0169034e1ed80a705d24c2c37682e32efa2e52042c085014e007402480d9016a17a413d83cf033e080c069860917a22f2c5e9885d0f221b2c44f8bbb265e0dac38f831e81b3173caff8bca805b00b4053801d2efe078417180a7003a57fc01697d9093603e2016c02d0169021604280a681a70cdc00e4085803a034c2f2875f04f618041f480bf01f206f431580d9010a01dc3c940f981a6179413d83cf033e0fa405f8751083a06f414a822701b210b205ac37f0039029e05380f9050e5c5c05a40a783fa0a1c05385ff01f20414237801503f103e60fe817502b20f7c1438105002a0b14281844501f10b1653e80cb041105d6b8b828682b30a1c1628175027e0f9c1ef80a702b2028c10442c5850e029c0828015028a0f7c64584e082eb53dc0ba42c1951a239c5dd42b983fa2a442818a8a816b07f405a8ac30a0629ca143c287002a0ae45db83df17d20c845f142b9850e0b540fe80b515122ec428182e9160e57fc5d642a98d7a04fa143c287105e005415481dd19610aa605a80150a060e74148c13f16890a1e00a80c90f465b9c6b487391a4506461e783412541044e1e4836b0322044c178949b2baa10e20f9cb09177e1e9c0f940a7814e007213bc1fd15ba1e44572425985d20962020c01d150d005602080150039095e00e8ab12c7629da0dad29b000104762f4897d16010446b0687230b910406347834a814f040408886db014e003c1a041018ed60a441ca83cf036a040492c40a78bfe047408886db04ae029a11fd7e118cd08163af85e110fd080e28084f717c5080619d8bba83f7322c19d8bd283f32b146458abe83e72efca6f8bc483cf0edc42e97a310cd06c6be2801c835b0dac11f411386d6044a0d1c19f064902161e78084825315b402c40f9808209da06bc5790aa9032e0fe84f4817f068c10140a390860162042c19f063500ae1c98200803b007404297172bfe00ac15480bf0196028c2f680d709ee58dcb7640d7803a0214b8b95ff017e028c2f6802b0552032c0018b2d09ee07ea065c00316762ea407c8c62817f5c5c00e80852bfe0aa401580031902316c5d085ed0cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd44f780ef0bde1ce42ae8b3a835f0ac40fe9573035d0ac615880e3160a4b64c1542b1a4c62cb207cc5db0a1e03e49d740ef81c62c140fe835d2b3629c2071c0ef165e2ce41588b3501c62cec0fe835314e2143c2fa859d29c65b9c44e8b2b1666571c17383ab25562c62077c2b1166a0d94071c50f03fa17d41a98a710b3a038c3c48827165e03bc59642b18be60f8407181fd2b6e22cc45a87d910220ddc59d8789165e5a6c5f782e305622caa1bbcb390eca0d4c53881fd0b3a176c0868b3116661b9c2bf837686cb038c1f7878c85630ac459640e386a629c40fe80e30bea55dc0fe40e3966a2ce41c38b2f01c60d9459640e381c60e1e1a98a71070e1b9c59c8b332cba2cea1c3cf4d03f90d4e1a983e103fa0cec59a80b58b2a02d21a9c35306762cd21bfc7bb226d0d4e1a9858f03f90d4e598858b06a62cbc59c81fd06762cd42fa87af16662cec37383778d96449205ac50501690dd62f983e12d46070a1a9c353165a2ce41b2c2d3165610041728b1886a717cc1aa83ad07b207f420688db10fa2cd4404813311561fda1a4c5db021908c600081078e7201ba046c08d0462041c9cf408dac22023436489b3080a0d2a1a0d0711eaa5d84bb5433d914602bc5a143378b061952193c6cd0d963132139c58717421b345f2424984922f8a046c27301190c9616a82c904790c8e8778f6102de41ea190c4c50b9508961c6822485df1184409884b05dd0a361468059178a0474676831f13de333218fc059178a0c7cb218ce4863f02ec56b828d00b22f1408e8ced12ca1ba45ab411d81762b5c1468059178a0c7c5ab8349199a0d841d9811d19ca0f6c479431f863e333408e8ce5051a01645e2989702660efc05d8ad70b06337c2018eab18c21f243e1851506fa306a18fc0bb15ae04744b28ce4823b0164b218bc4817702ec146405980560472001c00300b10c6e001842e860f000c54a42fd8006314217cc00317690bd60018ac685e7000c66042f1800634ca177c0030b190bb60018d14858b000c5bc42c3800634b2160c00317b10ae60018b12856b000c5f042a780062fb2150c00319e50a5e0018ad4851b000c674428780062bfa13bc00314fd09660018aea84af000c5d2423d80063222114c003154d088e0018c188437000c606420980062ffa101c003172508060018c4283fb000c59b41fb80062d820fcc00316d507de0018b5483e7000c59241e7800630d20f0c0031881077e0018c2c83bb000c65941c980062d1a0dec003197d06d60018d268367000c5bf41b1800634720d1c0031a3505d60018d0e82bf000c66a4111800632aa07ac00318e900ae0018ce900562b5c05dc5db01ea5822015c00319d2044405d87d30f8e00ac67687890e1a335c2c583e302bd00ae0158b572dda337a0afc003022202ec3ea87c30fa620d40158b57020633a43c4952d078e1c343628cd700f6057c672813525ba05f20afc00319d2163c38e859909da337c20a80b1097902ee0018ce90bb6040c2fb8161148e57cc672813302c6059c2c7850f013249c40f685370e7e21dc9c68d5d017505661dd8776822317cc0158b5702221f143e4926d0f86291caf9969b19ca04cc64c81ed2c32335c60d83632dbd0446b788cde8057000c67485df003a2b5c0158111199a0f149d3850519ae01ec1fc870f183500ae00e8ad700560cec672402b823a000c67483c502b2186c0158b81183500ae0018ce90bea143ca7187bf07c655f408183c5003a2b5c0cf8363059a01e416c96df193205dc6308cd704f65b94099802b067a1a420acc003275e33a2094c3e10be61cc445787d32832086c0e140f582c204a45e280f500de007408e800316ae17c467489f10f1233b443085d907c21ce4adb8d69115e22cc3e387d9077903d60018129178a33a42ce85db02c227c42fa850f02b233343c495ff19da2d5c43085d90be60f8415394e30fa61f1407a81c282b304a40888bc48253000cacd8ce8823b3334088c2d119320b8c16e8c1b2efe318207cc4c9059d03be4d687e0816b17cc31d409f836a02d2042c59b0a75013e449977d09a6013cbbe808507861e34077912080d33da40b19080809f0fa408883cf04f6067c3a8874725ca224c04f977d043a08b407c84710f1a013c15a806902be0bdc26984dd052a0ea404986691dee3b8c7658e8d088e4f4a027c21d07d20e64001811108e203e400592e500b25df4376804f07fe047409483ad06aa06ca094d77d0dda5dfc0fd8bd117965e9c959879c823b0804bbf82e9178903e608887471126027c3da80f9023a50dc0b6411d82220fa41e7827b033e1d44bbe81f7052903e608883cf07d209ec0cf87512efa03e404982948223224cbbe81110786013c3c685f709a6567a08cc09f2f3d0446bbe8893043a09ec04f89fb2d724d8cbcf82a103ea50fc32f826e810b09ecbbc92a080bb2f4c0428d0519fe342c0878e69018e0cec572801d16ca02c402e889305ce309a087c2d5194902163c680032ae6342202ec0c10dce02147f6400f801e12b402e41058bf2494cac483a481f3197ca1f40e78ec21d8c11c40d981b22c640598b2081b302bc76b40d7814a147a069c067088503462fd810e819f25ac145828d1fe9032e26b8556815b262405680008187030c31c91a9235e1d3492240c38e3e213c8d4922f0ea646c205ad1292266) (ReplayFast.packedGroup 6 0x2c417d423b867631ca111c5f50cb107e60598b5081f30ddc00140d587de0ba4158404b83f203e45b7823b161a08f43c48b5b16da17cc11182a7169e0eb41ab82d310fa03545a081330e66012c14942a7844608ec5868b6d06d60a9c20096e716810a9e0fc80f916de08f45b6878916b62c7c359835f30e5088e11d8b0d03f203e45b7823d0be62db43c48b5b14f20b4c5a08223101249b445596072be657dcae780c702661bb4399977b05270b9458f422384762c340fc80f916de08f45b6878916b60b4c5a083e111b60b94111423d84762c340fc80f916de08f45ad8f4d14f20a4c19d8b68852755cc0fc423d847a07e45a78c8b2ae62da211ec0f9018a2dba11dc1f901f22dbc4f7823b16b503e611d8b5b047a07e41498b0d01f2566c53c40f984762d6c0fc8293161a625c09980f9070e2da207cc0f9161a0a4e5b6823b16b65b9c5a083e501da1d945b386cb050e0f0c13d96e528a21a24197428781821b9c0598fec847b498c5a740f984762d6c0fc9535034217d407c423b85d22db2111cb4f08022c7a0f6d8a3084d07863cf8cd8839f1d9404e41bd808a0b9c11141b785ce01120d9d2d90435045e2ef81b724b25bec03081ce81df0c44076408d80ae1fa41f84045802a1e4c08b8287008a57fc0d94045822e0a1c00a8045054e02340648d690e661ce4bb9806e811b06f402282a700820a3404696130f8a03ba08bc1ed078e0f8c04683f6808b0114b8b8286808b045cb218044822f1534017404582c206cc0468041051a042411d81e1008a068c11e8041022d068e1ae828c808b0a4c11d81b300820a34046835d00f6068c020828d0212108c8388045007e439485f8fe1015e533211ec02f00820b0c17888af0f8e08f2178c5ef2de60fcc0de429380820a341ae81b300820a340848161058602348388f5500724e6484d81350d0a0a9a11ec28d01df0c64077423b83660104146810902c20234116835900f20d02046c02f06de0db414381e1002a027416682d9037a08f4046827b0ede08ea0f6c2f103da04743c58df483db0bc43c583e325ae5d540d9408d8f1201e40208363078e05843af81b52d961b143b9831703da06cc2a692cd24b20a9c05b8e730526040c19d83e10be62dcc09f813307c61d440468333023e05b41978441265216b42b941ed80820a3403c836302120c643e487c32dbe16fc0bb81a30b0604cc0f6806e875f0f1cb6543ab86da025c4108b80874709a435943a187420eac1d183af1f390fe628d9574852f18bc2084229852e0d741ad8228852f088c1b1829684a31a7cb014201840209446018c3884a31b343794201836a300436a8c4483cf079c38990c904a242fa0f3c201041207cc20181e685570f5c15543f18d0250d211fc0b3047e02bc5ae43d99a261b3c63c43d78702011c93843cdadf6533a1e5c50501d90f262ed9378877b0b2463b433f8b1e1b1c19f95aa82bf09640af8355054102ce05880b301c50eee0f980b103cd0ed61b4850c876742ec7e38163212d0ebe1d584511f6d0eae1d083a308ce113c7cf43a388d611a41eb43a189de5fe4236845723e10e762d894dc83070f240c142338bba08ca1a9c3530f36148c78e41ffa14e3d840b1907a805300a45e6412f879207fc09743998b364bca1cac5f703990dde278837702c605c485143779eba059c7a443618cda083a1a9c79b06a6117c2238f9e86a73e3c22991c0849b16cca3141b586c233f493180ef86c233f40778003036a0934099989717c604d4691858f036a0d8467e824d026603bc001989717c604d469183531a5617d43d7435381de000c126836119fa06d4099989717c604d4691828d0e460d742f983e106ee0d4c688437781de000c1b08cfd036a04ccc4b8be3026a348c1f080b4849b0a341b08cfd01de000c0da83990f1234ac1ae83771a460e545ba854d2afa2f8c08183e10be657cc5b9892b0fb201ec2bc88b3049a34421cdc35d2f650e661cc8be3036a57cc3ec88b330ea55cc6914399851a06d41b08cfd13de34ac2a68b75072b03bcbaa800286c30d841688cb486c30d8496c8be286c30b8c16e8c372efe31fa17dc3991a5606d41ca85f501de000c1b083db0cba2024455858f05f62f8c1cd95cf0b4a07a445d866f05190e6e0da873302b602621ccc39501de000c0da87310a550e5669180ef12ca000a17dc0ef0006259432e89931a4503be17d828d01de5b0c69540ef872a33f40da959b17c60f6417d828d2c2a2dd43b2878d01dd0e560da82fb051a58545ba959b1e9a2f8c2048d2a85f70bec0da839519fa3d34695959b17c60a3452095ff16ea042e750810a872b0a3416882e3196a30dc1d681b517de2024455959b04fa2f8a077c12705f606d42ce85db07620584a5580c52aee2f8c0778d2a81ab0f6c06a438786ba0dda1b2c78901890d4e2c587ef2bcd0ac665681fd85a233d20ecc0432889073631286b70c3d06be34f86a1185503be2ec85b90bce14e40ec95d281c70ac40fe81af01c62c142fc8365165e1ebc59d989702660d4c53880ef039a0dde2f787390b0615721b2c2e916710d4e0fe80e32b362c120e6d643166906be0fe81af0c3615e415880e3160a17e49d7892d0b362cd45388b310bde03bc39c83eb039a04cc2ae8b3b0f122cbc59c83db0d3e00a20d7c1af165e15e40718b0503fa625c09982b12ae6)) (q (ReplayFast.packedGroup 6 0x35405d804900962bbc68c8583101a04cc09a989717b9042e3e788a90f8a22ac93680d50092012c08587892532347cb218bdd1b1a5064afb95f9018e1ccc3768caf25be122463c82db186104465ed8bd52b8e2f72085d57301a903d63e788a900924a6402540d581760964024804b06360354baa81b081ab01141e38b81056502eebdc80f50f12566c08880d501765f1463c40bb81765f145cf40bb8092012c2048bc31456042c05d41118092012c50e8d1317aa042c2048cd081ab0a1408880d500920a1a088c0490372012a07ac049009605d4be280f50b6e100c0d84049822202840248cf48227044c67741118a9a04441e285df009234445ed812b050a59b4b3482c9195a0f94396987b0dda3aec68f412b8a9a01245ed8d11022255f40cf8c77025632b41f2821104f6514468f85d501da0c2c18e8cd682570f145c08049059a30ba024c04902230284150854d058200ac0ba40fd82aa4462024c0fd0a9a04ac0888048823b025403c8f5e822315341e282e72e2600ac5c640498222047407e854d0256344c5ea80492a7a4c8466840498be60f8444e926d038a57cc17380c702660124614412b82562f54b738ca682570b540158bae81fb03f408e878c8223044408ec0fd0f120284677811d19365b9c3748bc8823b02841f6811380562f22088c6c501da03541e781110a9a55f408e86cb17aa5b9c0898ca6823b15341e780ed17ba5b9c657811387ca09ec3f396e5044e0642088c0a119de1b2c67b40fd814203f408882d507d2326a088c5df01fa0e2c92c839702a656841f28097022244f406a829d2a321c2c89b411190ae0e9c8a0870506fe4e9a07ed2d7014203f492980db020b0b5464d40fd8142054c67b80ed19de1b2c2ef819f17925b9c89e8c9b0dce09ec1e787cd016e0ea492c80b92dca03f41738021043e307206ac3d90d961b3463840a38b3a000a050c2dd01420ba463b40a181aa0ba468f80a3014254f402540a381460ba418f40a187b602841f781050226044407682e305a2197455081ad180d044e08280a305c6304a082c10501460284089871505a24a0c648959b2efe2ef2089c3db01420fbc088c809101622ac149410586d212ba051c3db01460074025978b0142028c06a81052b362f72082c0d505a232bcbbf82e31861028e06a82e91a3e0f6c051800311b6202c44f810514162f52082c3ad02220282051c0d50142028c57781050db2012a082c3db11b620240f4849502b5028e1f7820b01da02842fc81a107b6176c28785cb020a163c1e782790656028c13a411187b6236c40488ab06aa0fbc2f9840d28320a2443e4105af16012a06ac2e907de041468880d517b5041605086e903424a74025875f05d20fbc17d82b1056e0a9a051c5df0a1e163c082812b07161f34b3440a18636028c64580a081470c6c1f780410146007412c83db11b62024455926d02be0b04b3195f31b1a57dca0c81110266031c37687332ef6077c04a807906f63d52051c04b00820fbc1ed80a313ae05d2050d64305d90166050924700b2493a050c0a10e861d3c91e40a1a4921d1491840598e9248ea015c02b01aa0bc405081130006049c2fa850f0b1e538c3e2805880570bc42f9802b2d361f644599875023a163c005402b81aa0bc4050802b189631e463b86e70d96044cb0c800317f20254b44402b81aa07846568d1f07ca09ec2ea831d0d1203b415b802a83c303541e182f10bb6028407681130006049c2fa850f0b1e538c3e2889d03fa078418c97a7009632bc13c807726e6096a0fec3c3027a0d9cc00949b195e04b4b76804a83c33244b0c82e7182504762f980a105e203540898003024e17d428794e30f8a016444e833b0bb65a6cb7387d31a3e0ef416185d5258204741e1804b06ce6004b4840598f1203146d1804b0bae554c62c821119220b5402c41278676002c11d82110cb5044e1f095ff0b3a3d341b7804b0bae044c00595b7115e22cc3e387d92be604cc0ca8103024e61bc0f041138b3a17d42878e9929c6040c50240d581aa5b9c0fe40d58226035464d411385e2028418b87c501da0fa4122832f198a319420082b7251230740898003012a5bda197c0ed05d20b8cb5e831f009610040cf82b717f1091617880a1062e20245f78c6505e20c5c3e283190096067c076801d000620245f7827b2efe30741e7835b048a109218bc5f307c249b445595f30f0a61d414442f1814203d402296e702225dfc159c2e703bd028605088af0fa60acc2f9969b022225b410e8316856702843e995f3026622bc2f983e130ea1e14afb87330dda02640a2969b19520b642448c2a81430f8414287c729a2012c44f95db05e249b4404832f05660c6c5f782a12bfe096418d835d07a61d7c2f19611258659b408180a12f660aa2159c2f124da20243e394d10096227caed832f0fb222cc2f983e130ea1e1409f873305650cbe14281b10bc6067c1f0953d19b22fbc67b83c52aae55f4aff966d0206000c050835d2f6634642fa850f059d0bc617082f1113e576c68f42f185c21f1ca68804b05e2011218bc2d903bd0bc6af9813324b6000c523813f0bea163c21f95aa85a7025437f42c39a2e1cc468f42a787623aac3e3880b05d22fbc18f42938e6256dc0a2415b82ea22ac1f785a52b9e1ccc39c81450bea143c2c7809929c6056c5ea423d85d2) (q (ReplayFast.packedGroup 6 0xa5ca39820703cd0bbe17694a1071e0e34177821d2786130c0c3886c85df0bb42ce97c503ad0bb62ce802e85b7445c15890f8831f063c16d42e59f4a07a47d842db9eae3d7c0fe8f5885b307147af42d387a21dbcbaf42cb8bee0b0c9eb946a858751a49a7424da6864472075cf5d01d63fa211acb6305aa2cfa0ebc045064a0b8417e41af835e0b8c17382d918d906be0d782e105d22fda0d7c3891849063e0c790fd0416442a0c7c259056243da0c2c2e7171504ee1b6879282730ba40da410dabfe000a04dc4a105e502160d781c51879016e1b782cb0136021402d82c3030a063c07682cd1c62448c086827317d22e441728bcc821b176c43f93ae81370b0c0c782f10586063c04d80851bc1026e161818f09160434ae14085858606140c781890d6612142488497073a37040a280ad2816021202dc2db05de016c04d803d058606140c78189268e109c2ed82d30c5e05d4b5380ad28765f1a04dc03d00ce024202dc2ef05b60074161818f01360bcc02d806727ae37cc2fb824d0232139a04dc2db0d65016e17782db030a063c179834d000205141768309099e016c2a382a92139016e033809100460d34000888b214640f486b82351fd204e409d809b03ae187402d42f385e6442c89181f921f90bbe16d86b30586063c0c482fb060a062416182db031e0bec35980ed0616448c87e819b05de445a185c18905860b6c0c782fb0d6603b4177830986120a241549114861343ec0e790f885df05840c4818f0a820bbc16181850c3221fa177cde51c3638c41778e2c860b44b488282a9226d0bee01e81ec85e70bcc12482a921ed0bce88481fd21f50bc623f839485db448c2a390a4821b177408642db86920b0a169c5db12f10b360e281bd17290b2eacd82c386de00ba11ac88b2fe608d2160c29728e500ae231802a85671a8c01542b188ca00aa154c461005501f603e802a854f13cc01542a18b1600aa14ec4ff00550a4e22f802a851311740154287882e00aa13cc469005509d62c0802a84e715fc015425988b200aa128c4570055092622a802a848b114c015423b88a200aa10fc44f0055082e226802a83fb112c01541f9889200aa0f4c44700550786215802a83bf11b401541d388d600aa0e7c46700550716352802a837b1a7c01541b98bea0cfa095c5e10255015e02b83f08227044cc254055877e01520d8c19f080d0046008849c835b007c9cc419b88b600aa0c8c28d1d0e31b20bac06f028a581400540ad815a37120b6c27b07860f941d4415f903e2d8a03dc07b00550576139824882b70cf40598c4c82b30a6437240cb8d1a032c22141558c1a07e20a9c03d023904be0cc8859000503e60c980f882571c9cb2840a7814e1294015412784ce1aca08ed34706c2109a089c5dd0081044603384c50792110a085c02b102a4412082c2e105ce082207bc1cf05e503d60178041075606f206ad553021255aa03fc07f005502ee25183a1005502960fb8c8b03f5028624f83530055012e0ae802a8093126c13c85e3033e04fc154850f087e14bc2fd84ad0f6a15dc3d8816c805702840158cf500924b64082401386ba160c39c85ef0025012605081130057035401589ef07ce029405d80490096000c07a8d130bae554c66c92651a3e30c412886b3023903d6052802b0092012c07a80bb0006074c1f396ed19a2499461486b305a503d6024804b2dda3442015c0d502220c4ca96810b01ee03d4393802b023e049c21e873f0d8d00ae024804b014a00ac16480f718b20c64638402b8222042c07b80f50092012c095810900563342095c0a501aa012402596f102b2329c1088c70824f012402583e10056334468681090735044608580a50092012c08881d32aa6175c689411181ee012402580a519b25bb466840f781ea37d41b383e30092012c20480d50f12344c06a8789014a012402594d1255a31e207acbdb01ea2f7405d8a8f014a012402581d3177a0f0475c80a901ee2ebc1f2928d173e5d4413d92c907220c2414d40f781762a3c0528049009603d45ee81d3177a0f8c1b392ad05962e7a07ac0d50f1203d40628bbc81eb02ec54780a50092012caa985d717a9029606a80f5014a04444f780f71779044606a80f50f8a22ac93680bb01ee2b3caf99419148e04cc399809919a503de06a8365014b1f3c45480a5024e03dc024804b077e044207bc10b01ea1f1493687c701aa01240258a47025203dc6694127814a03d43e38cd901ee2f72052c12701aa4ebc06a85db01aa1f1407a810b00161ce4c4b81330b0620fc2f785510a12000419c88ab2de603b42fc81a10f9e22a42e585f907ce5b5cc4b81512a6a029401092d90092012c6488caf195a04bc1938d84824f03543e2810b312e04cca9a85f9034220fc093861901da13242e596430a12002c2c187392e3d049e06a87c501ea042cc4b81330f9e22a43e487c3107e22ac024804b024e15e4ab9800b0aa637d439c85ef19b200042a8837d0686142c93e8d850f3a5bcc87187210d7219fc38341279bb60352085c0bb000503d606a87c90f86042c07a812b06261c7c3d487c5115602ec4f78153024e61d45744127821603543e487c301ea04ac05d87a906261c7c4f7815307c20f8c024804b076e1ffc3e2926d033604241ae8a47060a345c1c2856106da30ac16d812682a72a3c19b8bd68257) (ReplayFast.packedGroup 6 0x1aa4019820b0056032c12f82690cca197c116828122fe45746cb87dd0fd21b8c8ff84d304264152019c0cb04be09a4332865f045a00cc7b58f791f420ab46cb403f8496032a019c0cb04be09a435481f90066017c7be850704d2097c065861b1f0500ce01980cb04d2199432f86a90fba00fc7b78f6d031a088c6a28631008a168c380852526f2131c7b8403f819609a432f86a90c9208b46bd8d9729f20a143418e351f723cac283803f0bee578202fc22d312100ce065825f04d2199432f86610d5208b402f803303e20d547d28f811f96367c6c993550fba3cd43f493cb09a63f3a02fcf3f1e7a3cec7a1805f006a367c6c987dd1e5a1fa49e584d31e8907c60f880cb04be09a4332865f045a3dac7bc8fa103de0ab63ee87e911020a1c7d184d304263cc2143c7010d720ab434086f483e31aa40fc80cb04be09a41168507050e07bc3ee87e903e24f647be4287819609a43328f6d0447186c7ba41f18196097c134822d0c364f647c140cb84be09a419e86650cc6197c354822d218a09dc06583611b3e1f743f481f104460d7c7cd4223845a1aa4331833d04d2097c33290c5019609dc32f83611b3e1f743f481f1050e0bbc1b241f1a2ee4f648de40cb86d2032c332833d218a09a43318661045a4eec0f88f8b23a6422419990b083e30da40f886a9020e0d920f8c3690196199419e8269218a197c3308fad1f623d04145830303e2088c07a43698cca0cf4134866304ee431412f865f0d521924116835b06d20dac7d68d9f0fca20742108223008a1c047d784dd20750dae1b4835b0056460c90a8d9f0fba1fa4371921709ba084c82c436986b6473c7c591771b3e1f743f486e323a21374072905086b70d6c8e58f8b04a246f21adc35b0056082c8f7435b9f3607e47d440cb8cca0cf4134866304ee431412f865f0d5208b40c680cb00060d846cf87dd0fd20da4022807b05aa0d6a1b4c0cb0cca0cf4862822d04d2198c13b86a90cbe0d846cf87dd0fd203b412f82871d5e3e2c8bb91bd0dc6215419390510bee136428d42878cca0cf4862822d04d2198c13b86a90cbe0d846cf87e5103a1924143842086c30d848e74367a2ee082c8be4327864e47421adcf9b2a8e3dea065c5250d5203b4065833d1c4d032e13486a9019640ea1acc4d50a350cce0b1822a84971aa428342238446198c32f8383046603040f242238bb61aa4143836d04be092c6ac822284970a1c1b6824b04d2198c33086a906665fba111c0ed091e136c2b180cb0aca1e34111424b8bbe092a199c9fb07022212143c665067a43142fb86a9050e097c13486630cbe19841168361096e0d641ad8d9f2dfa03043ee85df0fd20e040ba801d000601ec13a8f9b1ab63dec7d49547066655f43c3435b845a1aa419e826904be199486282851af61f743f4836706b63e6a1b3c02b041647bc2ce836580f6000a1b1c3631f363deca6c8fae86c7082c19386e322f90b3e30c82ce86c347cc1058fac86bf082c1add3d91ef50d66794820b20250d5e7ad820b220d0a061408fa103f23ee21aad15f04163dca19ec6a9067a0a9e15381b486a70e04a2f43499eae091487b434385263d821a0c13918cd0cfec239264867b1aa414e433781c6186c1794333833e1232197cf5705123d7a195c29321f90c9e105829323e905f61b1807f02f9012e025934705b50c967168e1b00560722110c22123ee3ec410591d2849f165c1274305a3ba47141288f9285eb1ce4adb95830ead0b963b7956285b70b6c172824904b23ee2172cfa103be47f216dcfc32456094490342d39ed24414164c20b22250b167e6920b041647a215cc2951f723e441548fc2852b0a548ed81df23c50a56158802b24550a0e1418fa11f7207e47c842838502476c12891c2850300ac10591fc84ef4314ba280351f15088611091c7048a3e52110c29305c907ee12c8f5a83ef0b6c7ad41f3a42a47ccc3590b483cf3d741248f5883af48c40e9921883a307448f0921905263f020e8c1d123ae09e47cc41d1833600ac7da41c99ebe0c147ae41b7a20a44840f4911282af441489b8289224105467f48fe305523faa084ce2928421912071c32501c643f40f4910a81c70a2411d90f681b7042407a40a581b6010407182b92c86029416240e381b6054407181fb05a20724bbf82e303e5054606d82dd03f5036e01282b9008a06dcb7381e70391009601281b703e50096b8b82772c860b141b681d70392036c0e8821d24d253848d2815702a20afc39981f70502008437680250bde1a743c088b10b060d74c0d41d786da0f8c95681478592038a049c147012623ec1f2872b0e4e0a5424c414783ae024e0a392e50ebe024c17c82f502db0cec0244093abba23ec1e9819f050609ec020875f07ca05b4169871901260a541108238864b441c87c81fd222d0c7eb7382f4819701b40654121824209444ce431d8716501218dc76920690c6603d8f6881e343a40788f54830b0614174830b85c62e52184cfc705523e62182c2a91ead0bf67e08fc704923e9a0c2c18517a10bee7ac81f91ead0bc61789025202e07e480642f185e2402c0fe901485e30924154900885df00bc176d7c52e2e0114103c1d705c20414b0c8256820f167c2c9810683cf07ccb0c82b8820f0bb41b781e700020bb4083809683cf1674176801d00825f14a5083c705de)))) (q (q (ReplayFast.packedGroup 6 0x1994331865f0cc208b403991e9249a45a401a95130fba1fa40659067099e134c162920b24960984a6c918e819708b406582c5241609848c7868728f1032e11684cd2496015c8c7826101ca3f32039c15b010200fc067865f0cc21aa43318665006601cc06582c91ed1032e09d815b007e1994116826121c6032c868413b82b6020401f80cf002a1aa4330865f0cc619940198073045a07840da84b703e21f743f488810322134c09d826104863ffc143902a82771aa401f80810cc2197c33186650066033c039801502b607840da84b7045a07c43ee87e9032207ac14584d31102088c08982ff0276444a0f5d1611ff6082c0f541f183e2365c105904b1ff607ae1218f7483c300fc040866502b608b438081e10fd64bc46cb904b09a645aa0f0c15b010200fc06780150d52198432f86630cca00cc03987010322134c089916b0486138c147902a832300fc354822d20ae082c79b826127b241320adc03f0102033c00a86a90cc2197c3318665006601cc324822d23da456c17f828b03d6056c3ee87010fd247ac0c884d320a506468e4822d0ef20e0400581e128f245ec130818d0961056e067803f0cc619848f68081008a1d4c258413b8066197c33086b90e0219fc0c882d10de901ce26784cd027609844458073099a03b40ad87011fa20394834415b898a01146e998a510821d4c17d413b845a0afc4b8813b02b6454c8c9919105fe0a2c3808c531d0e0a320adc15b041e1a0410a420f842641a20adc7eb0fda4bc44418d97050e45aa09dd17b20a647ac143888900ad044e906820b1fa1033e35480ed010200fc01986650cc6197c8cc91b51d4a45641168d970fba220406782611f0e082c015919d235a1334262888b236e62943808044819f45cc14391b7099a134c1814081810200fc44d4081807e005202fc4cb30a500fe067865f067a00fc88c808108e2020432f803f1c6a1aa407680330cca198409d808107c6020401983f70c36198432f803f0d5200cc331838d0226017c019865f0cc218ac3178741046d044e29d8011070250344428282810300fc019833d0cc6197c33087932232186c125823680bf093c0a78261068900fe19e86650cc6197c354803f00be033c089878d070608cc060808103ca0d02089c15b0cbe1aa4330803f00be0cf4067866500660c4c1e283c307820abc1078113010202cc64087230499083e0ad83c3078a03020adc65f0cc2033c1078b810f19044e3c690c52042400c17f833f055d00fe32f8661019e056c01f820f04661e24106821d0225092e1c0829682270e3c1c5831d057900fe3c680cf007e1aa401986650cc6197c330862b0c5e0e0429d806f0e820a8c1578e050002150c2a3811305fe092c20990a88227044c861945f1ea10a8e01986650cc20cfa0adc0cf0cc619844cc413bacfe16f2067c65f0cc2033a01fc65f0cc200fc067c78b075e1e4a01fc033067a198c33086a9007e46548cf836103f20d4c8cd403f807e00cc332865f019e1e346d980cf0066198c354813b054603040ad8003054243aa0adc08707aa057416a8fe12c32056a151c6a92aae57fc65040cf80661994331865f0cc21aa41c1820f054608cc06080cf02750a3e25b828f0681033e1c7838b04c2033c1a0835f0e0208348cb831d89a60c721afc4b706ca0aec10642af8f1a36cc157403f8066199432f8661007e0d7c0228033067a0d9c30d90e886cf1aa407680330cca198c330813b008a17dc9c4804508ee18ac8728e0503f204448734365899e090c80081f920090d868ca919f00563e12089ce050056430201fc0330cca197c330835f0d52198432f86630cca0cf40198113008a0d841b2803f055a133c3a98d3a807f00fc267886886cb198432f8665067a00cc089836505fe19943a990c686cb1aa433086630cca0cf432f803302260d84880804508ee03b433286610c5638140fc8111221d0d869b780448227011430d90c502260a3417f911c86bf0a34089c113308e49943c6435586ae43e2193c3271f5d0cce1b38f7a860746748b991591b26413a111c2231fa50bee7e9802b23d90ab61408f5d0962082c884428185f600ac12890f6849744047b2802b225104ee8758f550056439201fc13b007d088e8f6820b241d061e0c3801f29f906360c68251005647220c6cfa703f23e6209dc13b1f2a07e47d241738416481209dc2510056471a01fd1df2402082c7de40338cbe09a401f803302e5032e6cb92770425017e30d8506806700fc07280cb006600fc02f825f04d219941168f511ea6365c3ee87e900ae13347b1403f819600cc26782691e5e1aa402f802b019600cc26782691a7600fc30d904880bf032c01984cf0cc621ac13486631ead00ce02f8663006643da02fc66300be00cc1348f5680bf1aa4128805f0cc6032c0198473007d017e01982690cc63e648e4865f0cc600cc8f480330cca198c8ad86a90cc6032c019805f045a009c6cf87dd0fd21b8c42a905309a647aa02fc25f22f6097c8ba82691eee094409d91788067032c12f86a90066082c02f818d027646020c6c05f0d5200cc10580cb0cca197c116818d007e186c90686e30fd64bc40f8418d80be032c0c687eb25e204ec01986a90416199432f822d03e345846cb920a831b032c26986a90066082c116818d0426415a0c6c05f019604ee30d813a80bf) (q (ReplayFast.packedGroup 6 0x17c086816901da55849a38009000a03e40d0819b054f133c265889484a71acc0e441718006017c359816902e1089e001805f0d6605a411381719ebe448c0b8802b2ac241e2113c00300be1acc0b480f50336131403d8d4103920b1cab093470a3a089c00f80f880bf1fe4086816901da0a9c20982a90b8a0b4402f825310ad0b463fc86b302d20bca154c2a7082605a404a805b2d4204346b042a7812a016c3fc86b302d20654b05806705e50a96be3850f0a221484a1d80c283cf077c15882568057448c01590fc80971b1402582a700de066c89185432215066e0f381df04b244220acc1eb037221da0a7c19b029d022e1ad815906b6022c7c681e91f3907b60dc82028383082c7dd41a5a3fe0c140158fa2812306ec0dc817681170d6c1228293237d003e08880910116021c0f685330302003a0a1c1eb0286159c0d282a4824b40dc81e82a9207d0446103809105a2022c04181c103d6143c15e8181024a03b498181a50d2e0442168c1c10a1e0af40c087b281230b4404840938d1a01aa048c1eb038206e4103850f10ea358415e809301210b460f581c1040e21d4a614249807a019c23c80908337066c0e7824883370b4410f819b23810b468e681f923e109260a78249055246f2007c2270452143c0e081eb029a252c09280ed001e0a8a167c1eb00d6044c33a42cb8a1e0af2164c06b0226208a0a7c14f239646fc11d91d8829f053c8f781fd2425053e0f4828923f500560a78014855b0ab400a42c7859e0052161c77900290afe19b8014819f033c00a42bda906005215dd41700290ad61658014855f0b0c00a40a3814600520a9c1530029047608e801485570c5c00a411182220052153c3d7002907b60f6801485470aac00a428f87f20052145c3c90029045e08b8014850f0e6400a40b5816a0052140c39d002907360e68014825304a400a427b86220052137c47500290846108801484b712c400a425788e60052121c2430029093e35f80148133026400a405180a20052126c71d0029092e3868014848f1b1c00a4237874a0052119c7d1002908a61c08014844f49c400a4223b0f2005210ec3130029086ea5580148433569c00a4215aa5a0052109d5730029083ead080148413570c00a4207a75e0052101d317002907c6375801483d717d400a41e18c2200520eec60f002907062cb8014837717dc00a41b98bb600520d9c789002906c628280148353189400a417b8c4600520bbc621002905b630f801482d3186c00a410d8c320052082c617002903de30a801481eb184c00a40ef8bbe005206ec5dd0029031e4968014817f09e491540b9817202fc7d982891f8902fe1588293243902e68f28f9703a6475205bc3cb002902962cd8014813b00542cd80ec801b003400a83cf0bbe218c9b3400d844e003203bc96700ee5c047a7407782e205ac8364073a74e0052027c58f00290036027800d017e05a2006c04f2c964b940069611009f00541e785df24b2013c00a807301721f32039d2e5001b01cc1bd8015079e177c9b380b7033e09ec1f4875125ca0af415d800d06960d1417b81bb00da06e4a1d4073802a0f3c13d819f2afa555c1f280b70172086403b976f1476003426c807328760d3c17b825a80ef0b5c00a4073802a177c0cf85f50a1e03bc2e5406b8d6600cc355404587c6499ca50404185023d74884820b21f500be44280052889001e0038005006e191a012c5fb10ed005601782ed000600bc00a802501490056039809d0092005c020801500d601bc0b080450be204d423887f30452178ca38810316e605dc1ee87bf01ee49b40e080c700ee041204ec54d002e011404e82e104ae013c16a80f6813b153404e804480d7590c035802f014b011400a878b078e2e0404ec2e7040501ae035807381ea02941db8073002a1e4c3c583c707c6029402282e705c20b545c083bb043608240d4827b255d01ae00a806b0f25024e0c0831a80d7005c3c540498092043403d859b100201ea009cb89172e0ee439180128093027400bc3c52f6e005c0d881b2802f1e24022854d002e1dbc04940178a9a05b400b80dd0f12011402085e5078a1dfc0d992e502f6584496181bb1ce60184035804904de21140f040498f1201142a6816d078a17943bf81b30082077427c80172c224b9406e81bb009201bc035806100da4b0c7398419061a07ac2838493073e04ac3b3868b015907ae76d88ad08e2086a0eec2b52dce0772024c75f0a8201220f0c2032dce086a049c2d5012505b6aff81b30f1201140b682d50f121d7c2a6807705f105b60d980030ebe05b20d9c789008a1534103417ba5ca0c7c183414f87a257043be811f0e2e15c208ac2ef0b2e053c08a850f2ee662149d785db02f613140768569034a00840928d61058d06460ef802b23cd056e1848fc08203044c08086aa82b309e410f819b1f1104ee1b8805a82271acc01992bc821342cc2a3921081cb01fc7a882471ebd0096012804505ce0b540d94025805e153401280f5076e0394058804525b20b540ee40e5805e1534012836d2e2e000c03981a90f921ea43e288ab012e011407a835d2c8601bc2c187390f3a1c143ad40db8d6600cc98f40cf8bb6166c29485170a4e604a065c88b02110206335815880e7036c052403f853a0a9a01ac11323d500ce01f8033012e033c3548081007e) (ReplayFast.packedGroup 6 0x9c02b83431f59015e01382932231009e01380571e0e3afc331831480af009c71a807f098a02e41458e3501a64bcc26784cd111600bc10b809f00ad02e6013809323c501fe87f81bb00fe009c71a80b9051638d401781b92436172c13c8517245502e6979807f004e135c26a80b9111600bc90d821704f248ac293852900af4594831923f2316490484a8057017f49dc0f740b989ae01fc013804f017202fc90d40b9a88a010cbf7407f804e38d47c88fc31ace198c21381b9000a22149bc804f098a080a013ce35004e3e446b3807f1f72073c7d680b91f96034e0dd84c50a5902e603f874f1f71027e0dd84c50a3d01fe03f855f0a5202360ff80a280ff1a744458f7f1ace38d497985291ede085c7a181b90a4e145c0dd84db1f96172c79981ef09aa1f740468fc8804f38d40e9809f004e01fc05c80d311164bcc29481b90a4e145c02f908f02c603d202fc1bb098a017a07ac1d303be10a471a8eed230a431491181f309b607bc349905b0fba48843f4952a81a7009c2af852903fd02e604f802703a6077c90a8efb1c6a06ec262851f0a9d009e0e981df0d3a028c90a80b9111609048c484cf099a417c00192f3246600748b1952b0fd64bc4013884d01be0a1406090268173077c0e980a3242a3bec71a80a183d606e42878320813f1a7414a81d3239e05a48f44031a0f607fc0b0809f014a429c0b290ef276a0254897822d04ba098c86d90cb276e00c43f592f11d8221347f682851941027e85381672249027604e809f1f4e087c7da409f84f209448fc409da4323f041229204806b1c0401a40618046002403040838372077428b805e80c30a0c3808060810340e40fe903e8057072401582b103be43ea03ac15b032248c415891e08097012c90491c905623e9a030c1a5060a07e40e0404b809607f412c8f9880bf0b1c2e5809d02ed012e7e3820b23cd008e0c691e102e63f0200dc075065a074c1d9400980464d1c00d800902d200fca7e804b277607da025c02300360024a7e803f268e05a405080db1aa201ac359868f050a18d442b822d0ede088402587eb25e2017c04097e680970ccc19383630dc63e2a011c01b001205a4362803f004661ac9dd94210096215a011c00902d200fc08380230ff20254071865f257a3544035868f0746215c3ba944f10f1008e8838f5b06ae096487c9117050e149c6a8806b0d1e431488e82850ce6078c86a401b801205a400d80610ff200fc01190a080c3006c004816900c235440714061801205a400d806109ca036c0714061803600240b480610d660284083809480c300240b48061053207d4bf38107311d018600d800902d201843ba885700d6038a030c285045a020c004810500c2503c3ef8119003607840b480e325f2036c9cb98170535020e0048169007e006c0f092510142197c035868f0dc219cc7a583330ede0884a40805f84ee4a9c862402386ae3d6c87c852920ea058c051401b803600fc42b800902d21a3434b86c50095006e00481e1020a05a4076801b0dce1dd4011404b81fa12d488b40238dce008c0cf9259086259b41ac9424804700fc03580c1222e3f9c0de80b30369006e01f801b050a01ac00481690d8a1e343b7811f04e2008c06990c5050e07da011c16901fa445c32682711116034c86a81c71eb5006e28a801b0ff2034c08880948037002402781b30c7a01ac004816900de110c3a08005268e1ce405c40098036008c0d9885700d6012c01181b30dce145400440238036008c035817110ae0a0406e82e4809b03fc153402381060134001801b03da002411684cf099a027c14281250046017c15e83250072194a011c1b901da1714287989f00de09d412b90d7224e448c158805703921fac32992f1004600ec42690c68107006c179404d8036012c0868083009a1dbc1138534809b006c025808301f2043407a86c501da013426482270b9503e600d809b0096043407a841b0dc2199cb29853b03120a92041c78d0106006c095804a8107006c02580090222020c221888b069a215c3b7853b030206241a5404b814e053c10380670886215c06e820280374bcc334928b0472006c0d983f510a21b9a00dc78d0ff2082400493472ac203e411c86690ede0a8c00d92d906e2007a00dc1b905ca144400d811f0419006e97987f900361dbc33482a30486363c142822911161a640258fbf245e096490142439aa201ac3478285045108260dc820905020b9200dc6690f1a1dbc151801a847355843fc812e845319cc86b8f5d2252078c863417180d6215c3b7868d021a05a40b8853483cf007c992412b813e1dbc0b4810d2ac604ac36e86df0472079c0b8809a83cf1a340b481e7005700ac0e441e782d2079c0e4409f82d235446c786e70ede04ac1148741013d089e0b482f302e3144c004816901b6354403588572f8e1dbc3ba853b055a01840b880390c8505c613382430535017e086816901ea396ca13401b84e601ba004c6b300be05a400d809b098a043407a86c5009a05c4004876f0dba1b7c175809e80131e3400497c502e31b9c0d981ae8037002402f81690d8a03b49798669009a05c437386e50eea1b0400d4171aac204bc0b883f50eea1e320b8d28b2ac203e409786690d6621443b78339013d006eab080f9025e006c9f6400980be05a4001800900f6094a004c171044e))) (q (ReplayFast.packedGroup 6 0x4584846918120ae483c02c92088097012c11d905d2122461c91390c500b302fca0f404ba48e41948c69167212e07bc34394fa806300bc002803d011e0194c47870925e6000400d90ad28ee00c42938003066a012c074902e809705948ce91bb018645ca018c001035100be002803d011e1c2400080f9000651142949113018a09d40888436804704ec1318094803700f41168249012a5a9c08382ba800302440028969007a42b4083852703ba1c2429482c300da03e4001944525e6031c0008031026a09fc0ae40058046041c0178023020e000c002913701260b4a002c023000a006c0ee857901da1a7402c804b1aea052202cc2b104b500be2948003003701a48564005804600147b4869d0562074c8eb81070035001601190ad000a3f1c017868f0d1a1a2c7c18fa70156152c00f822d086900be002806b1f8d0016890802f000a0a4c8824005848a008c08390ad0a5251140018005049a058c442908c805f0a4c01181070106006e00185290035008e011809d03a200bc02c805b243e09e47e3405b83be073c7da4059813a074401781d71f81008e011807500b601c47e0923100ee48c412c92051e0603b4069805880ef3f0412c92051e0603b4267869701424184001807d088501c602d8023215a01c417e81df04a24822038c07100ea03b405080d325e6222c04f81d500ee077c7ba8fd304563d1a03bd24722ce08ac84b40719aea077c787405b854201ec7e0402380b610a401180df00ee14cc3d980c704ea01c206fc05b01be0b24043807180e2044c91e40df80b642b42a282c9010f03640a2405ba15a021c0498fa702d60b2406c81450226016a06cc0210005021e049920480fb00744fd80df205100be126802e80e3152c2a190b880030244083800101aa05140388187007a623c01f842705be18bca1d84e4800303540b48145010e061c01e807d1cde0a5c00040c5827e01bc00580c50021035617980e302d2042a067c1b501aa0a32063c145043a002a061c0bf27b102ce0dd810702d902b6150817c814f55a414f409b878616ea044c1810109021e7b4913704b2444a042c00f0362033a007c085001e222c1a6813b069502160428113020e00842b980ad0289021602b8107057e1f8c21381070cda04ec35a405b8212481202bc107012100860838020808b015c04980848077149c0c74021807606ec010403b803a5f140604021808a008402d8097003a026c0438089007600e43598009053e065405380b301b20b9c0da40a7824a008402d82f107c652841c695fa81370494010805b012e01bc0828009298a026c1398fe88137008402d8097003a02cc0da81bd024a01bc139801d036603f408c81550e460f5417a83e104a901160638021007a049402d848b084e0a5ca2e803d0916109c33680c2804301140dd836f294206640cb8d490726011c07d814b045e0082022c12f024a026c05381b111160dbc0cb94210089035e02381a1291e035c11b412f825e049411881a9012e0de40d886b2825f07b40d88112825706c41034125801e049202dc37900b504961b78486824316d405b8218823306e408382230231047e0cd8f5f2246094488541198372041c10780092d76498c3c640d58bae035208bc35d01a9044611d9230820b06e411140ff822e00e4209988f28b503f607e80b3015e2dda07ec0b3190103e602781588103020481b40f583760732073c0a5044501562ec83bf0be2067439c83e11d4261d46b488af11661f1c09b87d900aa070a072c1bb03e1033e08381ec81774d8c157408b8116076405d408d93f6110c442862b061e029c08c8037056901c6038808c80af015c1aa40b99fc63f940fe8fea8157484491482451fa9014606e805080e301c412281d3221502160fb8085065d023688381fb222d020e7cc81d323cd01f62b590ac80db00f40e5405f812a019ca2f888b04d9009e0138f5a803f041c02780a50106007c000807b00fa1ce4552401f8106007c08380a5012a013c0dc82970582063ca10869701ce5054221874100da58fc38d853d00be02160fb81d30655017e0dd801f014a041c04a818f009e05240018e3100be380a041c0a5020e025400f8f570d663d7c14481f700ff05a47b4401f814a041c001807b0a2e14a400f81e1014a03b4021810702d20254041807f04763d7c0ec97e6808706e40cf93930fbe172c021930e80ff145c0dc8d411eb2136cbf7804300fd020e08380a5012a007c0b48f5a80ff145c0dc94690b95007e00f81b900e501c67af823b1eb1007e03883e3014a041c04a80710a4e087497980032a0e0ff41e180e50dce007a038c5290a4e041c05292f300e20dec0c181ae80e3041c06780ab21e9017e04281350599015e1a481e905263d6200fc201003d009e83a816f21d1007e013801f1ec2091488c4027804e443200fc027009a007c16d816924860964905401f803e009c14181690589007e331801f00ae21bc2a7800280af007c013804d00be5494979954d00ae4e4c3598121053e0de40598340803f041c29486631c6a39bc05181ff0646020c027801f06621324446405faa4a3fb2026c027009a0b6c7dc8fa1022606e489d82470a8605d202bd54d025d01360b48fcc804f009c04984150572015c03f8e351ace01340ee84c50a360232026c0f700e2028c02f8161009901fe158912e80af) (q (ReplayFast.packedGroup 6 0x5e003801700060084083802b01ea06f4011810d0f1a0094718802100560484083850f010600c4265814300e2047a012c09302260342011c20f226e16c41674017800e006c06c814504e6000c00ac29d037a041c891912d01b601543809126800f003c00380030042007400a8145002e014c5a44017804200540a2801d16c6322c146840105c62c9a00ac0230229001e0078161000e0054012802300f6005cb0c8b49019235a439980370266026201bd6630faa1f0c03d82a106ea02b40bc835d164e040c14683b5028d009619d8068802b005419d8144802b058401582a100f6005200bc03b164d00560dc804f004a3d72003c01501de001c13d833b027d001e03d80ef013a058400b80070166023cc47800100ce1e341e9811d01aa1a7406d80d72f8e05a401b401781da3d740218040802b058400b804900960054238803b1889012eaf1810301de027402483e324c63c34146835102fe1f0444f8a0b036900ee04a86b305b100de15080a1059e448a019c1bd053a445a007c00f0036069c06080330042000c03d8035016202bc0da82d5037a18fc6264035807e00d47f94033834e03040198037047e3fca01bc033034e030411e8ff2806708340d78033076202440664033834e030411f873d006e175c01d8107115e22cc3e387d9035657cc0818032807761d401cc115028900de01f8035811a3f9a019c13300d900ae0d8824e802b008c19d800a801f006c00780df002a00ac1508003007200cc01b402b802a003c06f802b000600e401a80379a165bb43e788a91a164a6408c828c806b037c0158003007200540078033837e2f0c02e402b81be003c00a802b0066043c5e180aa8067037c0078015005601ec0198cff0bae00d408b8cce806b11dc07682b68067005406f8bc3009500ae03d80ed007e342c0da80372dda02c43e587b701e611dc06482b719450056007802b002a0084001807b054200fc0df8033015200d47af81bd036a00dc0e284b9188a5bb43e587b701e6032409e8c0e806f068c0674035802a00cc010800300f60a840d386b30126036c035868f2a4a215c518804d2dfe02fc25680bd03ea09ac1a88373019e01840b4803480670f0c019803700d6215ca62809b04ca1aca01bc18f099e601200ac0210786069c04a8847002a00cc01b81f50ca6035201bc021034e211c1e1829f053600243134033a5e6029a015c02100060f0c00781a700564bcc0198847014d00ce03d803f1eb500ae00780450042069c04a8847002a038c03380330012137a00ac1270135003e00780c301c2003c010800300f60a8410a86df043a005429394751eb90056070800f0042000c03d81b3034e06fc00a8f69004206fc0f38000802b11dc108821d03661d7c01b802b00ee005201bc477022600c2015c0210076211c85e8080801f037c07480390162041c0b083d101c200dc3af80dd041e0024b65800f04e6021c287872b059e01d40448d8102a23faca3a80d30335003e1e880e101ba03a4083820f00125b2c06f80390162058401b875f034e3fa471683010056003cbcf84ad0516021c042818a81d3037c1e880e1006e03740d3804b016201fc046c00300f60a840b4808b9fd2211c7ae4037807e03740d38037000601ec0398f5b0012211c0a981e5009500de0d38161020e00e40588207007e021c1399019011a00dc04540e181ba039a06fc3ef055603363e296bd027102e60668234810302e4070808081af024c06d84e4802b10f406e875f0996005205ac0b501ad00660da8cff18ce2d7400c967681af06d40918c6c819b0ba40af40c78376035a00ac1bb002903160dd828e818706ec13740bf837613aa05dc1bb0b9502d636780cc816700740039324815702ac0da40a1828a09d405040ab85aa327201bc037017501fe0dd800302f63fcc0d8884706310156004911902d24492020c07f008900ae02080550055028603d81bf026a3d740f390a2813f06ec08381cc813b15e411182a08113041c395830f00b6143c04e8089059e0c9408d409d8376076c089869701a90246455827c810b044ca1080d4807700ec08f400584be0012018c0310131020e027820480fb0084260407781ee156203ac107029901c60dc8d6080db02140c94069827e2dea01cc0210071016e02782ca80b302dc11940438376145c294804280af06140a0977d0f79015623e8092809706d41f0803900060cec0a280b5005d00e6025803901ba02ca025c1b1036a012c60f82b302c2015404381070d6609cc891405583620452025c1b1022a5c5c5e58161010e06c400e81b5020e5b9c1398c9d2efe030411f8fe8807300745ae8cff00722f2c0b080550252021a01cc78d043500ce1e6808e806306e42658246805f143c027816100f60a840de80f9059e3eda011c3e10169006e0dc80e6800b3c8cc364001806600c40178001000a42b40b080950036008c12e8161012a08b408584cd00ce5bec89b90e321a245041948ff280370584018802f0002001400d80390ca6042a00dc01b215900c600290ad006200cc0b0809504d2006a019c005010a000a018c005011202541348033020100be00280850006001400090ad035206dc0ab8067276a503c00dd0f502ca4202000c05725e60014000801b007a0254384808f311e0194018826900b200bc0254059800a00f4add404b8096) (ReplayFast.packedGroup 5 0x25c5c0028007001200040d88739007100060008002800f002c006800f036200040028007022a2a32007c001000e0014005809f151900360008007000a002c546810717a205140f681b104e60052005c00b0dda001400380568017000400383db0f0622bc3e382e90006007458a83b11d5606d2004c1ed0002028a002c0d90003002493181b9001200041b6801f040606c4005800906da007c00240018002002c0048859012e02940b48027053a0a341ae80f0800300049318008800300040dc80e7009e003a002c2a100f63d72000c007000201bc2c18009001a06cc081800b000a14540098079003e3d72002c00100de160c0058161000a510c008804701d600040058169014a0112008c161000a510c000800b002205a4bf3401182c200140988513002236640dc800100de160c00581ed016e02ec2648d3a800b001c004800d00020f8c03785830366040c005819f00920f14238939d07ee004c00f914b1a9e357c0028d3a801b006c006800f854201ec0058f5c801b00241f380ed018e01ec0058040800300240dc80010342523c02c80c5099201ca000c24b001a05840078213035a0002007d7bb00110036007824b00120f04006801f0a520dcc1fd8017022601f200bc00901960352007c24b009e003603d82a11f82002e00581b101ca002e0b0800b01f2079c04a800906da017ca018161012a0194130808f007a0352005c16100360254004967106da523cc47803d0826016c1f38b8100be0e3406a811304c20d1a004c00b001a002496c80b88017006c01f807b054200340b080ff0015003600d8007001e2f440048b0b005e06f4a9e8bbb06ba00a41ef8bad001a00b2007c2e9000e002458a82dd174e003c00687bc801f001c0048b15025a0b745d383b50615002600480e1002d002601181450b06003c14e807b001605840078023028a160c03d8095034e211c01082670032069c0048035053e009200cc1a7004200d400c80248047003c011802e804b069c0588139047d008e0d88051002d002e0058f68802f005c007816100360a8403d8021005e1e3400cc06b0d1e044c35980011ed2079c03183a304ce0fac1a396fb0449005e00781a7002e008c5e180188047005c63786e7034e03040578019016a3fb200bc2e9001f003c0da80b1003601ec15081a702c2022a007c1b50162006c0b081b9034e003c0b4807e801f00fc03d81a702c23d6c423803480173d6c0b48f5c800f001c00780170046006c15080210d660cec0a2800b042a5b9c6a8977f0521008e0958017005e001a010c1bd226e06f489181690065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38779 : (runProg 6 (evenMask 217) (s38779,get4 s38779 0) p38779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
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
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h91 h102 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z6983,(R u1 Z3 1)⟩,⟨Z927,(R Z4518 u102 102),Z7779,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5323 u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2435,(R Z6232 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z165,Z3818,(R (R (R Z7201 u16 16) u64 64) u80 80),Z165⟩,⟨(R u93 Z1082 93),(R Z4917 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R Z5479 u102 102),Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z4134,(R (R Z7450 u16 16) u80 80),Z455⟩,⟨Z1323,(R Z5052 u120 120),Z1323,Z1323⟩,⟨(R u8 Z2050 8),Z5738,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2844 24),Z6648,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z593,Z4291,(R Z7604 u64 64),Z593⟩,⟨(R u29 Z1473 29),Z5185,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2251,(R (R Z6042 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6815,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7013,(R u65 Z34 65)⟩,⟨Z969,(R Z4556 u102 102),Z7808,Z969⟩,⟨(R Z1737 u42 42),Z5367,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2484 u80 80),(R (R Z6314 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R (R Z7299 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z4942,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1868,Z5537,Z1868,Z1868⟩,⟨(R u60 Z2646 60),Z6524,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4170,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u106 Z498 106)⟩,⟨Z1356,(R Z5079 u102 102),Z1356,Z1356⟩,⟨(R u106 Z2172 106),(R Z5802 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z2957 60),Z6704,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4336 u102 102),Z7707,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5213 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2286,Z6078,Z2286,Z2286⟩,⟨Z3323,Z6851,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R (R Z7077 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z999,(R (R Z4605 u102 102) u120 120),Z7834,Z999⟩,⟨Z1811,(R Z5408 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2517 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4052,(R (R Z7401 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1198 u88 88),Z4969,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z5579,Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z6554,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u91 Z541 91),Z4203,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u91 Z541 91)⟩,⟨(R u91 Z1404 91),Z5105,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2189,(R (R Z5970 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),Z6756,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4378,Z7735,(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5241,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6128,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R Z6868 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7157 u64 64),(R u65 Z115 65)⟩,⟨Z1025,(R Z4696 u120 120),Z1025,Z1025⟩,⟨Z1832,(R Z5439 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6388,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4099,(R (R Z7421 u16 16) u80 80),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5007,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u103 Z2024 103),(R Z5623 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6596,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z565,Z4246,(R Z7538 u64 64),Z565⟩,⟨(R u60 Z1432 60),Z5143,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4435 u102 102),(R Z7753 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5280 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6172,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3491,(R (R Z6935 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6992,(R u65 Z21 65)⟩,⟨Z932,Z4532,(R Z7786 u64 64),Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6264,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3825,Z7249,Z182⟩,⟨(R u24 Z1107 24),Z4923,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,(R Z5499 u120 120),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z4140,(R (R Z7454 u16 16) u80 80),Z471⟩,⟨Z1335,Z5060,Z1335,Z1335⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z2852,Z6660,Z2852,Z2852⟩⟩,⟨⟨Z605,(R Z4300 u120 120),Z7613,Z605⟩,⟨(R (R u29 Z1483 29) u61 61),Z5195,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2261 60),Z6050,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3306,Z6839,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z7021 u64 64),(R u1 Z39 1)⟩,⟨(R u91 Z980 91),Z4572,(R Z7817 u64 64),(R u91 Z980 91)⟩,⟨Z1765,(R Z5373 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3879,(R (R Z7304 u16 16) u80 80),Z247⟩,⟨(R u24 Z1151 24),(R Z4948 u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1894 u39 39),Z5545,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2670,Z6533,Z2670,Z2670⟩⟩,⟨⟨Z502,(R Z4175 u120 120),(R (R Z7471 u16 16) u80 80),Z502⟩,⟨(R u91 Z1388 91),Z5086,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2177 106),(R Z5809 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2979,Z6723,Z2979,Z2979⟩⟩,⟨⟨(R Z692 u16 16),Z4350,Z7715,(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),Z5220,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,Z6856,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1003,(R Z4614 u102 102),(R Z7842 u64 64),Z1003⟩,⟨Z1820,Z5420,Z1820,Z1820⟩,⟨Z2522,Z6350,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z308 8),Z4064,(R (R Z7405 u16 16) u80 80),(R u8 Z308 8)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4975 u120 120),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2007 103),Z5602,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2742,Z6564,Z2742,Z2742⟩⟩,⟨⟨Z545,Z4215,Z7490,Z545⟩,⟨(R u91 Z1409 91),(R Z5111 u120 120),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2205,Z5978,Z2205,Z2205⟩,⟨(R u60 Z3060 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4402,(R Z7740 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5258,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6136,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,Z6874,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7169 u64 64),(R u65 Z125 65)⟩,⟨Z1035,(R Z4715 u120 120),Z1035,Z1035⟩,⟨Z1836,Z5458,Z1836,Z1836⟩,⟨(R u113 Z2554 113),(R Z6400 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4107 u120 120),(R (R Z7436 u16 16) u80 80),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5015,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u103 Z2028 103),(R Z5643 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2785 u102 102),Z6608,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z573,Z4256,(R Z7560 u64 64),Z573⟩,⟨(R u91 Z1441 91),Z5151,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2232,Z6014,Z2232,Z2232⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z904,Z4448,(R Z7762 u64 64),Z904⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5299 u120 120),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2383 45),Z6184,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R (R Z6939 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7000 u64 64),(R u65 Z25 65)⟩,⟨Z946,(R Z4538 u120 120),(R Z7796 u64 64),Z946⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5341,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R (R Z6298 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z190 u72 72),Z3859,(R Z7271 u64 64),(R Z190 u72 72)⟩,⟨Z1128,(R Z4928 u102 102),Z1128,Z1128⟩,⟨Z1860,Z5511,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6496,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z4148,(R (R Z7459 u16 16) u80 80),Z486⟩,⟨Z1346,Z5067,Z1346,Z1346⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5757 u102 102) u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2893,(R Z6672 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z612 u80 80),Z4316,(R Z7629 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5202,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2270 106),Z6062,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6843,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z7068 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z991,(R Z4576 u120 120),(R Z7822 u64 64),Z991⟩,⟨(R Z1788 u39 39),Z5380,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2509 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3883,Z7354,(R u8 Z262 8)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨Z1936,(R Z5553 u102 102),Z1936,Z1936⟩,⟨(R Z2678 u124 124),Z6540,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z506,Z4184,(R (R Z7475 u16 16) u80 80),Z506⟩,⟨(R u91 Z1392 91),Z5092,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2181 106),(R Z5858 u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2994 u124 124),Z6739,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z696,(R Z4355 u120 120),Z7721,Z696⟩,⟨(R u29 Z1503 29),(R Z5226 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6096,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z6860,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z7129,(R u1 Z91 1)⟩,⟨(R u24 Z1007 24),Z4676,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1824,Z5426,Z1824,Z1824⟩,⟨(R u49 Z2526 49),Z6366,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4072,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z341 103)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z4982 u102 102),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u103 Z2011 103),(R Z5608 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2751,Z6574,Z2751,Z2751⟩⟩,⟨⟨(R u91 Z550 91),Z4231,Z7498,(R u91 Z550 91)⟩,⟨Z1413,(R Z5118 u102 102),Z1413,Z1413⟩,⟨Z2212,Z5990,Z2212,Z2212⟩,⟨(R u60 Z3067 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z776,(R Z4407 u120 120),Z7744,Z776⟩,⟨(R u93 Z1535 93),(R Z5264 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z6144,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R Z6880 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R (R Z7191 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1039,Z4906,Z1039,Z1039⟩,⟨Z1842,(R Z5464 u102 102),Z1842,Z1842⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4116,(R (R Z7441 u16 16) u80 80),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5023 u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2042,Z5711,Z2042,Z2042⟩,⟨(R u63 Z2802 63),Z6616,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z580,Z4270,Z7582,Z580⟩,⟨(R u91 Z1447 91),(R Z5159 u102 102),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨Z3196,Z6802,Z3196,Z3196⟩⟩,⟨⟨Z908,(R Z4453 u120 120),Z7770,Z908⟩,⟨(R u24 Z1611 24),(R Z5308 u120 120),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2395 45),Z6200,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R (R Z6944 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,Z7009,(R u65 Z29 65)⟩,⟨(R Z960 u27 27),Z4547,(R Z7802 u64 64),(R Z960 u27 27)⟩,⟨(R Z1733 u42 42),Z5347,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2475,(R (R Z6309 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z194,Z3866,(R Z7291 u64 64),Z194⟩,⟨Z1140,Z4935,Z1140,Z1140⟩,⟨Z1864,(R Z5517 u120 120),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6510,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4156 u102 102),(R (R Z7463 u16 16) u80 80),(R u106 Z492 106)⟩,⟨Z1352,Z5073,Z1352,Z1352⟩,⟨(R u106 Z2165 106),Z5777,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2928 113),(R Z6688 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4326,(R Z7696 u64 64),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),Z5208,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z6070,Z2277,Z2277⟩,⟨Z3318,(R Z6847 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R (R Z7073 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u24 Z995 24),(R Z4600 u102 102),Z7830,(R u24 Z995 24)⟩,⟨(R u103 Z1797 103),(R Z5388 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2513 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3934,(R Z7382 u64 64),Z290⟩,⟨Z1193,(R Z4962 u120 120),Z1193,Z1193⟩,⟨Z1945,Z5572,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z525,Z4196,(R (R Z7480 u16 16) u80 80),Z525⟩,⟨(R u91 Z1396 91),(R Z5098 u120 120),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u106 Z2185 106),Z5958,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4363,Z7730,(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z5233,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z6864,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7145,(R u1 Z101 1)⟩,⟨Z1018,Z4687,Z1018,Z1018⟩,⟨Z1828,Z5433,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z6380,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4083,(R (R Z7417 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4989,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u103 Z2019 103),Z5615,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2756,Z6584,Z2756,Z2756⟩⟩,⟨⟨Z556,Z4236,(R Z7521 u64 64),Z556⟩,⟨Z1427,Z5125,Z1427,Z1427⟩,⟨Z2220,Z5998,Z2220,Z2220⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4426,Z7748,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5272,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2339 45),Z6154,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3465,(R (R Z6902 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3810,(R (R Z7196 u16 16) u80 80),(R u8 Z158 8)⟩,⟨Z1065,Z4911,Z1065,Z1065⟩,⟨Z1848,Z5471,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4126,(R (R Z7445 u16 16) u80 80),(R u1 Z420 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5042,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u8 Z2046 8),(R Z5719 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2832 103),Z6632,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4277 u102 102),Z7590,(R Z587 u16 16)⟩,⟨Z1456,Z5178,Z1456,Z1456⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3205,Z6809,Z3205,Z3205⟩⟩,⟨⟨Z923,Z4463,(R Z7775 u64 64),Z923⟩,⟨(R Z1654 u88 88),Z5317,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2412 109),Z6210,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3555,Z6956,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6984,(R u1 Z18 1)⟩,⟨Z928,(R Z4519 u102 102),Z7780,Z928⟩,⟨Z1659,Z5325,Z1659,Z1659⟩,⟨(R Z2456 u64 64),(R (R Z6234 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3821,Z7209,Z175⟩,⟨(R u93 Z1083 93),Z4919,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z5494,Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z6432,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z4135,(R (R Z7451 u16 16) u80 80),Z459⟩,⟨Z1327,Z5057,Z1327,Z1327⟩,⟨(R Z2051 u39 39),(R Z5739 u120 120),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2846,(R Z6650 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z594,Z4292,Z7605,Z594⟩,⟨(R u29 Z1475 29),(R Z5188 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2252 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6817 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7015 u64 64),Z35⟩,⟨(R u91 Z970 91),Z4567,Z7809,(R u91 Z970 91)⟩,⟨(R u106 Z1753 106),Z5368,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2485 u80 80),(R (R Z6316 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R (R Z7300 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1146,(R Z4943 u102 102),Z1146,Z1146⟩,⟨Z1869,(R Z5538 u120 120),Z1869,Z1869⟩,⟨Z2647,Z6528,Z2647,Z2647⟩⟩,⟨⟨Z499,Z4171,(R (R Z7468 u16 16) u80 80),Z499⟩,⟨Z1357,Z5082,Z1357,Z1357⟩,⟨(R u106 Z2174 106),(R (R Z5803 u102 102) u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z2959 60),(R Z6708 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4346,(R Z7711 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5216,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2293 u124 124),Z6080,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3325,Z6852,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R (R Z7078 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u24 Z1000 24),(R (R Z4606 u102 102) u120 120),(R Z7836 u64 64),(R u24 Z1000 24)⟩,⟨Z1815,Z5410,Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4055,(R (R Z7402 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R Z1199 u88 88),(R Z4970 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,(R Z5582 u120 120),Z1950,Z1950⟩,⟨Z2731,Z6556,Z2731,Z2731⟩⟩,⟨⟨Z542,Z4204,(R (R Z7486 u16 16) u80 80),Z542⟩,⟨(R u91 Z1406 91),(R Z5106 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2197,(R (R Z5972 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z6759,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4384,Z7736,(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5242,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z6869,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7158,(R u65 Z116 65)⟩,⟨Z1029,Z4703,Z1029,Z1029⟩,⟨Z1833,Z5441,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6390,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4100,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u8 Z357 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5008 u120 120),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u103 Z2025 103),Z5638,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2782 u120 120),(R Z6600 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z567,Z4247,Z7547,Z567⟩,⟨(R u60 Z1433 60),(R Z5144 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4436 u102 102),Z7754,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5281 u102 102) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6173 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3493,(R (R Z6936 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6994,(R u65 Z22 65)⟩,⟨Z933,Z4534,(R Z7790 u64 64),Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5334,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6293 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3830,Z7254,Z187⟩,⟨(R u24 Z1108 24),Z4924,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z5501,Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,Z4145,(R (R Z7455 u16 16) u80 80),Z476⟩,⟨Z1336,Z5062,Z1336,Z1336⟩,⟨(R u45 Z2095 45),(R Z5748 u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u24 Z2853 24),Z6664,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z606,Z4306,Z7618,Z606⟩,⟨(R u93 Z1484 93),Z5197,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),Z6052,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6840,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7033 u64 64),(R u1 Z40 1)⟩,⟨Z985,(R Z4573 u120 120),Z7818,Z985⟩,⟨Z1773,Z5376,Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3880,(R (R Z7305 u16 16) u80 80),(R u8 Z249 8)⟩,⟨(R u24 Z1154 24),Z4950,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5546,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6534,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4176 u120 120),(R (R Z7472 u16 16) u80 80),(R u106 Z503 106)⟩,⟨(R u91 Z1389 91),Z5088,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2178 106),(R (R Z5812 u102 102) u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2989 106),Z6726,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z693 u16 16),Z4351,Z7716,(R Z693 u16 16)⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z6088,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R Z7094 u64 64),Z88⟩,⟨Z1004,(R Z4615 u102 102),(R Z7845 u64 64),Z1004⟩,⟨Z1821,Z5421,Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6352,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z4067,(R (R Z7406 u16 16) u80 80),Z314⟩,⟨(R u24 Z1205 24),Z4977,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2008 103),Z5603,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2748,(R Z6568 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u91 Z546 91),Z4216,Z7494,(R u91 Z546 91)⟩,⟨(R u91 Z1410 91),Z5113,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R u60 Z3061 60),Z6766,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4403,Z7741,(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5259 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6138,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z6875,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R (R Z7173 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),(R Z4716 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6406,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4108 u120 120),(R (R Z7437 u16 16) u80 80),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 Z1223 24),Z5016,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2029 103),Z5645,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6610,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z574,Z4258,(R Z7563 u64 64),Z574⟩,⟨(R u91 Z1442 91),Z5152,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨(R (R Z3181 u61 61) u64 64),Z6797,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z905,Z4450,(R Z7765 u64 64),Z905⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5301,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6192,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,(R (R Z6940 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7001,(R u65 Z26 65)⟩,⟨(R Z957 u27 27),(R Z4539 u120 120),Z7797,(R Z957 u27 27)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5342,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,(R (R Z6300 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z191,Z3860,(R Z7277 u64 64),Z191⟩,⟨Z1131,Z4931,Z1131,Z1131⟩,⟨Z1861,(R Z5512 u102 102),Z1861,Z1861⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z4151,(R (R (R Z7460 u16 16) u64 64) u80 80),Z488⟩,⟨Z1347,Z5068,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5759 u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u49 Z2895 49),Z6674,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z613 u80 80),Z4318,(R Z7631 u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1488 93),Z5203,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2272 106),Z6064,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6844,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R (R Z7069 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z992,Z4583,Z7823,Z992⟩,⟨Z1789,(R Z5384 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3885,(R Z7369 u64 64),(R u8 Z263 8)⟩,⟨Z1186,(R Z4957 u102 102),Z1186,Z1186⟩,⟨Z1937,(R Z5554 u102 102),Z1937,Z1937⟩,⟨(R (R Z2679 u120 120) u124 124),Z6541,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4192,(R (R Z7476 u16 16) u80 80),Z512⟩,⟨(R u91 Z1393 91),(R Z5093 u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2182 106),(R Z5864 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2999,Z6743,Z2999,Z2999⟩⟩,⟨⟨Z714,(R Z4356 u120 120),Z7724,Z714⟩,⟨(R u29 Z1504 29),Z5229,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R Z6098 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R Z7136 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1008 24),(R Z4679 u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1825,(R Z5427 u120 120),Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z6368,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4078,(R (R Z7412 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u24 Z1210 24),Z4985,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2013 103),Z5611,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2752,Z6576,Z2752,Z2752⟩⟩,⟨⟨Z551,Z4232,(R Z7500 u64 64),Z551⟩,⟨Z1424,Z5121,Z1424,Z1424⟩,⟨Z2214,Z5992,Z2214,Z2214⟩,⟨(R u60 Z3068 60),(R (R Z6780 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z830,(R Z4408 u120 120),Z7745,Z830⟩,⟨(R u93 Z1536 93),Z5266,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z6146,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R Z6882 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R (R Z7192 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1040 u88 88),Z4907,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1845,Z5467,Z1845,Z1845⟩,⟨Z2575,Z6414,Z2575,Z2575⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4122,(R (R Z7442 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1286 93),(R Z5024 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),Z5712,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z2805 63),Z6620,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z581,Z4272,(R Z7587 u64 64),Z581⟩,⟨Z1450,(R Z5160 u102 102),Z1450,Z1450⟩,⟨Z2239,Z6024,Z2239,Z2239⟩,⟨Z3198,Z6803,Z3198,Z3198⟩⟩,⟨⟨Z920,(R Z4454 u120 120),Z7771,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),Z5313,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6202,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,Z7010,(R u65 Z30 65)⟩,⟨(R Z962 u27 27),Z4548,Z7803,(R Z962 u27 27)⟩,⟨(R Z1734 u42 42),(R Z5348 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2478,(R (R Z6310 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R (R Z7296 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z4938,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1865,Z5532,Z1865,Z1865⟩,⟨(R u113 Z2617 113),Z6512,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4166,(R (R Z7464 u16 16) u80 80),(R u106 Z495 106)⟩,⟨Z1353,Z5074,Z1353,Z1353⟩,⟨(R u106 Z2166 106),(R Z5779 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4327,Z7697,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5209,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2279 106),Z6072,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R (R Z7074 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u24 Z996 24),(R Z4602 u102 102),(R Z7831 u64 64),(R u24 Z996 24)⟩,⟨Z1800,Z5403,Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3938 u102 102),(R Z7387 u64 64),(R Z294 u72 72)⟩,⟨(R Z1195 u88 88),Z4964,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,(R Z5573 u120 120),Z1946,Z1946⟩,⟨(R u49 Z2694 49),Z6548,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z530,Z4198,(R (R Z7481 u16 16) u80 80),Z530⟩,⟨(R u91 Z1400 91),Z5100,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u106 Z2186 106),Z5960,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3011 63),Z6750,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4364,(R Z7731 u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),Z5236,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,Z6865,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7147,(R u1 Z102 1)⟩,⟨Z1019,Z4688,Z1019,Z1019⟩,⟨Z1829,(R Z5434 u102 102),Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4084,(R (R Z7418 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R u24 Z1214 24),Z5002,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2021 103),(R Z5619 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2757,Z6586,Z2757,Z2757⟩⟩,⟨⟨(R u91 Z557 91),(R Z4238 u120 120),(R Z7530 u64 64),(R u91 Z557 91)⟩,⟨(R u60 Z1428 60),Z5138,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2221,Z6000,Z2221,Z2221⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6785 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4427,Z7749,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5273 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6156,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3467,Z6907,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3811,(R (R Z7197 u16 16) u80 80),(R u8 Z159 8)⟩,⟨(R u93 Z1070 93),(R Z4912 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,(R Z5475 u102 102),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6424,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4128,(R (R Z7446 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1307,(R Z5043 u120 120),Z1307,Z1307⟩,⟨Z2047,(R Z5720 u102 102),Z2047,Z2047⟩,⟨(R (R Z2835 u120 120) u127 127),Z6636,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4278 u102 102),(R Z7596 u64 64),(R Z588 u16 16)⟩,⟨(R Z1465 u124 124),(R Z5179 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2248 60),Z6034,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3207,Z6810,Z3207,Z3207⟩⟩,⟨⟨Z924,Z4464,Z7776,Z924⟩,⟨(R Z1655 u80 80),(R Z5318 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6212,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3559,(R Z6958 u64 64),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z6985,(R u65 Z19 65)⟩,⟨Z930,(R Z4520 u102 102),(R Z7781 u64 64),Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5329,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6244,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3823,Z7221,Z176⟩,⟨Z1095,Z4921,Z1095,Z1095⟩,⟨Z1854,(R Z5495 u120 120),Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6434,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z460,Z4136,(R (R (R Z7452 u16 16) u64 64) u80 80),Z460⟩,⟨Z1330,Z5058,Z1330,Z1330⟩,⟨(R u103 Z2061 103),Z5741,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u24 Z2847 24),Z6654,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z599,Z4295,Z7607,Z599⟩,⟨(R u29 Z1477 29),Z5193,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2259 60),Z6046,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6831,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7016,(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4568,(R Z7811 u64 64),(R u91 Z971 91)⟩,⟨(R u106 Z1758 106),(R Z5369 u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2486 u80 80),(R (R Z6317 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R (R Z7301 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z4946,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1870,Z5540,Z1870,Z1870⟩,⟨(R u60 Z2648 60),(R Z6530 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4172,(R (R Z7469 u16 16) u80 80),(R u106 Z500 106)⟩,⟨Z1358,Z5083,Z1358,Z1358⟩,⟨(R u106 Z2175 106),(R Z5805 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2964,(R Z6712 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,Z7712,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5217,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z6082,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,Z6853,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R (R Z7079 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),(R (R Z4607 u102 102) u120 120),Z7840,(R u24 Z1001 24)⟩,⟨Z1818,(R Z5413 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4056,(R (R Z7403 u16 16) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨Z1200,Z4973,Z1200,Z1200⟩,⟨(R u103 Z2004 103),Z5598,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨Z543,Z4211,(R (R (R Z7487 u16 16) u64 64) u80 80),Z543⟩,⟨(R u91 Z1407 91),Z5109,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z6760,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4388 u102 102),Z7737,(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5243 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,Z6872,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7162 u64 64),(R u65 Z117 65)⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨Z1834,Z5454,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6392,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4103,(R (R Z7434 u16 16) u80 80),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1219 24),Z5010,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 Z2026 103),(R Z5639 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6602,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z568,Z4248,Z7552,Z568⟩,⟨(R Z1434 u27 27),Z5146,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨Z3158,(R (R Z6790 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4446,Z7757,Z883⟩,⟨(R u93 Z1581 93),(R Z5283 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3495,(R (R Z6937 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6995,(R u65 Z23 65)⟩,⟨Z934,Z4535,(R Z7793 u64 64),Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5335,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u72 72),Z3854,(R Z7264 u64 64),(R Z188 u72 72)⟩,⟨(R u24 Z1111 24),Z4926,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,(R Z5504 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z6448 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z480,Z4146,(R (R Z7456 u16 16) u80 80),Z480⟩,⟨Z1344,Z5063,Z1344,Z1344⟩,⟨(R Z2107 u42 42),(R Z5755 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u24 Z2856 24),Z6668,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z607,Z4308,(R Z7622 u64 64),Z607⟩,⟨(R u93 Z1485 93),Z5198,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2264 u42 42),Z6058,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6841,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R (R Z7038 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z989,(R Z4574 u120 120),Z7820,Z989⟩,⟨(R Z1786 u39 39),Z5377,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2507 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3881,(R (R (R Z7306 u16 16) u64 64) u80 80),Z256⟩,⟨(R u24 Z1155 24),Z4952,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5547 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6536,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4182,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u106 Z504 106)⟩,⟨(R u91 Z1390 91),Z5089,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2179 106),(R Z5853 u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2990,Z6731,Z2990,Z2990⟩⟩,⟨⟨(R Z694 u16 16),Z4352,(R Z7717 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6090,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,Z6858,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7106 u64 64),(R u1 Z89 1)⟩,⟨Z1005,(R Z4616 u102 102),(R Z7847 u64 64),Z1005⟩,⟨Z1822,(R Z5422 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z4068,(R (R Z7408 u16 16) u80 80),Z317⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4980,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u103 Z2009 103),(R Z5604 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2749,Z6570,Z2749,Z2749⟩⟩,⟨⟨Z547,(R Z4219 u102 102),Z7495,Z547⟩,⟨(R u91 Z1411 91),Z5116,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨(R u60 Z3062 60),Z6770,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4404,Z7742,(R Z773 u80 80)⟩,⟨(R u93 Z1533 93),Z5262,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨Z3456,(R Z6877 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7187 u64 64),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z4904,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,(R Z5460 u120 120),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z6408,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4114,(R (R Z7438 u16 16) u80 80),(R u8 Z366 8)⟩,⟨Z1254,(R Z5017 u120 120),Z1254,Z1254⟩,⟨Z2030,(R Z5648 u120 120),Z2030,Z2030⟩,⟨Z2787,Z6612,Z2787,Z2787⟩⟩,⟨⟨Z575,Z4262,(R Z7565 u64 64),Z575⟩,⟨(R u91 Z1444 91),(R Z5153 u120 120),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R (R Z3182 u61 61) u64 64),Z6799,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z906,Z4451,(R Z7767 u64 64),Z906⟩,⟨(R u93 Z1593 93),(R Z5303 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),Z6196,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,(R (R Z6941 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7002,(R u65 Z27 65)⟩,⟨(R Z958 u27 27),Z4545,Z7798,(R Z958 u27 27)⟩,⟨Z1712,(R Z5343 u102 102),Z1712,Z1712⟩,⟨Z2472,(R (R Z6306 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z192 u72 72),Z3861,Z7278,(R Z192 u72 72)⟩,⟨Z1138,Z4932,Z1138,Z1138⟩,⟨Z1862,Z5515,Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6504,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4152,(R (R Z7461 u16 16) u80 80),(R u106 Z489 106)⟩,⟨Z1348,(R Z5069 u120 120),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z6676,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z614 u80 80),Z4319,Z7689,(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5204 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z6066,Z2273,Z2273⟩,⟨(R (R Z3316 u120 120) u124 124),Z6845,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R Z7071 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z993,Z4584,Z7824,Z993⟩,⟨(R Z1791 u39 39),(R Z5385 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3886,Z7372,Z267⟩,⟨Z1187,Z4960,Z1187,Z1187⟩,⟨Z1940,(R (R Z5555 u102 102) u120 120),Z1940,Z1940⟩,⟨(R (R Z2680 u120 120) u124 124),Z6542,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z519,Z4194,(R (R Z7477 u16 16) u80 80),Z519⟩,⟨(R u91 Z1394 91),Z5096,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u106 Z2183 106),Z5954,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6745,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4361,(R Z7726 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5230,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6102,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R Z6862 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,Z7138,(R u1 Z99 1)⟩,⟨Z1009,(R Z4680 u120 120),Z1009,Z1009⟩,⟨Z1826,Z5429,Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z6374,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z4079,(R (R Z7415 u16 16) u80 80),Z343⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4986,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u103 Z2015 103),Z5612,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2754,Z6580,Z2754,Z2754⟩⟩,⟨⟨(R u91 Z554 91),Z4234,Z7516,(R u91 Z554 91)⟩,⟨Z1425,Z5122,Z1425,Z1425⟩,⟨Z2215,Z5994,Z2215,Z2215⟩,⟨(R u60 Z3072 60),(R (R Z6782 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4414,Z7746,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5268 u102 102),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R Z6883 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R (R Z7194 u16 16) u80 80),Z141⟩,⟨(R Z1041 u88 88),Z4908,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1846,Z5468,Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6416,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4123,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R (R Z5025 u102 102) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R Z5713 u120 120),Z2044,Z2044⟩,⟨(R Z2810 u39 39),Z6624,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z585,Z4273,Z7588,Z585⟩,⟨Z1451,(R (R Z5161 u102 102) u120 120),Z1451,Z1451⟩,⟨Z2240,(R Z6026 u64 64),Z2240,Z2240⟩,⟨Z3199,(R Z6805 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z921,(R Z4456 u120 120),Z7772,Z921⟩,⟨Z1645,Z5314,Z1645,Z1645⟩,⟨(R u109 Z2409 109),Z6204,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3521,Z6948,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,Z7011,(R u65 Z31 65)⟩,⟨(R u91 Z967 91),(R Z4553 u102 102),Z7806,(R u91 Z967 91)⟩,⟨Z1735,Z5363,Z1735,Z1735⟩,⟨Z2482,(R (R Z6312 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R (R Z7297 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),Z4939,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1866,(R Z5533 u102 102),Z1866,Z1866⟩,⟨Z2628,Z6516,Z2628,Z2628⟩⟩,⟨⟨Z496,Z4167,(R (R Z7465 u16 16) u80 80),Z496⟩,⟨Z1354,Z5075,Z1354,Z1354⟩,⟨(R u106 Z2170 106),Z5781,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4332,(R Z7704 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5211,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2281 106),Z6074,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3320,Z6849,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R (R Z7075 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z997,(R Z4603 u102 102),(R Z7832 u64 64),Z997⟩,⟨(R u103 Z1808 103),(R Z5404 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2515 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4050,(R (R Z7398 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1196 u88 88),Z4966,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z5575,Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z6550,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z536 u27 27),Z4200,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z536 u27 27)⟩,⟨(R u91 Z1401 91),Z5102,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u106 Z2187 106),Z5962,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u91 Z3041 91),Z6751,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z722,Z4370,Z7733,Z722⟩,⟨(R u29 Z1509 29),Z5237,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,Z6866,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7151 u64 64),(R u1 Z103 1)⟩,⟨Z1023,(R Z4694 u120 120),Z1023,Z1023⟩,⟨Z1830,Z5437,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6384,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4087 u102 102),(R (R Z7419 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5003 u102 102),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u103 Z2022 103),(R Z5620 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2769,Z6588,Z2769,Z2769⟩⟩,⟨⟨(R u91 Z558 91),(R Z4239 u120 120),Z7532,(R u91 Z558 91)⟩,⟨(R u60 Z1429 60),(R Z5139 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2223,Z6002,Z2223,Z2223⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6786 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4428,Z7750,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5275,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6160,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R Z6932 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3813,(R (R Z7199 u16 16) u80 80),(R u8 Z160 8)⟩,⟨(R u93 Z1076 93),Z4915,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z5476 u102 102),Z1850,Z1850⟩,⟨(R u49 Z2586 49),Z6426,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R (R Z7447 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1321,Z5045,Z1321,Z1321⟩,⟨(R u8 Z2048 8),(R (R Z5721 u102 102) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2841,Z6640,Z2841,Z2841⟩⟩,⟨⟨(R Z590 u16 16),(R Z4280 u102 102),Z7597,(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),Z5181,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,Z6036,Z2249,Z2249⟩,⟨Z3208,Z6811,Z3208,Z3208⟩⟩,⟨⟨Z925,Z4515,Z7777,Z925⟩,⟨(R (R Z1656 u80 80) u88 88),Z5321,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),Z6216,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,Z6963,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6987,(R u65 Z20 65)⟩,⟨Z931,Z4531,Z7782,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5330,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6254,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z181,Z3824,Z7244,Z181⟩,⟨(R u24 Z1098 24),Z4922,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1855,Z5497,Z1855,Z1855⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z4138,(R (R Z7453 u16 16) u80 80),Z465⟩,⟨Z1333,Z5059,Z1333,Z1333⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5743 u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u24 Z2850 24),Z6656,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z600,Z4296,(R Z7611 u64 64),Z600⟩,⟨(R u29 Z1478 29),Z5194,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2260,Z6048,Z2260,Z2260⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6838 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7017,(R u1 Z38 1)⟩,⟨(R u91 Z979 91),Z4571,(R Z7816 u64 64),(R u91 Z979 91)⟩,⟨(R Z1761 u102 102),Z5371,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2487 u80 80),(R (R Z6318 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z244,Z3878,(R (R Z7302 u16 16) u80 80),Z244⟩,⟨Z1148,Z4947,Z1148,Z1148⟩,⟨Z1871,(R Z5542 u102 102),Z1871,Z1871⟩,⟨Z2651,(R Z6532 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u106 Z501 106),(R Z4174 u120 120),(R (R Z7470 u16 16) u80 80),(R u106 Z501 106)⟩,⟨Z1359,(R Z5084 u120 120),Z1359,Z1359⟩,⟨(R u106 Z2176 106),(R (R Z5807 u102 102) u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2978 106),(R (R Z6716 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z671,Z4348,Z7713,Z671⟩,⟨(R u93 Z1498 93),(R Z5218 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),Z6084,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R Z6855 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R (R Z7080 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u24 Z1002 24),(R (R Z4608 u102 102) u120 120),(R Z7841 u64 64),(R u24 Z1002 24)⟩,⟨Z1819,Z5418,Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z4062,(R (R Z7404 u16 16) u80 80),Z300⟩,⟨(R u24 Z1203 24),Z4974,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2006 103),(R Z5599 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2736,Z6562,Z2736,Z2736⟩⟩,⟨⟨(R u91 Z544 91),Z4212,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u91 Z544 91)⟩,⟨(R u91 Z1408 91),Z5110,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2199,Z5976,Z2199,Z2199⟩,⟨(R u60 Z3056 60),(R Z6763 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z750,Z4400,Z7738,Z750⟩,⟨(R u93 Z1530 93),Z5245,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2325 109),Z6134,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R Z6873 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7166 u64 64),(R u65 Z118 65)⟩,⟨Z1031,(R Z4714 u120 120),Z1031,Z1031⟩,⟨Z1835,(R Z5455 u102 102),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6396,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4104,(R (R Z7435 u16 16) u80 80),(R u8 Z360 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5012 u102 102),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u103 Z2027 103),Z5641,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6604,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z569,Z4254,(R Z7556 u64 64),Z569⟩,⟨(R u91 Z1440 91),(R Z5148 u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2231,Z6012,Z2231,Z2231⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z894,Z4447,(R Z7758 u64 64),Z894⟩,⟨(R u93 Z1582 93),Z5298,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z6178,Z2382,Z2382⟩,⟨Z3496,(R (R Z6938 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z6998,(R u65 Z24 65)⟩,⟨Z936,Z4536,(R Z7795 u64 64),Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5336 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,(R (R Z6296 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z189 u72 72),Z3858,Z7267,(R Z189 u72 72)⟩,⟨Z1114,Z4927,Z1114,Z1114⟩,⟨Z1859,Z5510,Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6494,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4147,(R (R Z7458 u16 16) u80 80),(R Z483 u42 42)⟩,⟨Z1345,(R Z5064 u102 102),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5756 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u24 Z2859 24),(R Z6670 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z611,Z4314,(R Z7626 u64 64),Z611⟩,⟨(R u93 Z1486 93),(R Z5199 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2269 106),Z6060,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6842,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R Z7052 u64 64),(R u1 Z42 1)⟩,⟨(R u24 Z990 24),(R Z4575 u120 120),Z7821,(R u24 Z990 24)⟩,⟨(R Z1787 u39 39),(R Z5378 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3882,Z7323,(R u8 Z261 8)⟩,⟨(R u24 Z1158 24),Z4953,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1934,Z5549,Z1934,Z1934⟩,⟨(R Z2677 u120 120),Z6538,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4183,(R (R Z7474 u16 16) u80 80),(R u106 Z505 106)⟩,⟨(R u91 Z1391 91),Z5091,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2180 106),Z5855,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2991 106),(R (R Z6733 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4354 u120 120),Z7720,(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z5225,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z6859,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z7127 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1006 24),Z4675,(R Z7852 u64 64),(R u24 Z1006 24)⟩,⟨Z1823,Z5425,Z1823,Z1823⟩,⟨(R u49 Z2525 49),Z6364,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z4070,(R (R Z7409 u16 16) u80 80),Z340⟩,⟨(R u24 Z1208 24),Z4981,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2010 103),Z5606,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2750,Z6572,Z2750,Z2750⟩⟩,⟨⟨(R u91 Z548 91),(R Z4220 u102 102),Z7496,(R u91 Z548 91)⟩,⟨(R u91 Z1412 91),Z5117,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2211,Z5988,Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R Z6778 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4406 u120 120),Z7743,(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5263,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z6142,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z6878,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7188 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),Z4905,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1840,Z5462,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6410,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4115,(R (R Z7439 u16 16) u80 80),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1278 u27 27),Z5019,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2041,(R Z5708 u102 102),Z2041,Z2041⟩,⟨(R u63 Z2796 63),Z6614,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z579,Z4264,Z7580,Z579⟩,⟨(R u91 Z1445 91),Z5155,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2237,Z6020,Z2237,Z2237⟩,⟨Z3195,Z6801,Z3195,Z3195⟩⟩,⟨⟨Z907,Z4452,Z7769,Z907⟩,⟨Z1606,Z5305,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6198,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3503,(R (R Z6943 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7003,(R u65 Z28 65)⟩,⟨Z959,Z4546,Z7799,Z959⟩,⟨Z1725,Z5346,Z1725,Z1725⟩,⟨Z2473,(R (R Z6308 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z193 u72 72),Z3863,(R Z7282 u64 64),(R Z193 u72 72)⟩,⟨Z1139,(R Z4933 u120 120),Z1139,Z1139⟩,⟨Z1863,Z5516,Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z6508,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,(R Z4155 u102 102),(R (R Z7462 u16 16) u80 80),Z491⟩,⟨Z1349,Z5071,Z1349,Z1349⟩,⟨(R u106 Z2164 106),(R Z5775 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4320,Z7693,(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z5206,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z6068,Z2275,Z2275⟩,⟨Z3317,Z6846,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R Z7072 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u24 Z994 24),(R Z4599 u102 102),(R Z7826 u64 64),(R u24 Z994 24)⟩,⟨(R u103 Z1796 103),(R (R Z5386 u102 102) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3923,(R Z7376 u64 64),Z281⟩,⟨Z1192,Z4961,Z1192,Z1192⟩,⟨Z1943,(R Z5557 u102 102),Z1943,Z1943⟩,⟨Z2681,Z6544,Z2681,Z2681⟩⟩,⟨⟨Z521,Z4195,(R (R (R Z7478 u16 16) u64 64) u80 80),Z521⟩,⟨(R u91 Z1395 91),Z5097,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u106 Z2184 106),Z5956,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6747 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4362,(R Z7729 u64 64),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5231 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z6863,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R Z7144 u64 64),(R u1 Z100 1)⟩,⟨Z1017,Z4686,Z1017,Z1017⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z6378,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4080,(R (R Z7416 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R u24 Z1212 24),(R Z4987 u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2016 103),(R Z5613 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2755,Z6582,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z555 91),Z4235,Z7517,(R u91 Z555 91)⟩,⟨(R u60 Z1426 60),(R Z5123 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,Z5996,Z2217,Z2217⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R Z7747 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5271,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6150,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,(R (R Z6886 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z149,Z3800,(R (R Z7195 u16 16) u80 80),Z149⟩,⟨(R u29 Z1044 29),Z4910,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R Z5469 u120 120),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6418,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4124,(R (R Z7444 u16 16) u80 80),(R u1 Z415 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5027 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u8 Z2045 8),Z5715,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2829 103),(R Z6628 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z586 u16 16),Z4276,Z7589,(R Z586 u16 16)⟩,⟨Z1453,(R Z5163 u102 102),Z1453,Z1453⟩,⟨Z2241,(R Z6028 u64 64),Z2241,Z2241⟩,⟨Z3202,Z6808,Z3202,Z3202⟩⟩,⟨⟨Z922,Z4462,Z7773,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),Z5316,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6208,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3547,Z6952,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,Z7012,(R u65 Z32 65)⟩,⟨Z968,(R Z4555 u102 102),(R Z7807 u64 64),Z968⟩,⟨(R Z1736 u42 42),(R Z5364 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2483 u80 80),(R (R Z6313 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R (R Z7298 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z4941,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1867,Z5536,Z1867,Z1867⟩,⟨(R u60 Z2645 60),Z6520,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z497,Z4168,(R (R Z7466 u16 16) u80 80),Z497⟩,⟨Z1355,Z5078,Z1355,Z1355⟩,⟨(R u106 Z2171 106),(R Z5784 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2946,(R Z6700 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4334 u102 102),Z7705,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5212,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2283 106),Z6076,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3321,Z6850,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R (R Z7076 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z998,(R Z4604 u102 102),Z7833,Z998⟩,⟨(R u103 Z1809 103),Z5406,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2516 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4051,(R (R Z7400 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1197 u88 88),Z4968,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,(R Z5577 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z539,Z4202,(R (R Z7484 u16 16) u80 80),Z539⟩,⟨(R u91 Z1402 91),Z5104,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u106 Z2188 106),Z5966,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u91 Z3045 91),Z6755,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z724,Z4372,Z7734,Z724⟩,⟨(R u29 Z1510 29),(R Z5238 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,Z6867,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7153,(R u1 Z104 1)⟩,⟨Z1024,(R Z4695 u120 120),Z1024,Z1024⟩,⟨Z1831,Z5438,Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4088 u102 102),(R (R Z7420 u16 16) u80 80),(R u8 Z354 8)⟩,⟨(R u24 Z1216 24),Z5006,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2023 103),(R (R Z5621 u102 102) u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨Z560,(R Z4240 u120 120),Z7536,Z560⟩,⟨(R u60 Z1431 60),Z5142,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2224,Z6004,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4432,Z7751,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5279 u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2359 109),Z6164,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R (R Z6933 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3816,(R (R Z7200 u16 16) u80 80),Z161⟩,⟨(R u93 Z1077 93),Z4916,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z5477 u102 102) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4132,(R (R Z7448 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1322,(R Z5047 u120 120),Z1322,Z1322⟩,⟨(R u8 Z2049 8),(R Z5723 u102 102),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2843,Z6644,Z2843,Z2843⟩⟩,⟨⟨(R Z591 u16 16),Z4290,Z7598,(R Z591 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5183 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2250 60),Z6038,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3209,Z6813,Z3209,Z3209⟩⟩,⟨⟨Z926,Z4516,Z7778,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),Z5322,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6228,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3566,(R Z6970 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38779 ok38779)
