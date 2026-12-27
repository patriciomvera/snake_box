import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s18128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379472340983537303592) (lf 57349) (lf 57349)) (node (lf 1974441) (lf 1900648) (lf 1974441) (lf 1974441)) (lf 16040911015) (lf 3514795)) (node (node (lf 9740205152083120300036) (lf 9150666019036560490540) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 4094074925) (lf 62129856913489) (lf 94560953065502)) (node (node (lf 30238650327059) (lf 6124994647185017716744) (lf 30238650327059) (lf 30238650327059)) (lf 120960239304844) (lf 1117028513516142774) (lf 117653515780112)) (node (node (lf 8486285992611741450374) (lf 7305649325995941199894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1024093) (lf 3178789) (lf 136347495694352))) (node (node (node (lf 1597579) (lf 954855486422417448) (lf 1597579) (lf 1597579)) (lf 29140480991253) (lf 136905372803301) (lf 3457393)) (node (node (lf 1140957189) (lf 7896107279136445759534) (lf 1140957189) (lf 1140957189)) (lf 11953940565910645915652) (lf 1108019665060905138) (lf 810742494416699427)) (node (node (lf 1220745) (lf 6051207673089068548108) (lf 1220745) (lf 1220745)) (lf 62127843385361) (lf 16980541676) (lf 810742494416699408)) (node (node (lf 11342749833) (lf 127553416003606) (lf 11342749833) (lf 11342749833)) (lf 193520556802128) (lf 3457325) (lf 900814488306286622))) (node (node (node (lf 10000375941) (lf 8855220876281263800364) (lf 10000375941) (lf 10000375941)) (lf 134152566636692) (lf 68727060930667) (lf 3473789)) (node (node (lf 11745222795) (lf 819754094670823476) (lf 11745222795) (lf 11745222795)) (lf 1646665) (lf 134706483601589) (lf 963865983540641827)) (node (node (lf 1368227) (lf 7674521152677973508110) (lf 1368227) (lf 1368227)) (lf 12544308438262509879316) (lf 3416479) (lf 1135002771930857488)) (node (node (lf 11068316684945203691532) (lf 129753378816036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 7315726437) (lf 3506491) (lf 900818886352863262))) (node (node (node (lf 4765048839) (lf 7896107278036934131756) (lf 4765048839) (lf 4765048839)) (lf 135252212596902) (lf 9298240007368016167084) (lf 100059182293008)) (node (node (lf 1220629) (lf 1135017065582428232) (lf 1220629) (lf 1220629)) (lf 128106595147913) (lf 8121147479) (lf 117660831187030)) (node (node (lf 8412526040113757855906) (lf 9076689875064563744782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1108003719927611542) (lf 3277077) (lf 954873077803057168)) (node (node (lf 1360147563759878158) (lf 1605700) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 15369543845) (lf 3342667) (lf 116554675683358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150359772062875484200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691405331) (lf 130857453863016) (lf 3691405331) (lf 3691405331)) (lf 1908841) (lf 3260771)) (node (node (lf 900812293645844612) (lf 7822230230848925761582) (lf 900812293645844612) (lf 900812293645844612)) (lf 8389107757) (lf 16175194349) (lf 6442999838)) (node (node (lf 47832447049751) (lf 91268592222216) (lf 47832447049751) (lf 47832447049751)) (lf 14027382927) (lf 8121131113) (lf 138546786844688)) (node (node (lf 2751782949) (lf 7305658333195195957270) (lf 2751782949) (lf 2751782949)) (lf 1826911) (lf 3211559) (lf 1135043453861691408))) (node (node (node (lf 872488965) (lf 9298122875837170237480) (lf 872488965) (lf 872488965)) (lf 7852171301) (lf 136905372803241) (lf 3211639)) (node (node (lf 11610988683) (lf 8855392014166615818286) (lf 11610988683) (lf 11610988683)) (lf 14295801989) (lf 68727597867093) (lf 94564442800163)) (node (node (lf 156136825651220) (lf 8781388846397831544844) (lf 156136825651220) (lf 156136825651220)) (lf 1974481) (lf 210014640652382) (lf 94564442800144)) (node (node (lf 1400875) (lf 91270471270436) (lf 1400875) (lf 1400875)) (lf 1925349) (lf 3457327) (lf 1080958476085461022))) (node (node (node (lf 13221798021) (lf 7822230229749414133804) (lf 13221798021) (lf 13221798021)) (lf 3691307031) (lf 13429734148749317144620) (lf 3383707)) (node (node (lf 44531361898509) (lf 8855401024664405458996) (lf 44531361898509) (lf 44531361898509)) (lf 57729796874311) (lf 136905641205941) (lf 107214061436974)) (node (node (lf 29140078370853) (lf 90169483231246) (lf 29140078370853) (lf 29140078370853)) (lf 1098995421161226388) (lf 3383707) (lf 963869282075574288)) (node (node (lf 11068532865973856010252) (lf 114360350015526) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 7315693637) (lf 3178821) (lf 1116991671687872542))) (node (node (node (lf 13355786375) (lf 9298059827641410191404) (lf 13355786375) (lf 13355786375)) (lf 3691421737) (lf 7584210991) (lf 117653515821072)) (node (node (lf 5704425477) (lf 1080981565830070358) (lf 5704425477) (lf 5704425477)) (lf 1044949476249747652) (lf 7986798679) (lf 138549404860512)) (node (node (lf 1368103) (lf 127552879132686) (lf 1368103) (lf 1368103)) (lf 778323) (lf 3375389) (lf 1117002666804314128)) (node (node (lf 11745419407) (lf 127556637229126) (lf 11745419407) (lf 11745419407)) (lf 7047274535) (lf 3359063) (lf 117654187327518)))) (node (node (node (node (lf 1335429) (lf 9150368779262130241576) (lf 1335429) (lf 1335429)) (lf 12148170899) (lf 108807751488355205487820872) (lf 3211625)) (node (node (lf 5033287691) (lf 9297969756748374245422) (lf 5033287691) (lf 5033287691)) (lf 581699) (lf 16175177937) (lf 878296496611885096)) (node (node (lf 14429642899) (lf 108860778528776) (lf 14429642899) (lf 14429642899)) (lf 130856783577286) (lf 16712122612) (lf 900812289282998288)) (node (node (lf 2751766537) (lf 7674737329858134196246) (lf 2751766537) (lf 2751766537)) (lf 778327) (lf 3375401) (lf 954855485616750622))) (node (node (node (lf 2483134469) (lf 9150666016837537234984) (lf 2483134469) (lf 2483134469)) (lf 99517816152213) (lf 9150666052578913616040) (lf 3424633)) (node (node (lf 17043571204107) (lf 9150548926545760272430) (lf 17043571204107) (lf 17043571204107)) (lf 12027664485213765386246) (lf 68727329300533) (lf 1080971124496269356)) (node (node (lf 157236471259158) (lf 107761535320076) (lf 157236471259158) (lf 157236471259158)) (lf 5839167571) (lf 210014640652382) (lf 810743593928343568)) (node (node (lf 11611234443) (lf 114360215797796) (lf 11611234443) (lf 11611234443)) (lf 1990887) (lf 3424565) (lf 819750793317302302))) (node (node (node (lf 1543577607) (lf 9150395803058917769260) (lf 1543577607) (lf 1543577607)) (lf 65424633258023) (lf 15906726061) (lf 3506559)) (node (node (lf 1225023080250851336) (lf 954863183003811894) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 44535120437257) (lf 139104664330421) (lf 954870335466537012)) (node (node (lf 88255274378863047984037892) (lf 8560036925811680657422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 65426780905495) (lf 3244301) (lf 1135006070465789968)) (node (node (lf 15906218149) (lf 127554489745446) (lf 15906218149) (lf 15906218149)) (lf 15906709733) (lf 3162439) (lf 1080963973643681822))) (node (node (node (lf 13355901063) (lf 9298113870836938735660) (lf 13355901063) (lf 13355901063)) (lf 171531867439156) (lf 16175194347) (lf 13087014928)) (node (node (lf 14295408787) (lf 9298239994716249522262) (lf 14295408787) (lf 14295408787)) (lf 1486246156182241290) (lf 136905775538391) (lf 1135039060579942512)) (node (node (lf 88859811120685952352403462) (lf 107762072190996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1827027) (lf 3490077) (lf 1080980466318344208)) (node (node (lf 131403384938639) (lf 127556637229126) (lf 131403384938639) (lf 131403384938639)) (lf 7986798631) (lf 3391835) (lf 131948912312350)))) (node (node (node (node (lf 1335431) (lf 819747497601056808) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 108807751488355205487591464) (lf 3309935)) (node (node (lf 93468018966667) (lf 819750796135940142) (lf 93468018966667) (lf 93468018966667)) (lf 1630403) (lf 13651122103080490516530) (lf 107213658783784)) (node (node (lf 118209782145171) (lf 127552476479496) (lf 118209782145171) (lf 118209782145171)) (lf 130856783495310) (lf 2072701) (lf 1080956277062172688)) (node (node (lf 11342766245) (lf 9076689879462610255894) (lf 11342766245) (lf 11342766245)) (lf 1585320401457348688) (lf 3326251) (lf 1134999473395925022))) (node (node (node (lf 4630814725) (lf 7379481350381815316524) (lf 4630814725) (lf 4630814725)) (lf 99517749035156) (lf 7449960523) (lf 3375485)) (node (node (lf 25840603766799) (lf 1135002771931267118) (lf 25840603766799) (lf 25840603766799)) (lf 15503794375) (lf 136905641320661) (lf 1135014320024813612)) (node (node (lf 319523) (lf 1146892) (lf 319523) (lf 319523)) (lf 14430134419) (lf 3227907) (lf 963865983540641808)) (node (node (lf 8633859947400709554314) (lf 134151425392676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1925315) (lf 3309881) (lf 95663954444318))) (node (node (node (lf 2617368583) (lf 819749696624312364) (lf 2617368583) (lf 2617368583)) (lf 100617327796375) (lf 16175177901) (lf 94560953065488)) (node (node (lf 3422740499) (lf 1135007169977778230) (lf 3422740499) (lf 3422740499)) (lf 12101532530700077006856) (lf 9298262528114529304756) (lf 109964249792584)) (node (node (lf 125906229469349) (lf 107761669537806) (lf 125906229469349) (lf 125906229469349)) (lf 135804116066455) (lf 3440913) (lf 100062001020944)) (node (node (lf 61026049810447) (lf 127556503011396) (lf 61026049810447) (lf 61026049810447)) (lf 16443613413) (lf 3342663) (lf 1080973869248479262))) (node (node (node (lf 40133315338247) (lf 9298122878036193493036) (lf 40133315338247) (lf 40133315338247)) (lf 417835) (lf 1080995317913796782) (lf 136352529055760)) (node (node (lf 14295670933) (lf 76974940848136) (lf 14295670933) (lf 14295670933)) (lf 14832771213) (lf 136905775308983) (lf 98959536406544)) (node (node (lf 127005875364007) (lf 1212436) (lf 127005875364007) (lf 127005875364007)) (lf 8389402717) (lf 3440927) (lf 1080981565829988368)) (node (node (lf 16174669993) (lf 135253889826896) (lf 16174669993) (lf 16174669993)) (lf 15638257863) (lf 3408225) (lf 1135039055815114782))))) (node (node (node (node (node (lf 286727) (lf 7822194198753371848744) (lf 286727) (lf 286727)) (node (lf 131953073684648) (lf 1933420) (lf 131953073684648) (lf 131953073684648)) (lf 16577781959) (lf 3539297)) (node (node (lf 11342520455) (lf 9298239971626505338924) (lf 11342520455) (lf 11342520455)) (lf 499765) (lf 1657386792662138960) (lf 107213926793246)) (node (node (lf 47830836371475) (lf 7305586267904576503816) (lf 47830836371475) (lf 47830836371475)) (lf 129756332327052) (lf 1112522164304265398) (lf 6442696720)) (node (node (lf 8486322021408760414342) (lf 90170020102166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1810645) (lf 3195173) (lf 138546787385360))) (node (node (node (lf 1597587) (lf 8855392010868080934952) (lf 1597587) (lf 1597587)) (lf 64324987412517) (lf 136904835899593) (lf 3482023)) (node (node (lf 3020038157) (lf 8855337970971087274030) (lf 3020038157) (lf 3020038157)) (lf 14295834821) (lf 2007157) (lf 954857684640038947)) (node (node (lf 10067542152) (lf 6125057699778824273932) (lf 10067542152) (lf 10067542152)) (lf 62128917192721) (lf 16980541660) (lf 819749693805658128)) (node (node (lf 15637749925) (lf 1228822) (lf 15637749925) (lf 15637749925)) (lf 942183) (lf 3506477) (lf 954857684640038942))) (node (node (node (lf 11074117765) (lf 9150368781461153497132) (lf 11074117765) (lf 11074117765)) (lf 1499191) (lf 68727060930661) (lf 3506557)) (node (node (lf 11745222791) (lf 8855337974269622157364) (lf 11745222791) (lf 11745222791)) (lf 44535120453701) (lf 139104933028053) (lf 95663954444323)) (node (node (lf 1400995) (lf 82472901722126) (lf 1400995) (lf 1400995)) (lf 1098999269653364932) (lf 3449251) (lf 819754091852234768)) (node (node (lf 11068532865973856059428) (lf 107763280150566) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 7047258181) (lf 3522875) (lf 954862082686615582))) (node (node (node (lf 9597689991) (lf 900814489917128748) (lf 9597689991) (lf 9597689991)) (lf 135252212596886) (lf 1957999) (lf 100060054863888)) (node (node (lf 3556941843) (lf 1080980466318442580) (lf 3556941843) (lf 3556941843)) (lf 128107132035269) (lf 8121147447) (lf 1080981565829988387)) (node (node (lf 8412490009117514285188) (lf 114358739402766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1108007568553853078) (lf 3211543) (lf 963880277192015888)) (node (node (lf 11745452199) (lf 127556503011396) (lf 11745452199) (lf 11745452199)) (lf 1892455) (lf 3211601) (lf 1080980466318344222)))) (node (node (node (node (lf 1106053) (lf 6715398561528040243240) (lf 1106053) (lf 1106053)) (node (lf 7717969971) (lf 135255500439656) (lf 7717969971) (lf 7717969971)) (lf 66528037642313) (lf 3309923)) (node (node (lf 1138699) (lf 7896017207143898185774) (lf 1138699) (lf 1138699)) (lf 1024061) (lf 132507192074449) (lf 131948911812638)) (node (node (lf 10256632915856606773254) (lf 107761266884616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16040845521) (lf 1693419988264583272) (lf 783718697226534928)) (node (node (lf 2751782921) (lf 7674593214670058078230) (lf 2751782921) (lf 2751782921)) (lf 6510338135) (lf 3260711) (lf 774711497837576222))) (node (node (node (lf 2483101701) (lf 1080956277062631464) (lf 2483101701) (lf 2483101701)) (lf 7852171285) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 11610988677) (lf 9150539919346505515054) (lf 11610988677) (lf 11610988677)) (lf 8412670170696942895236) (lf 68727597867061) (lf 94568939520044)) (node (node (lf 156136825651212) (lf 9076536751577721241612) (lf 156136825651212) (lf 156136825651212)) (lf 16174948553) (lf 25636552814) (lf 1080958476085461008)) (node (node (lf 3154485291) (lf 107763145932836) (lf 3154485291) (lf 3154485291)) (lf 1990885) (lf 3506479) (lf 1116987273641295902))) (node (node (node (lf 7231862348606289805445) (lf 7896017206044386557996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7986405415) (lf 139104396091627) (lf 3408255)) (node (node (lf 44531361882121) (lf 1080962874132398132) (lf 44531361882121) (lf 44531361882121)) (lf 44535120453641) (lf 136905641074869) (lf 1080971124630487086)) (node (node (lf 24741763391493) (lf 90169483231246) (lf 24741763391493) (lf 24741763391493)) (lf 1098999269653250196) (lf 3293449) (lf 98962489376784)) (node (node (lf 11611234469) (lf 114360350015526) (lf 11611234469) (lf 11611234469)) (lf 7315693605) (lf 3195205) (lf 1135006070465789982))) (node (node (node (lf 10134610055) (lf 954857685445673004) (lf 10134610055) (lf 10134610055)) (lf 8120623157) (lf 7449960495) (lf 6442737680)) (node (node (lf 5704687637) (lf 1117010363385905238) (lf 5704687637) (lf 5704687637)) (lf 936859236700815496) (lf 7986798647) (lf 138546787385411)) (node (node (lf 30239724216359) (lf 135249460641806) (lf 30239724216359) (lf 30239724216359)) (lf 1558297154291384394) (lf 3391773) (lf 1135017065582231568)) (node (node (lf 16040452263) (lf 130855172161606) (lf 16040452263) (lf 16040452263)) (lf 7986864231) (lf 3424599) (lf 1080981565829988382)))) (node (node (node (node (lf 1597573) (lf 9297942731852075089960) (lf 1597573) (lf 1597573)) (lf 16308936883) (lf 108807751488355205487820840) (lf 3342697)) (node (node (lf 9597722763) (lf 7379517380278345973806) (lf 9597722763) (lf 9597722763)) (lf 614467) (lf 16175145169) (lf 878297596123529256)) (node (node (lf 12282159239) (lf 114358336749576) (lf 12282159239) (lf 12282159239)) (lf 122059750949006) (lf 136905708437736) (lf 954855485616750608)) (node (node (lf 7046766629) (lf 108861718052886) (lf 7046766629) (lf 7046766629)) (lf 6376054815) (lf 3424553) (lf 92365419511838))) (node (node (node (lf 4630618117) (lf 9298239969427482083368) (lf 4630618117) (lf 4630618117)) (lf 134702322573477) (lf 7449976939) (lf 3449251)) (node (node (lf 25839664226315) (lf 9298122879135705120814) (lf 25839664226315) (lf 25839664226315)) (lf 12027736542807803314182) (lf 68727329169461) (lf 1116987273641295907)) (node (node (lf 157236471259150) (lf 108861046964236) (lf 157236471259150) (lf 157236471259150)) (lf 14430150867) (lf 3162371) (lf 819750793317302288)) (node (node (lf 15772000427) (lf 127554355527716) (lf 15772000427) (lf 15772000427)) (lf 1892547) (lf 3424567) (lf 900815587817930782))) (node (node (node (lf 2617319431) (lf 9297969755648862617644) (lf 2617319431) (lf 2617319431)) (lf 65424633258007) (lf 139104396091621) (lf 3539327)) (node (node (lf 1225023080250834952) (lf 8855401025763917086774) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 57729259970569) (lf 134705544077493) (lf 98966986031156)) (node (node (lf 88255274414891845003001860) (lf 8707610878401625505806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12618104422856248672326) (lf 3244303) (lf 900819985864507408)) (node (node (lf 130303739076749) (lf 135251071254566) (lf 130303739076749) (lf 130303739076749)) (lf 16443580645) (lf 3211591) (lf 954873077803057182))) (node (node (node (lf 13356032135) (lf 963864884700430380) (lf 13356032135) (lf 13356032135)) (lf 1405189058061565992) (lf 16175194343) (lf 131948911812624)) (node (node (lf 117110136283283) (lf 1117024657037197408) (lf 117110136283283) (lf 117110136283283)) (lf 15906513093) (lf 136905775538359) (lf 92361661333520)) (node (node (lf 100617059377319) (lf 108861583835156) (lf 100617059377319) (lf 100617059377319)) (lf 14899970258) (lf 3522845) (lf 1117009263874179088)) (node (node (lf 1071952929991475342) (lf 129755660517446) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6912794663) (lf 3539291) (lf 136347495694366)))) (node (node (node (node (lf 1597575) (lf 8855256902879259574312) (lf 1597575) (lf 1597575)) (lf 3557187621) (lf 136905372803303) (lf 3342703)) (node (node (lf 1155085) (lf 8855256906177794457646) (lf 1155085) (lf 1155085)) (lf 1728707) (lf 16577896691) (lf 1080971124227833896)) (node (node (lf 963870385950048390) (lf 130851011411976) (lf 963870385950048390) (lf 963870385950048390)) (lf 1712209) (lf 1711436585662906428) (lf 1116985074618007568)) (node (node (lf 11342766217) (lf 108861718052886) (lf 11342766217) (lf 11342766217)) (lf 193520556818524) (lf 3375405) (lf 783720896249823262))) (node (node (node (lf 9463472261) (lf 7822203208151649861676) (lf 9463472261) (lf 9463472261)) (lf 134152566751396) (lf 16040960235) (lf 3391869)) (node (node (lf 25840603750411) (lf 9150666020136072118318) (lf 25840603750411) (lf 25840603750411)) (lf 15503909063) (lf 136905641320629) (lf 878300895061114926)) (node (node (lf 352291) (lf 127552744914956) (lf 352291) (lf 352291)) (lf 1744981) (lf 3260675) (lf 95663954444304)) (node (node (lf 1417261) (lf 135250937036836) (lf 1417261) (lf 1417261)) (lf 1990851) (lf 3359035) (lf 1080959575597105182))) (node (node (node (lf 4764852231) (lf 8855256905078282829868) (lf 4764852231) (lf 4764852231)) (lf 135801968418983) (lf 16980484325) (lf 95660598910992)) (node (node (lf 12013707411) (lf 9150666024534118629430) (lf 12013707411) (lf 12013707411)) (lf 114912455614661) (lf 2023543) (lf 116554675683395)) (node (node (lf 99517413499013) (lf 108861181181966) (lf 99517413499013) (lf 99517413499013)) (lf 1108007568553951430) (lf 3457297) (lf 1080963973643681808)) (node (node (lf 61026049777679) (lf 129755526299716) (lf 61026049777679) (lf 61026049777679)) (lf 15906676901) (lf 3457353) (lf 1117002666804314142))) (node (node (node (lf 40134926016521) (lf 1080958476085887020) (lf 40134926016521) (lf 40134926016521)) (lf 172627352502314) (lf 1974385) (lf 138546786885648)) (node (node (lf 117110136283269) (lf 6124958618387998687240) (lf 117110136283269) (lf 117110136283269)) (lf 15906513037) (lf 135805995245751) (lf 100059182252048)) (node (node (lf 127005338427527) (lf 129752305074196) (lf 127005338427527) (lf 127005338427527)) (lf 794717) (lf 3473695) (lf 1117010363385823248)) (node (node (lf 1974447) (lf 1704016) (lf 1974447) (lf 1974447)) (lf 15638257831) (lf 3440993) (lf 1135043453861691422))))) (node (node (node (node (node (lf 548871) (lf 7895981175048344272936) (lf 548871) (lf 548871)) (node (lf 1466419) (lf 1949806) (lf 1466419) (lf 1466419)) (lf 16577781927) (lf 3195235)) (node (node (lf 13490004103) (lf 9298276000423524368428) (lf 13490004103) (lf 13490004103)) (lf 8389107765) (lf 1657386792527921232) (lf 95660598911006)) (node (node (lf 30238650327047) (lf 90169080578056) (lf 30238650327047) (lf 30238650327047)) (lf 129757137731724) (lf 2039929) (lf 131948911771664)) (node (node (lf 8486322024707295297670) (lf 8560027923010472411158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16980353237) (lf 3309861) (lf 1117024657037197328))) (node (node (node (lf 7158066364012550996100) (lf 9298113868637915480104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 64324987412501) (lf 136904835899561) (lf 3539315)) (node (node (lf 3020005381) (lf 9150485876150976970798) (lf 3020005381) (lf 3020005381)) (lf 15369576645) (lf 68727329415253) (lf 954870334929666092)) (node (node (lf 156134677839884) (lf 90169349013516) (lf 156134677839884) (lf 156134677839884)) (lf 1513271053890756624) (lf 16980476124) (lf 954857684640038928)) (node (node (lf 128104447385737) (lf 91270471270436) (lf 128104447385737) (lf 128104447385737)) (lf 106994141370981130044981282) (lf 3359023) (lf 963864884028997662))) (node (node (node (lf 11074183301) (lf 9297942734051098345516) (lf 11074183301) (lf 11074183301)) (lf 3691405351) (lf 68727060930605) (lf 3539325)) (node (node (lf 95667109314694) (lf 954862083492184116) (lf 95667109314694) (lf 95667109314694)) (lf 57729259987013) (lf 139104933028021) (lf 95668451147822)) (node (node (lf 1466531) (lf 6125057700878335901710) (lf 1466531) (lf 1466531)) (lf 990909030104334484) (lf 3482023) (lf 900818886352863248)) (node (node (lf 11068532857727317475340) (lf 108862791794726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 7047258149) (lf 3350935) (lf 98962489376798))) (node (node (node (lf 10134560903) (lf 8855337969871575646252) (lf 10134560903) (lf 10134560903)) (lf 135252212498582) (lf 7584211051) (lf 109955994902544)) (node (node (lf 5704425491) (lf 1117009263874277460) (lf 5704425491) (lf 5704425491)) (lf 128106595131529) (lf 7986896983) (lf 136347495694403)) (node (node (lf 8412526037914533249156) (lf 127552879132686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 778333) (lf 3277079) (lf 109957605818384)) (node (node (lf 11745452175) (lf 114362497499206) (lf 11745452175) (lf 11745452175)) (lf 7449944167) (lf 3424597) (lf 1117009263874179102)))) (node (node (node (node (lf 1138821) (lf 7822203205952626606120) (lf 1138821) (lf 1138821)) (node (lf 92487031301390908245950482) (lf 134156257230956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 66528037642281) (lf 3342691)) (node (node (lf 1006739467) (lf 810743596881182766) (lf 1006739467) (lf 1006739467)) (lf 1597507) (lf 16175194345) (lf 131954482479134)) (node (node (lf 10256777044238822162438) (lf 107761266884616) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 14966988943) (lf 136905775554793) (lf 810740295393411088)) (node (node (lf 7046766631) (lf 7305793441184017317910) (lf 7046766631) (lf 7046766631)) (lf 794719) (lf 3309863) (lf 783718697226534942))) (node (node (node (lf 4630585349) (lf 1116985074618466344) (lf 4630585349) (lf 4630585349)) (lf 64324987297813) (lf 8855486620552901755048) (lf 3277175)) (node (node (lf 94567463469188) (lf 963865984212058158) (lf 94567463469188) (lf 94567463469188)) (lf 1630279) (lf 66528305913909) (lf 94564442988588)) (node (node (lf 1279072875734794252) (lf 90169349013516) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 16174948553) (lf 25636552798) (lf 1116987273641295888)) (node (node (lf 7181033515) (lf 108862657576996) (lf 7181033515) (lf 7181033515)) (lf 1876163) (lf 3195187) (lf 1135001672419213342))) (node (node (node (lf 1105927) (lf 810742497369554988) (lf 1105927) (lf 1105927)) (lf 7986405399) (lf 16175177963) (lf 3441023)) (node (node (lf 1224988445433233416) (lf 1116991671688233012) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 57729259986953) (lf 139104664461525) (lf 1116999921649516590)) (node (node (lf 55528357437477) (lf 7674593210272011567118) (lf 55528357437477) (lf 55528357437477)) (lf 1761367) (lf 3326217) (lf 1080962874132037648)) (node (node (lf 11611234445) (lf 127554489745446) (lf 11611234445) (lf 11611234445)) (lf 7852564517) (lf 3227973) (lf 954863182198259742))) (node (node (node (lf 11208351879) (lf 8855392013067104190508) (lf 11208351879) (lf 11208351879)) (lf 8120623145) (lf 7449927727) (lf 10939531280)) (node (node (lf 10182981059645083369476) (lf 1135024762163822678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1044945627757707400) (lf 7986667575) (lf 138551552344160)) (node (node (lf 88859811084653856798556166) (lf 90169885884436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1827037) (lf 3440925) (lf 963886874261880848)) (node (node (lf 16040452239) (lf 135253218738246) (lf 16040452239) (lf 16040452239)) (lf 7449927751) (lf 3490135) (lf 1117010363385823262)))) (node (node (node (node (lf 1138823) (lf 810740298346299432) (lf 1138823) (lf 1138823)) (lf 16308953267) (lf 108807456308923179341512744) (lf 3244397)) (node (node (lf 11476770955) (lf 7822239238048180518958) (lf 11476770955) (lf 11476770955)) (lf 680003) (lf 7986913395) (lf 954870334661230632)) (node (node (lf 14429642887) (lf 127552476479496) (lf 14429642887) (lf 14429642887)) (lf 130855843971214) (lf 16712122600) (lf 963862685005709328)) (node (node (lf 7046766601) (lf 8560181045397803286550) (lf 7046766601) (lf 7046766601)) (lf 778271) (lf 3244331) (lf 1080956277062172702))) (node (node (node (lf 2483200005) (lf 6641611587432091074604) (lf 2483200005) (lf 2483200005)) (lf 134702322573461) (lf 7315742795) (lf 3187075)) (node (node (lf 17043571204103) (lf 1080959575597514798) (lf 17043571204103) (lf 17043571204103)) (lf 12027736550504384708614) (lf 112434528969722038816768052) (lf 1116999921515298860)) (node (node (lf 1288081172555022350) (lf 108861046964236) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 16309199059) (lf 3195139) (lf 900815587817930768)) (node (node (lf 11745452171) (lf 129753378816036) (lf 11745452171) (lf 11745452171)) (lf 1892515) (lf 3178809) (lf 954858784151683102))) (node (node (node (lf 4764803079) (lf 7822239236948668891180) (lf 4764803079) (lf 4764803079)) (lf 65424633159703) (lf 16175177957) (lf 13086474256)) (node (node (lf 1543675923) (lf 1080963973644025910) (lf 1543675923) (lf 1543675923)) (lf 12101532530700077023300) (lf 9298276040563618513108) (lf 98962489499700)) (node (node (lf 99517413531813) (lf 9076545759876487626766) (lf 99517413531813) (lf 99517413531813)) (lf 12618104422856248672278) (lf 3375377) (lf 954863182198259728)) (node (node (lf 1062944631225090188) (lf 108864805060676) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15638241477) (lf 3260743) (lf 963880277192015902))) (node (node (node (lf 1122313) (lf 8855401020266358947884) (lf 1122313) (lf 1122313)) (lf 171531867422760) (lf 16040943791) (lf 131954482479120)) (node (node (lf 12147925125) (lf 1135039055815114848) (lf 12147925125) (lf 12147925125)) (lf 14027366541) (lf 136905775440087) (lf 94560953024528)) (node (node (lf 127005875314855) (lf 114359142055956) (lf 127005875314855) (lf 127005875314855)) (lf 1810525) (lf 3359007) (lf 1135023662652096528)) (node (node (lf 1433773) (lf 134153707094086) (lf 1433773) (lf 1433773)) (lf 16040927463) (lf 3318163) (lf 138546787385374)))) (node (node (node (node (lf 1204363) (lf 8855337967672552390696) (lf 1204363) (lf 1204363)) (lf 3557187605) (lf 136904835915977) (lf 3375473)) (node (node (lf 1140957195) (lf 9150404811357684154414) (lf 1140957195) (lf 1140957195)) (lf 1613893) (lf 16443662547) (lf 783720896249823267)) (node (node (lf 1237141) (lf 6124958620587021942796) (lf 1237141) (lf 1237141)) (lf 62128917192777) (lf 1711436585126035516) (lf 1134999473395925008)) (node (node (lf 15637749927) (lf 114359276273686) (lf 15637749927) (lf 15637749927)) (lf 1585320401457348688) (lf 3391789) (lf 810742494416699422))) (node (node (node (lf 11074084997) (lf 7895990184446622285868) (lf 11074084997) (lf 11074084997)) (lf 134152566751380) (lf 130857723322538) (lf 3416479)) (node (node (lf 25840603750407) (lf 9298239972726016966702) (lf 25840603750407) (lf 25840603750407)) (lf 14430036103) (lf 139104664576213) (lf 819750793317302307)) (node (node (lf 417827) (lf 6124994650483552600078) (lf 417827) (lf 417827)) (lf 64327135158293) (lf 3293443) (lf 1080959575597105168)) (node (node (lf 59926403964941) (lf 1343524) (lf 59926403964941) (lf 59926403964941)) (lf 8929278100447367282850) (lf 3391803) (lf 1116988373152940062))) (node (node (node (lf 2617434119) (lf 9150404810258172526636) (lf 2617434119) (lf 2617434119)) (lf 135801968320663) (lf 15906676909) (lf 107214061027344)) (node (node (lf 14161436819) (lf 8855392028460266979400) (lf 14161436819) (lf 14161436819)) (lf 128106595147973) (lf 8121147507) (lf 116561319559252)) (node (node (lf 125906229502117) (lf 8560181040999756775438) (lf 125906229502117) (lf 125906229502117)) (lf 999917328870719638) (lf 3522833) (lf 1116992771199516688)) (node (node (lf 1360112928808026126) (lf 130855037943876) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 16443547845) (lf 3244363) (lf 1135017065582231582))) (node (node (node (lf 9740205152082650513412) (lf 1116987273641721900) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1466539) (lf 62129856946281) (lf 138551552344080)) (node (node (lf 954862087049461892) (lf 8559928836122088685576) (lf 954862087049461892) (lf 954862087049461892)) (lf 15906414733) (lf 135805189939383) (lf 109955994861584)) (node (node (lf 6715398561535624495238) (lf 6125057705276382412822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8389369941) (lf 3490079) (lf 1135024762163740688)) (node (node (lf 1417385) (lf 134154378182736) (lf 1417385) (lf 1417385)) (lf 16577847527) (lf 3473761) (lf 6641602578033813061672))))) (node (node (node (node (node (lf 286739) (lf 774711501327269928) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 1998964) (lf 3691421747) (lf 3691421747)) (lf 15503777959) (lf 3228003)) (node (node (lf 13490004101) (lf 6715425586424339398702) (lf 13490004101) (lf 13490004101)) (lf 499757) (lf 132507192107241) (lf 109964249595934)) (node (node (lf 47830836371463) (lf 7305658325498614562824) (lf 47830836371463) (lf 47830836371463)) (lf 129757137633420) (lf 8121147497) (lf 136347495153680)) (node (node (lf 1384489) (lf 9076536757075279380502) (lf 1384489) (lf 1384489)) (lf 2072797) (lf 3162407) (lf 1135039055815114768))) (node (node (node (lf 1089541) (lf 963862685677174824) (lf 1089541) (lf 1089541)) (lf 3557072917) (lf 136905372803273) (lf 3195253)) (node (node (lf 9887652990688889487364) (lf 954858784957300782) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 15369674949) (lf 68727329415221) (lf 963864884028997667)) (node (node (lf 156136825323532) (lf 8560027917512914272268) (lf 156136825323532) (lf 156136825323532)) (lf 1712329) (lf 139104597410012) (lf 963864884028997648)) (node (node (lf 15637749897) (lf 9076545771971115532324) (lf 15637749897) (lf 15637749897)) (lf 1892581) (lf 3408175) (lf 94564442800158))) (node (node (node (lf 13221666949) (lf 7379508371979579588652) (lf 13221666949) (lf 13221666949)) (lf 3691405335) (lf 68726792429613) (lf 3359103)) (node (node (lf 9346855575561) (lf 963869282746941492) (lf 9346855575561) (lf 9346855575561)) (lf 40136939708425) (lf 136905641205973) (lf 95663954616366)) (node (node (lf 1351717) (lf 7305649321597894688782) (lf 1351717) (lf 1351717)) (lf 1098999269653364884) (lf 3514795) (lf 954862082686615568)) (node (node (lf 11068532865973856059404) (lf 108862791794726) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 7852630117) (lf 3547567) (lf 1080962874132037662))) (node (node (node (lf 11208302727) (lf 9150485875051465343020) (lf 11208302727) (lf 11208302727)) (lf 1107986125593821334) (lf 7584211047) (lf 116561319460880)) (node (node (lf 3556941829) (lf 1135023662652194900) (lf 3556941829) (lf 3556941829)) (lf 128107132035209) (lf 7986896951) (lf 136352529055840)) (node (node (lf 8412526040113556504708) (lf 1163278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 761939) (lf 3326231) (lf 1080973869248479248)) (node (node (lf 16040452267) (lf 114362497499206) (lf 16040452267) (lf 16040452267)) (lf 7047274567) (lf 3539285) (lf 1135023662652096542)))) (node (node (node (node (lf 1204357) (lf 783718700582027304) (lf 1204357) (lf 1204357)) (node (lf 12282405043) (lf 135255903092846) (lf 12282405043) (lf 12282405043)) (lf 62129453998121) (lf 3178857)) (node (node (lf 2885804043) (lf 8855247898978539700270) (lf 2885804043) (lf 2885804043)) (lf 565315) (lf 16175177961) (lf 138551552344094)) (node (node (lf 12282159251) (lf 108860778528776) (lf 12282159251) (lf 12282159251)) (lf 16040730767) (lf 136905708437736) (lf 819747494782369808)) (node (node (lf 57727112241161) (lf 107762206408726) (lf 57727112241161) (lf 57727112241161)) (lf 6510338079) (lf 3326247) (lf 900812289282998302))) (node (node (node (lf 1409392645) (lf 1134999473396383784) (lf 1409392645) (lf 1409392645)) (lf 93091568025196665124454420) (lf 9150666052579047833768) (lf 3342711)) (node (node (lf 1171471) (lf 8855401021365870575662) (lf 1171471) (lf 1171471)) (lf 56630687899719) (lf 68727329300565) (lf 107213927219244)) (node (node (lf 157232243326990) (lf 91268860657676) (lf 157232243326990) (lf 157232243326990)) (lf 1728595) (lf 25636487262) (lf 1135001672419213328)) (node (node (lf 90068884478223274941366282) (lf 108862657576996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1925351) (lf 3277107) (lf 810743593928343582))) (node (node (node (lf 1006706695) (lf 8855247897879028072492) (lf 1006706695) (lf 1006706695)) (lf 30239992635415) (lf 16980484331) (lf 3473791)) (node (node (lf 1225023080250851340) (lf 1135006070466150452) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 57729796874309) (lf 139104664461493) (lf 1135014320159031342)) (node (node (lf 88255274414894044227608610) (lf 91268994875406) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 65426781003799) (lf 3178765) (lf 1116991671687872528)) (node (node (lf 11611185293) (lf 1359910) (lf 11611185293) (lf 11611185293)) (lf 6778560549) (lf 3293509) (lf 100062001020958))) (node (node (node (lf 11208417415) (lf 9150539918246993887276) (lf 11208417415) (lf 11208417415)) (lf 8120606761) (lf 13503521126143666995246) (lf 6442999824)) (node (node (lf 12147925139) (lf 9150666042126304673878) (lf 12147925139) (lf 12147925139)) (lf 1044949476249747592) (lf 113038991888536552793096246) (lf 1117024662070427760)) (node (node (lf 88859811120682653817520134) (lf 90169885884436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1810643) (lf 3473693) (lf 116554675683344)) (node (node (lf 96218744414351) (lf 1622086) (lf 96218744414351) (lf 96218744414351)) (lf 7449927719) (lf 3359067) (lf 1135024762163740702)))) (node (node (node (node (lf 1204359) (lf 8855247895680004816936) (lf 1204359) (lf 1204359)) (lf 8929043885775664726162) (lf 108807751456828358694338600) (lf 3285391)) (node (node (lf 11476787339) (lf 7896026214343152943150) (lf 11476787339) (lf 11476787339)) (lf 1614019) (lf 7986896947) (lf 92369916264488)) (node (node (lf 14429905047) (lf 1114120) (lf 14429905047) (lf 14429905047)) (lf 130856783577230) (lf 16712106216) (lf 92365419511824)) (node (node (lf 10920940888539839889416) (lf 8707754997987748134934) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1827031) (lf 3309867) (lf 1116985074618007582))) (node (node (node (lf 4630683653) (lf 6715398563727063498796) (lf 4630683653) (lf 4630683653)) (lf 134702322458773) (lf 7315742763) (lf 3219847)) (node (node (lf 25839664226311) (lf 1116988373153349678) (lf 25839664226311) (lf 25839664226311)) (lf 14430052551) (lf 139104933028083) (lf 1135001672419213347)) (node (node (lf 303139) (lf 127552744914956) (lf 303139) (lf 303139)) (lf 16309215443) (lf 3219847) (lf 954858784151683088)) (node (node (lf 15772016811) (lf 130852890460196) (lf 15772016811) (lf 15772016811)) (lf 1990891) (lf 3211577) (lf 963865983540641822))) (node (node (node (lf 1543626759) (lf 7896026213243641315372) (lf 1543626759) (lf 1543626759)) (lf 11437512780695877238806) (lf 16980517101) (lf 107213658325008)) (node (node (lf 3422724115) (lf 1116992771199860790) (lf 3422724115) (lf 3422724115)) (lf 12101532530700077023240) (lf 9150688575524852891828) (lf 107214464090164)) (node (node (lf 99517145063557) (lf 7305793436785970806798) (lf 99517145063557) (lf 99517145063557)) (lf 135804653068487) (lf 3408145) (lf 963870381587218448)) (node (node (lf 1433647) (lf 114362363281476) (lf 1433647) (lf 1433647)) (lf 15638241445) (lf 3293511) (lf 109957605818398))) (node (node (node (lf 22541129293831) (lf 9150548925446248644652) (lf 22541129293831) (lf 22541129293831)) (lf 499755) (lf 16040911023) (lf 136347495194640)) (node (node (lf 14295408773) (lf 1135043453861691488) (lf 14295408773) (lf 14295408773)) (lf 15906611409) (lf 136905775440055) (lf 95660598870032)) (node (node (lf 100617059360903) (lf 127553281785876) (lf 100617059360903) (lf 100617059360903)) (lf 6510321749) (lf 3408159) (lf 117654187327504)) (node (node (lf 1433769) (lf 127557308317776) (lf 1433769) (lf 1433769)) (lf 16577798375) (lf 3375457) (lf 1117024657037197342)))) (node (node (node (node (lf 1335435) (lf 9298059825442386935848) (lf 1335435) (lf 1335435)) (lf 7852171315) (lf 136904835915945) (lf 3408241)) (node (node (lf 3020005387) (lf 9297978763947629002798) (lf 3020005387) (lf 3020005387)) (lf 11953940559313576148996) (lf 16443662515) (lf 878297596391964716)) (node (node (lf 1237129) (lf 78074720927756) (lf 1237129) (lf 1237129)) (lf 53331750363153) (lf 14020088509751603462204) (lf 783720896249823248)) (node (node (lf 128104447402121) (lf 114359276273686) (lf 128104447402121) (lf 128104447402121)) (lf 193520556818512) (lf 3440941) (lf 819749693805658142))) (node (node (node (lf 13221568645) (lf 783720899605282860) (lf 13221568645) (lf 13221568645)) (lf 1098977826827436180) (lf 1941613) (lf 3441021)) (node (node (lf 9961448974183116652550) (lf 9298276001523035996206) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 8486466154191170060422) (lf 139104664576181) (lf 954870335063883822)) (node (node (lf 1351843) (lf 7305586271203111387150) (lf 1351843) (lf 1351843)) (lf 64327135043605) (lf 3326211) (lf 1116988373152940048)) (node (node (lf 59926403915789) (lf 127554355527716) (lf 59926403915789) (lf 59926403915789)) (lf 1876069) (lf 3473723) (lf 1135002771930857502))) (node (node (node (lf 4764917767) (lf 9297978762848117375020) (lf 4764917767) (lf 4764917767)) (lf 100617260679318) (lf 16980484269) (lf 107214463729680)) (node (node (lf 945853788350218387) (lf 1080973869248675912) (lf 945853788350218387) (lf 945853788350218387)) (lf 110514274869385) (lf 8121147495) (lf 117654187327555)) (node (node (lf 6641602578041397330052) (lf 8707754993589701623822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1108007568553951382) (lf 3178773) (lf 1135007169977434128)) (node (node (lf 1360147563759878182) (lf 135253084520516) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 16443547813) (lf 3293515) (lf 963886874261880862))) (node (node (node (lf 9740205152083120300038) (lf 1135001672419639340) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1458346) (lf 62129856946257) (lf 107213658325022)) (node (node (lf 1237015) (lf 78074452492296) (lf 1237015) (lf 1237015)) (lf 129757137731780) (lf 1117028513516142806) (lf 116553869934608)) (node (node (lf 8486322024707362447522) (lf 7231862349700968775702) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 761941) (lf 3522847) (lf 131948912312336)) (node (node (lf 1974445) (lf 130857453863016) (lf 1974445) (lf 1974445)) (lf 16040911047) (lf 3490145) (lf 6715389554328785485864))))))
set_option maxRecDepth 524288 in
private def p18128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc12e4071880601c22ebc06d0bad28f60398a3c94570e1c5154a5784fa09824a0c025076606020b7c3e9027225040b74235846a09fa52ac19b0111294e05d810a94a30e5c18b45718ae209ec30085c08b1f17142c74a49831a2922522c3fd09fd01fe0c6850700fe25064a0841684bb050412e8a448ba707bc2e94a4f827205ba524c13907d22922309c0c100491536309854c949b163c1d285c50c1901c614c807106b20afa317c383068d18a60d3862882a30e340a8400787d6001a314c48d0859186e01f81a70111181623785bb8b1e171430d45678c9216ec13d4007886613bc314862f0c6e17143028567074a001c0864a4b893613fa4cac14113290d2e27c826486930d241b7834a85570a5c1554a49849205ba03fc13900fd112621984488baf07a403b45d18ba2175a4aec39706e50fb61f6846e87e30674247842a839b096c13f41838282060a040c041012a0734056407f87e22572000c07f0002020251fc56b0aed28ee0db827e943704e41f9816e8ba317d42c645c98ba217224fcc3fd0c8e24fe1db847885630a44158436385320b7c49f436186c20dc41b1435f86660d7a1eec49b07ba0ef24f5c02d00f9152e2fa854a9393100c03482be878b04dc1e244198272092c0c6816f128210622a9c62b0aa5159630b856481f7055c07d8240933b14b44ccca110261265e1cb82b706b526560398a3a932304fc021815e931b19042d0c6230b41059e1f081668127024c056498b874e25d61d4847892c7286c0f046138b8a184a2e8c6350ba20aca4b0c0930189257e32985c384f6171c2e145b38c6616ca19ac3350941189e31b86268363050c0d8802492bb092c0b7495b80320ef24a3c3f305670a441594943841e09fa4a0c5870c1d179631985e4927f00fc155463b87ea10aa2a0c63b0a8218c62fc839a8a87150c318429f851e0a7a2c1c6350ba114de14783c3059e0a7a24ec49d06e50f1611383c5006a054a04bc097018914d6268852286130e0c151830085b7133425e83bc84b30e1c29241ef801214dc29a4151873a013e297804d8a8e17da002c3c502a1000e0018051000a01544c940058006032c028899d1286000e065805500062794001805300aa271c001895b009a013c00281e9018a007408d807984b209fa03bc14107f606740c04005800601dc03c805503d20c3c0a08117000a2942027c09703de0312001c0030196014c02789c8830b0e0c182404f80062932025c20f04c1000e16d825d009606140658077009e04744b18407028201340f48181033a066400189f70a0e27e2001c003000225d44d889f7044e0f14139815305e727b42db42db8096032c027804d149628f2025c407009e0134184804b05e628f414c804d022e0afc16d895885e728fc12c85ec8097101c14c804d00960c9c15f404b8136013402581171479012e15b81170095061612180cb00ee01e4028805300aa013c0268003000227ac4a38941132224fc4c6898903d205040c2817d07c610141fd8199133226544c083c50a0e105c30885370b0605440df82f3132d2506121805100a6013c02689431316250451e494380a2013c4a149478196015452789e5149e251c02980551389255e1998372928f293c4f5824300ee01e402a804f009a000c0008141149206140be83e3080a0fec528895712c225740cc8947078a141c20b86110a6e160c0a881bf12bd29460a0804d030a1014062830d001a007408d835b066627541d983a7064e0aaa524ca4f1491257e179895e949f090c0658053009e01345288a3d1392090c5274a5180a6032c52889c9149b014c0278a4c94a3090c51fc04d0282101c0fb818293d728fc12189eb019601544f280cb00a6013451e89c893d7090c51f807700f2014c02a804d14a2256c062801f061e271c002c04d030a10141fd89e9000a27aa4f6c6370b0500164f685070009256e02a804f12b52946029804f009a293e51e8a4d8612253a4a1c3091285292e0f489629493015402781e912b5012e08e829d00a6013c03a804d0612253c14c814103c6101c0c182bf033204440258099004917b60f1827e8aeb17b42ba4941928207a44c54a3f819601dc0518051009e28fa523c38106f621fa07bc0f70ae928fe0fa8a3f03ee201c097837b071e15262ba85490bee0e72522c405030503de32485f681e303c407b802494870e0c1a24a41946e0e7251fc1f503ee1e2a51ec141080e06122a8c62b0aa100161f2800487930f0c1e484848ac3185c2b046158c5618522e5c6370b9528ee20381828bd319242f44a398ad617e22cec63d0b3928de50a85f88bdb192431c45eb8c0217b22e7c5430bd516162e785f50b0928d61c38306800b001400083c3053e105c2e586370c2128ce25582850a3510c621d8460885f10bc1d3843094630e84321464787fa140230fc63b088a150430f84848c43191c324861c8a8b15143104a23850e288a517c5470c7128a61418a2884cf099c13e81f2945b050c0a2827e9457117c2934a29870212ac28d456b8c7a15aa513c29b06e50d561988354944b0384251834694470e04222851c94430e040944a1f8702146a50ec5810b0f18d42c34a1b8a5e286632785a98c4616a22d2c6490b49285e1998346942b18f431d4a138c9215d2508c6510afb18042be45478c92191a1d0c5470ae10e7e1d08365073d) (ReplayFast.packedGroup 6 0x1996107823c8cc7136c07f82648c930e54300434781f20d1a200c40102fd179e2b985e68c7b13842964637881a121231ac28b070210fc28e4633894608f2316c5a903bd18ae2968a110265127624e84d68a7714ec1d246258c962854519461b86fa12a428d46118952287a307ca2f0a35181e276852c8c03138c29645eb8bd619422ffc3df02c1057e022815e80bf03fc26d826280bb0f5c0b040558ab615ea028c05100aa018402f890080ab0144483805d12050146028805300aa26222fac3d70be300f40b142e185c2186a2ecc3cf04520bca1f9c3f302d90006000807c8917122c21641f180da07c21f0c04302c5085e1f085d88007127c10b4001800600022ecc04905550f3e11483cd02a50a7e1e7829e8bab0c6c18142e389260b8c21645d381f208f2179c2f304e5101e20381808ba314cc2a780a68b9301741248a4e8b5b0f7c0b2458f841e098a2c5c0f9142d037e08880de8aa70f5c0b145518666257229bc2270372142617982748a0f0f840b244198aa214e220ac4930859104e1f08162882301a4170808887cb00fc172808887c70c041e0c36d062107c60f885fe85bf12dc1de42b38b4216b202cc39b0b7e17e201bc037055a0164033819b0c020c520fcc20f047105be2028180810706dc1de4037806e141402c808302de26b420385070a1226ec52589b8806f01640cd806701060b044d881f902de0acc1e183e509021044090861112da172c01b8536856718044db416f935a0b844d9407f87ea0f44243842a80b325244d2808300b20b9417082c1135a05bc4d54059810626c4160811f134a016420c82b31305016608f82c100b210644d9898303f2092403f41f9935a0b7c4d5416f878a17642c785d50aca0fcc14880590272047c090898312da092401b80d502e2294c29f410b87a60fdc286842a81930174524407f878601fc4dd83e902de293c28285090b0e26e4307849b082a291424089b6817f154c05f4083929203240fc83c10242020c01d82bf135a016c14883e312da269406a813904920f141f985d50bb215942c7810b02e2076c05d89b70a7e0fc401b83d513550f8e08f898287830f040338083007629521e0c1f90192047c4c189a5083209242e889ac856709242e841f980d217c44a380c9010600ec08f8949011207e437e89b10fae0c8c10087d883f3260c1328625017207dc4498109114103264d882b3129207e406442bf833e019c04440c99362181c1ea80c883f3020c09082fd0076047c4d88069128e0fe42f882bf011209944b68983134a0f8c0c380d500ae0924527858b0b0e159430783c102161d6405c8321113207e446a43c1863a26d44dd89b30782141c20945538aa614e2041c9490b92186c04185f3060117264d8811f01060acc2e985f500ae26b44d589b3124a00cc29b83e70b91188e0cd80670c0117d64908985130225fc1f3805b0066172429b45d39362020c159811f00d2251c2f885f500ae26ac4d989bb0ba626922fac98512fe261c4be83c300b201fa2e9c3c300fd0ace2fa806907f226ac16789b28107252404183d50c3603261f88314810704840648083007e047c4d889ad0c5605a4033805b052202243118665130626cc492896d07ce023406a802f0ba60aca315c9a500b60f142ec858f130629244d9462980ce295230bc08d03dd10664d9818d1349032603486170be2251c041811f136200fc04486250192188c4938929083224aa312c2650c521d8c3a9810909da261a30dc06907f1020e30d8069010600fc31283d505560e0c18a83f5085a121c182461b8c3618964d8862500d2181a312c03f011226c43038949136218ac08f82bf128e0f8c312462b81922492312c19b030e04844b6862501aa260a314c2650e021bec2768629134d189613289a512da2494046802f00b21894314c2490496261a312c1390cc6293c2c6c53d0b19188e064819b124510561e184148c2f0ffc15f45d1878a17444e4460d8a2e126c28a460b86e20c4a304c2430a05181e4d682c9136518060f585ff880206022fac9ad058626aa2f9c36d062515862b08008883301642838481083117c620382be87f30fe415f45c786f60e6a20cc3e9083101fe1f4807e87e30fd431443dd87a20fc2150c29707b9001609b8004829f04dc0a74153826e054a147c28f054105c609c817082db04e40b642b585220ad22bfc5c70afd15ce2e385728abb171c2ae45c58c0217fa29dc5c50a7514fe2e2853e8b5f17d42d7453d8bea14f22edc6230bb5156e311855a8b6318cc2d845938c66164a2dfc63d0b7d166631e85988b8319242e045978c2e165a2f7c6170c5916f631585bc8b2b18ac2ca420d8c6e0832299c6350a6512663128498874b18341d245e18c160e922efc6090749177630383a486d717cc1b545c18bde0daa2dfc5f106d50bc62f082f08b7b177417845af8bbe0bc213dc5c104f516b62df827a8b3316f413d420d8b5a08322cbc5af041906be2cb81ae8b2b16540d7453b8b3206ba004c53b001114e629c80088a6714cc004453d8a7a002229fc53f0011286e1db84609393018450d4947853227220b3c13f02cd0f1603089468373064c1e24143828606e20c0c141030105fe0a0817e82cb04fc0b24161827e05820b1c13f02c505f60a0817c857f0a6415f4217828a085a0afc13f02bd287e1458a1e84bb)) (q (ReplayFast.packedGroup 6 0x298a370c82d09c618aa125c2b702bb0e5c188410f83fa07fc08781410496083c59d86e104c610140c0801b00da019c107896d11fe10ac0ae83d3047523fe10781b311fd25b610781b311fe04fc13f8abb151a072c2068919032226fa47fc20f164d1b86125820f023a08e40e5827e880310140368180849707f4087840703fe05fc200896d155225241fd8b250496262459b424b827e2ccc55d80b9131211a43f484ed141d04fe47f819512d1043e591824b027e043a0adc4630629043e107825f04c2044c0878117023a08f424d84ff0766056a09fc20f04c213e457184db04be047411c813f03661b8454547d7851628842b987d6967b018c044800d01892ce65998898849707fc59e8b3911321ee44e78249072a04c4125857d0ca229d259ccb39139d2bc65788a74967b07f459dc1ff16492ce60b58b32966f226445687b9166b0e4c303810913312cce46a8b1d0f9d2c96407882b163a1e4a370c6e107222c92598c6990d2e2a2a597c3ab085508c6118827e965b24240c889a8965710240cb4a19943214c2594c9a90482064c28689d0964f2b8c5454b258a5a18cc3254b238fea07d40ff8b211171056e13f815b01ea06c2590cb1d11e92c7e0338182963b11a456e8b1b942224aa58cc3910ea506b60d6846b03bd182e305835c962f081411c4a3d92da28f40be806f06c12c5656e87f4942f0e0c50b4b13833207ca0f0c46903c12c463d38add107d2c3e3d38a830fc12c3603d80a310c52b9e2318ae6961715ac09449a7947e2b72492c4e312491756417887f0482051c20981c5087e145c213855311c2010c2ea89a69613132c55f4b07899603e41204b059506239a281c56915050ff61fe8502960701d40914b01898a28aa57fc3870a452bf607080f902520dfc4734a9d860e2a7410b41b7836e10f257dc43f04b1055e0ab824095f3051c11d4af781c203e4094812506fe028c4354af590b22a0c46848e390f62a0c471445788ae0962579c80f01721e4a578c4db0a212bbe3d38a910fe12bb654888d495c32b8442c4aeb862a26540f9405f94ea017c0984ae986de0c1a573c0af130d2b961b68304956f2adc45a41b3836609fa571c15d099208ea097ca130b4a04bc2b34ae190fa19243d34adf95aa2b761ca8aac94f729ec0ef451389b6144a56dc06301112aee55d88b482b709fc11c815b03612b6626484210a2d2b5e54a887295ab2a543d34ad3952a20fa568ca9510b1184e04d81848187030c3094acf89460384566c38105162b2c094499f939609244cf4aa181722a82565ca31143d2b262d0856e958f2ac41de81ab0d912b163198576958701bc0c044d589aa08f2560c41304712afe120841306912af621e83bc957702e43f84ab9952a21ea55bca91107d2ad6107863291e723cc548887c956709f404144a184261282022c23b047a01140b14ab18d561abc1de412f83ba093c0974a7185120e045388a94810728b4041827e955f084c13f4aad817204ca546c8b701721fca11fca8d047d2aae13f8a2d03660ef2554c06702f92a9e1c18a54954b0c9c1814aa381361d8a550c39302652a7e1938308953b0c9c1824a9b82120e4c0984a9985462a5e07c8348952b0e044c24a9385460d22548ca23070228c44c24a8f877a2a2c0bc8260951b09f40ea4a8b89e613dc1de447388e211cc1de4a89856e0d82522c38714890b8e1ea82e28b2f04f42cb420d827a08320d7c13b035d165609d85948b7b0a4c2de42f185260bc22d7c2930b5d29d61ca852c8ec70a2c53a43f380c20fca2fac37d0ec50f761fd83dc8827012420941a5834a17d20b3c04902cd18ce14583810ad628540948633143d2a1e0b9825e8c0f0e443034a8589e613dc22a4a8386fe2612540c3951426151c098824d0a5929fe1c6839a94fb0e2c2e34a7b8a8e14ac128856680ab04cc02a80d08ac30234017856094f30e6c53bc04d0a590d1e265834694eb0e040954a73825629c62b986450a3929be1bd839c94db117c12c49578a9204ca1fcc3290609091612281dc85bb0b841cb83d506c60e0c4ab407387aa0b7403982ab07f229ae1c1855094d3130c2914a6780d6046a14fc039053d256e00d895a890f121c23c4a6594821472531c3270625074e02183db03a6058a530c3d70926068c2164a5f8076022252ec3950265296e1c0828b0a39101e03984068ac315840764a5987a210b2315c3950c5518160388122800300a400042a985520d120e4c38f039105b6302816c8a6b0e1429a4455889a11541de4a5585460bfa529c38d06f616fa229c29705fd112e229844b0779293e25f84cf077929261c68923009a0e6a522c457060d28e61bd898493770dec4c289b994720e6a4dbc37b130a26d651c839c8abb157430149a780f6034a0e4c13301ef03dc1cd41c5839209dc0e249a58a8e284c495813308c602bc18c4989872e0c624c3c329062d261614380a30255144e204851293070f6423083b709b1260613c822e92ff136c130497d942a18424b6c40502fd2526036817c928f06ac0b581de927f11a4495c3950a5d24a61ed81628c67038431945ab876224fa0f0c5ab03c105861ed81608b5715f42d5492782d60772492c4690a55248e1c68600924306ac0e34907898a148a0bbc17704bd240e1c8863c9203128c50f47d78c8a18423b1c2850966146a3a9c4690a5d) (ReplayFast.packedGroup 6 0x10c57f48e39592071a3ebc16904c110c61ed84308b4b169453d415781ea055a370c43f0c030ca40c245d5814612460d581c08543136c295424581c203e43eb886a8117043c045849104132adc45c416b884e145a045c6e10116010c0b581ab041208140d582870ace16642b48577152a2c52104c0a3050e043c11d823d028e091457b416b821e05ac10782a081171b84021810f0c02022c0a2820504fa084c10082090356028c143810f0ace15a42cd8a9515fa1752104c6af0a2e108410446e18086043c45c8ad30ad215cc2a386450dc222dc30888a701f208f410788990c921ee2370c8b9021e2b4c2b48a1300861ee40d68395015e04c41948601041e226408488ad14a2123428b4601847608f407a85170852154a2d9c9610016024a2afca9516090e961c182fe8087010c1d2855f03561344262810f08ae180410785b3161e1fc42b484690a8e16940ef852b02d225fa300c5b30fe62c3c3f887cf0ad2151c49245b396a215a458e88e28abf0e9426884c5114e2a0c2b48547142622dc3dc8395026203fc53a84db09c6163c44c43a5821e03b63d3883f08ae0e9205bc55f01d9010e251810f0086124405b40cf850e15542b4859b019e2a0c4c2892106360c844738375087e2954470457989460d62248c10f091211c6238812f0129122659087f488e31e9c1d2cb1d10f50d665658a9480870804021432b8c722402150cb1114222b8212bc17f15b9091656481c082ff15dc2bd85990b5209120b5c10f10fe2b14588414b95da216205bc8b9107e22d4569838105161114059c57315c5010e08780430405025657787f480ef22e45658ad28087010c04a820f047201dc08e820f164e10041314077821e128c03b8095016602dc09fc82f100e1e4c097c9a7152902de2518077012a02cc05b8043041e08e425180b3041e043c08e8b2704c605042038405011604bc18a8471054204fa05bc10f094602e43fa8acb15a902ce08788b90f722b4c1c0828b072a15a42b98a130c8a04c428f80ff087e2c9c1948305080e17ca04ac043021e02540578949035a2d4c059816b016e0484596412f86360cac097413f89120c0a097c0cf161a034205bc0430472084c102810f012a02bc0d68949027e02dc5a980af016605ac59640b7815e06b45a980b302d6022c03a8063023e033406880c5063600340448143025e02dc12582b70c8e0d820a1c0a310fd02de56e80b70aee13b42b58ad6827f010c11c8211042609f40a28095099204fc091806b023603141cb80210412145427a8359077a11c421e8491062104fe08780af035a2d4c059816b1292018c062800d0112109c5948514825f028c3d340b795ba15dc2bc856b0b662b5c0848256812b01dc021810f012a06b45a980b3016e05fc1fd8aa9027d02de0b5891f128a247447d826d0326047c4a8893d091e09344a98955037e143443e4095821e02dc05c87f50f4e2b541d28094816f043c45c88990f722b4c1ca8569012a151c2658601151902ce41788070f260a240d5812f152902560878af3012a2d2c5a980b9016e02cc0a140958d8a1b243dc80b1029501de087804300ee083c11c80f5015a005408e8b2702de098a03bc04300ee043c04d81ad16a6022c0668095001a004c005801101ea03140be8239123e09f410988fd0dc1025604d810f035a2d4c04580cd012602b400a801f004202540be891f0dc212ec47e491f82d606444a248fd80ea043c26484cb169e0826247841b091a2af2045c55514262c542ab856b0aaa284c56f4077821e02bc194808b015a004c00880f50472081403b80b90fea1e9c56a828b035615c2045c329015e043c00f80210116082405c87f50f4e052c56a83a5851606ac2b4856701f22c5a104c021003e01da0d6c8b90f722b4c51f8a5c8297043c579832900ee2d2c5a980b9016e050e09b816b0fea1e9c3448b0f051606ac0a5814d0ad2159c2d28209041606b40ef853f08da0e9203bc10f117222643dc8ad3072a15a450985470262192408488b7115a132425d847314a1010e0878203129a0f7c0878163001a002c062803d008608cc209814716822d2c03b88fd0286060247ec10f164e098408b849b09fe050e1d7814304fd01de47e818100ee13dc28a48fd84c2143448f894f11fa028c40348fd831a062c47e494d87be043c0b1800d0016031401e80430826051c0be8b5504061b844a68b41968210fc5ac494d96962d4c0b5894d09262d325aac10f07be058c01e8043001a002c0628413028e132c0be820316aa10fc2478b5916962d3c5a94b59917220fc5698b57814615bc2d081c496ab2d041014b5391b22b444d387ce96a3284c56e4b4f969a20bc403879310420a2c54181ab025f04bc2b44b4d82d625440ca88fa969702e43fa8ad50f4e0a2c5a4c56f014606ac2d081c0929b24744a680cb11f51b8640c879315e61b82087ca6d021d05ee4ca831882ef026423b802502f607ca089c11302ed2d1e0d98478968b0fec2154a8b9516203a597c395041e0984593899d89b603fc4ce450187ee2cbc2804b438516288215cc2b906292d061948302967f106c28a4b37866e13c425d84a08a73165429c4b338dc21e4a4ccc395133224aa087c1f5021d2c9e107825e94e70a2c1c08a7296472b2c3b14ae38c8a147a55dc36d06312a2e58e882a92db285450f48ff856e))) (q (q (ReplayFast.packedGroup 6 0x1194510820501c6039c29c856686bf284c52e432b8656023a1a5c1fb006d0736426826f10f9023e14580430ad218e454a8a21143e08ac4264037806e0fe40878037039a080c0dd808f050a0d7c1c483e0843f13e408b834b080e0d82047c2850d861b1c3dc88b5011e0e54050809d043e12261c082850ad215cc2a3805f0c8a24ac102851d0a36119c23285670886129c29d43f9891222e21c4c56914262b741fc87f086bf0a2c3f8846907f228842ab822b0fc2287c31c85470ea62c6429583890fd2136c1af43f988d215a42b985470c8a1d4c58c852b0bea0e243f484db0fc20d7e08b835e87c328841158a1f04af2d4431c421f9442038c10e822b143e18e450985470ace04cc49580b508ca14e2047c3950d8e1b0c14583810ec62c8c2b48573094e12c410f8a130a8e19142b3813314ea24ac28e8437011e16541f585dc845f11fc28e4037808607fc01b88cf117221fc14181490ae2166c2d18a13074226141b287f5169604ca01bc1ff006d06b626d8514806f00dc0874077887e0c0a01bc25705160e0401b8077035a21f45888575146500de12b828b006e06b414586ab0d5e17543b18557013621ac1c183f9150a123c28a41ad87c22a5201bc2570516010c56981ad0f7220fc26385690ade15b41ca80af0292028c21f8a130a8e16842d88131038203fc13c8037045e128c57840378652038407588a7070629ac09183f9132200da03bc8b7095601da2eac5690ade284c2d08b110ae305242ea455785060dfc0758128839b010c44681cd0f8904761c086250c91043e08e882f021e07ec0fa860b100d0476021811d119e09a446c411d823a07d40fd85568a0f010c28345578aae010c46088d510b22b44222814916ad155e02182690a0f213454888ca898f010c2ab888c8093012428342b38566070208ec4c70239155e41f814916b1131e26381ff1671140e2b58a15144208ac50f44c7808609a444687c503fe0732087c10f098e010c40a8807101e20bc40c820703560a242b88a94898f043c08e43e182922d2212bc043119e22343e2812f1099047608e8b53113104760218269111a1f144268287017206ac12b410f83ea07fc59280431672043c08e8269039b010c58e88ca828b131c1de411d84d21f12087c269111902ce04d8381051602cc3b1404585360a5c1a14043808607dc02240818042004c0564045821e010c0228081041e073447d84bf099e113c08e80a302890476021810f041e047450888f90bda2cbc497818b0f25074e1ca8130839b096402241458f4e2ac40bc8b2e823b083c1f080f5023a02b412f8263036a0732066c4d1070a149a049c0af0571020646f810f1212028c087804511be033412c89090a6a02040498195031624ec1ee892e812720643c988211502140a040c8df021e011406683870a46096425f845b00860bec0e98081028a09f40498075015e07a44a7855583162cb2066c8df021e2424051810f008a09641c38523097e116c0218535019a02bc4a88a47028a09f42aa80d306360c04575829708ed15562aa85570ad62c3c5408af4948f23e4508c1210dd1254608780450a6a03340578259070e148c25f845b00860bec040814504fa024a01dc03b0c51024e0498aeb002611da066c0cd0aaa155c509856b14ba2c3a049c093015a2bac010847681030f84040827e92132164403826d10f9237e0228863898a2bfa415c383060d1ba64c6803d047118762a386488c172a44415424580de07ca0bdc17b03e5052e5488872808b01143fa810f008a21fc143804302961bb4374820f165e017c2b48afd123a09122c8c18d121109161078a3b02f2078c55783bc808b010c0fb81fb0296043c04a8045021e23cc107824500be291a022c20f021e0114251820f00be18e450f4045808a08ec1eb85168297164402181fb03ee052c087861d10fe236441787f512a201ec2b488e1142629741ca80af026203fc084860b11d9187608780950c3a2bb40878a91072a20ac55c807b0ad2237c5098a5d026202bc07f810911d2182e15b83270c15187608787a710b2201c03d8a1110c516462c8804303ee07ec0a5c14b11b220bc13688f68297043c10c814b012a23cc27183950c9218ac32586510a8e02d42b58a150afa04c40808a470d5a1aa41458a210ec618442b04591808607dc0fd810f0b2221fc46c81430fea23d44a883950ad215bc509855b14ba04c406980af01fe042418d832111da238415b860a8b23043c02181fb029602540fb8a8d14f60e54087814b100e21ec431840f064201540578a810516010c08785690b22187431c8af70906240411e824108c609f40a381f302d2065a546c10f029602545088a7b9502291e2b48a949423043c5238a810516043c2b486390ec62bdc480851d01360904193843f08260c0a305c3970c15269e19982a31485263611c891d02c525fe27685308977083c26484bb151d11de23a847707792556199838305460d0a4a9c3af08c12546143810f0abe2bf4584432b8a8e24aa122c20f0f4e091402f832b0479094e1ca8a7504a604c24a7cb33103125362b58984928b03fc0b4825e927b0f6c11d492586520c4a1f0c91d07c208e248fc4a315f1017e1ca8a130a8e017a48ec23907be08f247ec98d0a3d078605c81e115b923ee11d83db0089239e2a38a7481170e1c29340438116) (ReplayFast.packedGroup 6 0x1c1a166c2cd13b20b1c4f44337858a243a166c2cd05a6275206fc33901bd0cd61e983d704750cae527852685bf0e3453c427b870e0bfa12ac3db0be1037e10880de846f1ccc54d8738839b104c1a2823706850036006800b0189071e08480f6838301a401e808881ef0e3c07b813083530e2c1cd417580d6018c0914145847a126c48e84d4828717141cf412587160d4a06dc4b90289033e209816113220c0a02ec12500061d2c38b870304d209bc3ac8781072a049400186710cda1d2c0a181f500ba03b43b785570ad2284c06d405d80061d2c38b872902921dfc3c18445144618e432085470b4214b40e284db013601744e080cf08c20edc1d7851514b20c9c288830909b1050e001877f0cd619bc101873b0376050c5368782828711a4141892b0c9619442b5857d0ec6288452e808d01ce038c05380bd083104fe31d83f512e904b6517851c824b000c381839503fa1ca40fb873b03561dfc234874b050204943ac820704f6170c2cc857d0ca6169c298825503bd04960fe81f700061d2c38183950e521cec0d5877f08d224ac325864f0ca209842d4857d040a077c4a2813080bb17fc02e850e819f0f441ec850e8033006406783bc81bb107c28a401d94ce005e00e80170189033e4ad8021018902561c28342811f132c2e94037827e07040964003800629b401b404182c226440b3882a80070cac0208043102a000c28388cf04b2010c46588cd081a0e1c29184a3011e231c27089030c9a150c28540038086141c467884d01da2314541856914261f141ca813101fe010c4268afb01460a1c07688c5150615bc2d08921111a071c0d4827f0da61b5c0a18002811f0f6416f404180820cac04780cf00860732047c0cf02920254101826f01461b9c3f98259089e116c0ba843f035207142cd85a30a8e0e840478a830249023e516827f042a023c0bd40418656033c020803701ba09a442c40dd81da21ac2ab856914261aac35782030f4e0e5406dc13101fe050a020c32b019e010c0a4809501da099406e826911a2028c0ba80eb125a06a44b7827f0082036c07e40dd819e052402182650406028c06e42658bfe058429040dd925a28b4040814303c2047c0bc85551209000e02188c1109a03b44628a830ad2284c1c385230006037402187c5153625744634143828607840bc8264806f033c01b832b830e033a16fc3970aa2127212ac255026109e6278827885b713c419b835a84f313d422a426183560a042cc4223850a147a104c0af041105ce0b98395150e267413041d58b3a166411181c2815315dc2bd85990b5208143eb81dc803f02a40ea4019803e006406240cf84f207d406742b3842a098213cc2791676033a150c39112fd09e60fe80ce824b235c4728607024909ae2618a2a84cf15ac2ab424d8aae28c42fa422189f21452076c38514d1033e06780ed100d05ee509854714ba24ac057817a843b0a5c0408a4482eb028c0ba420981fe136c231826682f7118c0f9414389ee0782076c1f701d9049653588ea819f03b406781f701461e4c0218815050e0e1c12c8523087e05ec54181251042130c416822704d6071440c81430b3505ee12c843f01460e5402182870ad215bc50985470b42297409881c7015e06a40a18819153609344138531072e118c0bd4143872a284c09880ff14ba02bc2a3825908b60e1c2918143105a017c481849f104e29ac26b414384b2116c22783870a461a6434b84b703c22cc423b817904cd03b60a180ed019d07861c382590a46113c22d82de82eb04fc1044143819e115c02181430f8a232c44681ab03c1050e0a187b9101e028c14380cf043a2a0c4c28125114e0dd411386c90d8a2bec12c8523038a113c2cd817505b50876051813f0ad2033c40786c90d8a1ee412c844f08b6087445b826b113205d402f82150779087612c845b089e0e1c29187b90d8a12dc5638175872a284c09880ff0a8e29d454084db113205d413241438356050c2d385770c960a1c56e87f108d2077c0b4821d130a0d943a9421d8ad2159c10282070f9e0a8413041438146050a104c0a3050e04940e0c227043a0aca09fc281027d050e143856b0b3a050c2cc40cf812a08040674143824a08840e040cf84121fd40a1809510fe23d406781f71171086e030858d07e5033e05c835f019d082604a820108e207dc10441978516140a09fc5690ade159c2d0827904360702087c0e301ce14fa04ac037105e0254403810f03f6182a087c13f101d02563c981f503fe2a2a047c1790779015610a84b9066900de1a58037021e023c3fa81f50086233c43f8149028623d4141839504de23dc02a81c50b36167c2d18a130a8e017c2c983a114ba04c453a892b04fa049405780ff09b6118c0f980e102d214545818b2a80ab010c467887f029209bc47b83950712065c53a84db0656238403d83e100aa02bc04a43e183c6295a1c4c43f06360c8423f88e11256192c2b589850abe0dd452a4095832e24ac231847d03e605a404a432b864e14442ff89b0832f0e5402188cf0506192c32786510ad6156c2be812501a604c407080ff1605025606981970b261562047c34b006e07d4087809503ae0cac1af808e86570e041958a950ad215cc2a386450a0e0d6453a8a330946136c28888f2865702c405a828b008621ec42686ad0d52023c195848900be)) (q (ReplayFast.packedGroup 6 0x66c4e1806102d900ce17d81b905ee0554016829b06e600cc18581a713fd00ce17b829b005a06e41b98249061a0b1c49b89650066023416589a1024225dc06a80c902aa061c01682c1051a004c0d086291366273409b81db04350b2e08f802c858f00b40d38154849305540168297049106e617b81550192061c01682c100260a5c1628a27034218a44d589c306162774186895903b60fcc2c489ed03720b0e0908970819300b40aa82990192066c4e240c985320a3c4d68155005a069c4f4811f0242264c4b980c9143a06e2147c155034200b20aac01300360b04044802c8287050c4eb82c513ed050e16482c313b102ce0a18642812b130c04a402d85320a5c0164095852e0a6c04a4045851e02cc02282cf05860b440aa8299121e069c4f44045851e055402280b30532279416382c51226069c4fb428f852e01144eb8299052e27540aa80b305920b2c14b890b0493069c4ec415581660b0400d801301120114059815512260a6412482c3121d092614b890a82ab01140598299052e055417a85f9073e0b4416589d482ab02cc34c807b0ce101161718155008a1b720aac2e306360a5c18385f90ad628545a18763143e296c070809b094610fc4158667152a1a94124869502aa08ac368424986360b8c18385f90ad61d8c04d8a1514b610fc5a18297143e20ac3338a95078e00bc05982c107660eb414c801b0026061c03d8089121a244414782c50b9a246430a842d049211ec224891a860f0e041a24305827604f42cc42e386360b8c1cf85f9142a296c21f856b0ec6026c2fb829706520c1c1b6830503ea0c5454a82dd0ce90c5614c83af0d050c161dc83b30532006c01080c508f20c62059c0b3008a1b74171c24d0601011614b829b14862b3c02240b380ee0e7c17182970bf215ac50a876314b6026c21f8aa4808b0e0c0224077863601dc180824d01661b72180c67100861b5a03bc31b052e0e3417e80770bf10bf61c0839a85e7045c32342e385321b64179831b05fa192c17183c108c60e3429742f38db20e7c2fb85f90ad628543b182f314b50bf618d82f5852e01de2b58a150ec6296c04d807685e70bcc1b68299075e1a1a179c43f01360a5c18342e3852e114c180843f05c3026c53940b3852e0a6c1c18343074a0c04251843f01650a3e19f828e85bb0a2422283790a390afe021871684e711fc224424987ea122a114c2d313d5067644e84e1112d053e49982c5126101c61f4841680cb11a40a84047864602e4018403f851211141c84031871e0de44ab4029871e0e42013c42f00720fdc2164011804e00a4008402d80ca27ba013c5050a1a00440138031030e0b041fb89e1140e27ec0d38065122e27bc0168071134609242ec8a61137900c618d81a7057d009e0088027005306744e740278052009c0a781a70021009e2868a07004e00c40084027858201c44d182490022061c01c850504520f3401382ab067609cc2db85b50c4e161c1d14027804e1762014c011034e245c17a89390a0a14340088187140e0fdc01482c114c226f41148509079d00c60d189bc802300c40088047007e0fdc17182c10c0a053e48b89ef059627ea039cb2d03160624482401180620044009803907ee0b042168073057e053c17084f106ae11cc18b83bd091e06dc006414f829e27ba039c03907ee0b0420a403180720fdc160842d006201cc24982bf922e278416889fa80e714141fb850d007200c415f82c1085a0aac1c18917140e27bc0398071139e268c0c58249091e0b7418d8305084a26f401585d885bb00e4155838307ee10b4286850505c6123c4f389fd060a01c40398425133e272c1db89b10316176215fc2c1085a245c16581a5865227ea032c917058e2782018c03907ee00c403283d7029f278416189fa80cb10444f7403185820c540a7803905560fdc216850d0a0a104415f83e5138e27d449a80651336092417981a505ba00c40c485d885e70e0c1fb845905c60c120a7c315029e109416e414f85820c541f882fd0a1a141423881bb08220afc1f289c713ea27cc03283c70452266c0a7824905e511c6160823e85bb0b744d743f188220afc4e38189084a26ba18ac2c108e200e417a82ad07e22b6c18a4471858200e4155838307ee10b41eb848f060910960e7841287af0b9c0d38414874712d41d185c887a3268c12489ce877f0e3c1ce804d14e90d161c6839c847f005452f4127871a0d12033c383068500ee09389bc807300e41eb89bd0322062448b89cf084a0fdc033818309f20b841ea83d10846175c311803b15760c1a093c191122d00e628683d707aa049c1df850513c2281c11f89e1096626f401c850902a508fe4de8a0700720f3c2c2828e824f1094211850d07a2148440f842110660f54417831d047e20941c183490686038419983071052026c1c5837b136a049a11fc521105e0ddc26d82de82ab055411f4461841e174a20cc45b099a149a1fcc1ab12be1d4a1ecc283025106de23a81b6876f00ac4d843af872a26921c8c37914c9013e1c6804f07350e26144851a86eb0a1c095437181f22c220a0c1411281037e07780de86bf02e40e44237846e1bda1aec38f13750cde1cb835c815b0dc418c4015802a002c056425d84ba0d6a166c2cd12160cdc48a434b850e04a21a2ca77073903ce007821101e6263219cc6fb1492) (ReplayFast.packedGroup 6 0xa441a943b98816142a154c0e10cc903c607882a900490ede1ca85c080e312b403842e1954e10fc1708308876b10fc553435386a617ac48143b380861e0a1b3c919031627421a9c36706ca13841a9439185160e421d6c4830c4224aa1d2c39507470c8c4db41db945a076a13cca2d04f10b0e51682c2843728b410d40db945a036a0f0ca2d03c106e651681b8836328b40d8419f945a067a061ca2d018505f6516817c81e328b40784171945a05c20b6ca2d02d9053e516814e828328b40a04025945a00921bec5c504450dce0c489d086db0de40104357864600fa1a1ca13052d0cfe30789028657284c2a381d30cc629d212ec99504b90c5e207807b05b10c5606a80570a6502fe02b808d017d0c3e2e18498842b13cc10a8262802314440088516861b0e3431e430b870e106209ac395026900de143803682ef0ed40bb4307863e0c8c40e43018666063a026c39f009a240a069c0d30ab617f41cf42fb864609c217cc33100e10bde473856885eb038458542e3946e06a2168c1ab08d21692167c289088a0c741c842cb886e06ba163c4d10b150b163c084e30eb10346068855d07390b0e0a0827907ea0ba215ac39711fd0ace1be85be85370c7c1cf42998aba0342111c37b14fd07560ea8222852f0e3c556428d8146238c51c4229871a0ddc2a085f4831f0adc19b41378ad628545a18a250a3501c61bf80eb026d014e1e18053031e08a42a6807084f70904209882a84f310ec1ff8140849316bc0d7423986ee0e6a10ecb430ac21d8a002c0051555086e002832a81b7001406d41e1800a09e20edc00503c106e600284ba8363001423b4177800a05da0cfc00508e5030e00280c281070014041419b800a2aca0bec005150903c600280f082e30014225416d800a11520a7c005149d050e00281b0828300141de4025800a009204ac379071a066a040c38d0c6101de0b7826302f901163ee87c1006709343e9402d87f6067c58f402384fa08e200cc49b0565004e107805e800b004c0408675000a00b414b837b008a19f422f827b063607d4032865c802700140fa802d00260e34040809507720ecc1d682990776006401986cb06460dec02286cf073a03b42fb85f915761afc2a3856b120e155c011403387660ee41dd83ad00320204002814100660c6c03b4033810200b40a0868d071a00cc0998a130bee29ba0a0c02d02730c8c02dc37b00c9004e016801301020014377832306f607d403286cc80471aec00dc38d0ea5004e0dc80130a0a020401683b907660eb400d83bb004610ac0c0801906f6050c0b6838d012a0a641468297064610341ce8a0913c627c44b489d10bfa0fbc02d813903b609b42a2817109ba11941e48a4c804707f4002402186460192009c0050046006c0098021029e06e40fe8140837307d4002416d87660ee41dd83ad003202040198966829f053c1d983b907760eb404a800503ea00642828299131213fa0a7c505010200141d983ad03fa07d4215814f0d261b2c2068a0a829f0ecc1d6800503ea02541dc83bb003225ac50781db13a502060ff8005805a0dec0028081043606e418d802d052e053c32a86790cae01141c7867d043a19d4206839d0bfa15141618484829f09240a74155929a17e20a7c16d029e0554346424983720c6c016838f073a17e42b585f7142605b456e824903f60a6a0b6c21b005a0e340dc831b073a17e42b582b50bfa1514002816d01020a5c4c286b50c6e0b0e21f8a34856b2614348429b8d6209c61c689b6800b00b40dc831b04e203b414d837b04360e341ce85f90ad600144c28682800b00b41bd831b071a0e742fb8a1305320efc09884db01fe0d84002429f832a064c482429b86f60a641c686550cce0e742fb85f9075e15ac1b68557120e197a138c1b9063609c2147c4270a2909c60b6802c849319744c2869e843708040fb81b9063600b41bd821b0cba019433a4227948228ca0b6c14f071e0dec02289b502d9086e1c6839d0bee17e42a3856b14721ac43a9869e8373025414b829901020f8a0d3c38d1375066e2a0851c812b02540164163871a14a2096c12d125502561bd8463009d01de14c82970be60bfc22f80770de100ce0198674800b025428283ad0046004c002816304e2086407e816512f2089c4de41638766008c00d82430306046c1e84005853227bc00280230036004c01085b70b6a172c2c1816303ea05041e289ce82c70a5c4f08005075a004c0b1829f137905b633e8a390d710556536821c829f011434741438d2619fc32b8b1d0d3504de2ab85e7068100b6016813708ae017209bc219060103262fc8a150be903162658a9680c3136428b40338d1a02e4365402d808a1bb2002c02d052e05540648005034e050a002c155005a069c0648155005a0a5c50082c5000a06844d54005800a00cc14b80c914020b144ed806112b20a640aa8187005a0b04009829b037e053c31489c305f20dcc18589dd08fa10cc0ed83ed0b760fca002c0c9052e018450082c512b2016c1f3802d02aa061c14789ab026e00142c08583056a032414b82c502aa00b41a680c513be0d4408f898e826f0a5c01a82c2818b061c14b80c50336270a062c5810b0e0ecc1dd860913910186500801b0042031406482c5052e018418789dc80c3075c019829701920b144ed83e7005a05540c3847d0866)))) (q (q (q (ReplayFast.packedGroup 6 0x128c0ff81fd06270654044c307071a02240a1839d017217e44b6881284f3273c0c68a00849f0dcc4df40d186f60e3406883230f2a0f9c49540ab9426093a044c30706f6108c0a14069872e29ac5288313131616ac034836304f202ac04440618c1a018210ac3df06a50466288851507a604620a1c78d00ca1e52035c96100d60af41b04119872e14541ad8997057610b200cc4f90a2214541e984d907620064561821480f304640a18078870b0a2c1b4c38d07d90b1e1c282c684430da411c421b870e086a033c4f500cd02ae0558302843f087c214822086230ca418842a586520e5c15b8427054a05721d6ca130a8e2974573892a822309343c4401f822204541d68143003d114e3a68771049a1e1a228c7610e8a09343b544498ee2019439b4425863e27ea211c38f12ad011e4068791104a011c4114337875a0cda208c43d02810d9e22e8451028106560ca836685330a641cf42a7883a108c0a040db857613d41b040678666036c1a982a700cd102e056833687ff045c2c743ad822a0eb21f9c4e708490d1e1998383068d0fc625984a90f910eb60888024875729b402d436d80be17da0cec10d0aca00220a5c3c70339016e0a5805b03be23b41b681fb10f228e42b48a1311660a5c3f7436d829623b40ef805b07fe1fba1a1c40b0759016e0ff805a862b0a0c095405b83ea052c476814b11e2077c191805b1165095e1d58a1a804f14440138516833b0c54224414b833a07ec0ef825711d207d40a5425783be07d412b83230fd60d7443a42738b5e109212bc379071a0fc41ce85f70bf2284c2a3856b142a2a543b18b4314b6287c3538875013a02842218441077e29740e9892b092a0fac05a80d5082e10920cec19d068609cc47581df0fd222b402188c704ae28a2139c1df03fe09cc3db835d107909ce1bc828b071a09cc18d831f06da0fb41f987df05c21f521b6c7ed06da21da1f9c37906bd06161948aa303090fbe43b84e310ad0d0e0ef8343115a1fa40ff812f10e50d0e1a181de86db11c414b434383fe0e341a1883d06b226dc251831f02d622821a1c37906860c7c139434385160de41a182970aee15ac50a8a390a362184251816a86871f543d2857902d509ce1ce89b70bee0d0c3d24251852e284c2fb838f0b8d077618f89b6833b077c0ee800306da09cc1bc8323163a0efc128819c84e70de4457835f0fd509461918379071e011c1ce85f9142a2ad41f741dd83be0db40ee88ad163a23a20eec1df06da0e54282837904e610441f98289115e1b8c05c8297035618ac2bb857b12c6166450a85a908da11ac24b851d03ba111c128845284e7077c1b681bb04e60f3423b88af119211e614b81970aed11de1bc839506462c741ce888b08eb065c2fc427385160de41ca8475115e1b8c46980b9052e18ac2bb8a130afa13ac2738a150bee194450f8a5b073a14bc1e3827308660c5223ac379072a0c8c58e802902a200c41df839d0d82225c221844108ce02c427385f704a6165421b4473955a11c651f8a38832b06542c8445985120fb20cec8b109c6067222ac38f0a920a5a1b6c36d0fd1114e27785ef08310c5630a843685230a4418a40bf852202fa10ec2910439043e148810e80130a44004444b852214fa003c291000d10de14885dc884b0a442f044198522177a20bc2910a7907be14881ee85530aa45a140b38166184220ac31b05c11046208832310e9104641e806510e90ffe1c788f1074621e21b6c7ef0f6e0db43f543f3871e011c1ab883c87df0fbc45843f18f4a0d5c3f543ef9466222a1f6c61b146e08e21f4c01b07cf151c12741df83be1c021e8c0bb079315ac1e8424f8bee171a0efc24f0efa29b40ef424f8cd2077c0dd824f0ef20f2439c83e588d2266449f864b0ad619442be8a5d017a02ec1e8c29105160e045a1812b01aa00bc2e8424f83fe077e1e487390e4e06ac1ca83d10ef224fc234864f133216a40ef816901fe1de439c828707f20814127825f0ead0f8e2b3820500bd0f461e884570ef9094e509854704a6159a1e8c72705120f2439c81ab072a0f4450985470ace094c102805f0ead0f462fb85c70eed0f361078633078505ce107817287931ddc1e6874907921df40fa8727070e0f443bd874903ee09bc38a43d1850603b429281f70a461db421f8715094603ac2ab81490ade15b42d085b11302070a1e4c1d70cd207d439383c903f61de21e6c77703ea1c9c0eb866906f607ec3bc83c90efa0e1c483877b149203dc16f83c10ead0f26148837b050e0b7422286390c8629cc50983a1014a074c52e812901aa02fa1e2c2910956015c5148acd0c86035407383a1021a1d8c30b8562878715dc3258a7503a60f0626d80ff0b1d0a5604d8a9e85270c9c170429185220dec14a8293071a01621ddc0af08c60eea1dbc92b14ba118c1db4171883605c21dbc0af14a10dae265866480ab036c287842100aa05021a9c4f509e20502148c66f06a61b6c1488a6b0dbd0a461a986db06d60e0437580ed05221b921b5c293052a0edc2e0856906d615fc3448add130a1b1c0fa86ac876f0e54344435386fe0edc2b4855706a50ede1db868886a70d4c36a415d856e0c9c0ae43b7852a0a4c1db43bd864e2a9a1ddc31b14a10ba6297846304950a9616d82e9054a067a1a9c0430cdd0bf62fc82fc85c70de41718a328523) (ReplayFast.packedGroup 6 0x7fc03c8379035217dc5098a9b0bfa176c2fc8a150ad60a2c319812b14b6287c0fe820f013610fc251880b11361ccc54c882b11260a7403e423780f20de40d485f714262a6c2fc8a150c2218cc1078894802f0a341508017051603e41c78379073617dc2fc8a13142a18cc28d820f0946285c11b42a785120e3c1bc839b0bf215ac50a86330256147410281bd0b31005e1c782a7002e20ea153c38f05120fb44dd873685430a8415381ff0f350a9e1c689bb0ded0a8637b83790f762a443cd8079035217e431981fd041e1e3413687b08317015c2b582fc80af015c0c58128851b0a3415088bf0e820e3c1bd89bb027e01e442242a185420a9c4588b3506f60b7c44e83c101ed0a9e150838f06f60e6c2fb8547054e240c03c42a7871e0dec1cd85f71426004c11bc38f046e26ec41e8a9b106d0a861bd838f073617dc50982a105be074c26d80ff0b1e2a0444e42a1858e0dec1c7839b0bf215ac2fb8a13069a000452482df14ba074c26d805701fe163c44a86bd033a20da146c28d0f6e0dec09f87bc851b1bdc00081a70f3509ee2fb8a7c833b0a1c1ba809f025200bc0ce4279956a17e212dc6f706461eea127c5f70bf2151c50a8607106e288c44f424b9472210a11ec9bb10a508a61bd82df009e1394274846b045108be50a856b05161d8c5a1851d0136038421f827a84530e344dd814a82cb0cb4170414b871a0dec1cd85f9142a013c14580950a360c140a540d783560a1c1bd8a7d009e0b7c04a85f70bf2180c23584ed088e159c2b5830502ca035c094421d8c0e226a10dca7d0bee151c186421794fa016a10aca39110901a60d58068841b171453e40f1870603c20f8c8fd038507561428a1503a9061631a8184801f003c005811a836b06d43d340d981b20e54481852d021a1374106856283a3083c19a842b168a0fdc02541cb8c5a193a0dac1490f250676072819c81df116c10d402581de03d4012413d827604f42b341b389560a1419f412d88d204b20b1c163153504de1458136831f240c0c7415b880e02bc0ad418f83a6297453a80d5017a138c0ce418b81aa08720bbc38d0ad215ac2b985470bf21914495822f0739059616f85c309ca13a40a141638afa19441504155836a250a0a7c27d0479050e2cb8418827f138416f411f945218e450981d3078a297208cc31b0ad6018a06dc155073d034656c819e81970adc03f4099898a144203fc397075d01f6190831680f300041d5406d88760b0a035c0c302ed01a6143828c80cb064c29b40638c9615dc1db4053829e148a023c4cf0a4100661698052800307d40ff8000802f0a2c1f6400194d607f40008a3d022e28f420380cb08020d82000c017000207f41bd806d00320adc03c8195031a047c043818f06c2011c4c589f9164e059200cc42f04f1005e5368019000207f41c6806906f6018c08f818f06de011c00b811905ce0b9417f4063872e0adc16d800103fa0e34034819500e60a9c0e881cb087a118c03584db07ce058a00cc00103fa0e34034802700c6132459b8019167a047c03280db06ce0f5c10a4079856e0e5c0fe813f008e063c1ad81170a01011e15b8001015a092c057831b008d01b638c80510e1501a638c83e90e15019659e806880c70dec2298451063a1124032874104521cc200cc9170316273a00bc517031a00641ef801703650146234804e80930c74032404788461c1403286f680731e1c49f8708803f155c37c400183ea07f401c815d056a07c40578463056e0c9c0ff800100a201d40428961153e007c2d580d1031a074454e836f031e0bcc4cb401f80fe007a01cc39703fa00e459e80470c46101c18c404783fa00e459e8a6b03fe00042178a6d00d20c6c023818d03a20262023c37b068a17e450a814300c6115403e403994da29ac0ff800103fa011c0068039129201b4203840100f1011e5368a6b03fe00e451e8117080e07fc065403986f610bc01c8313032a01240a1804708aa12a44094215813206320e7c5db05b101e603c836083830a7c48c411988760fd4243410b816a02c420b40fd9492206a065c3610816096c2028b46811305142c7407d90261844406406390620194408405185de0bac1ea863a8093204422a8796807b1f9451987e6800307d40004039832a0c1a000ca6d0001006628a82150a2d005e24f823309b10006000833303fa07fc01e8119002e042c4aa401789ea00e42164001807a0e5c0fe8089056e107416d8019064e0ad41b38001002e007e172806312c20c0a00bc32700e6073c48b818b1396032c497400181120ad4057815d08c607f401e841d003207fc0688327056e01d417582b5002e00341cb82db083a0d9c16081fd0a0a007c0e78049043209d42dc854b000224e200fc075069a007c028812301fa086413a85b50b72160c2a582b100fa00ac4d7406b856a003408c8a8900d60dbc54e801e803328f456184f90b1e0062044c37b007a07fc0fe802709460f4c2868089085a046415d83f507f60dbc056806b167a01cc0e88a9c807b07040fe851509f228f428b81ff042e06540c6803d039616b4119827e842f0adc0ae8327056a118c17780af00ea03420e0ca6b03fa145427c8a3d0a2e128c27a860d03fe0dec1b38353167a02640c680888133072c0e781c1042e00f45748099066d0636127818d032626a21a9c37b0a2e)) (q (ReplayFast.packedGroup 6 0x2922025c04b071103061c78379018103ce07981fb049d03ce03480f901e615e455f40f386f6003c03480f90dd2083c078c79f14921eaa060c39b0bf2020e50a8a1f094608ba034c069071e26ec0078a1101060dec107800c815b083c01286e8810701a41c7800f1376020c508837b039202c407b8101071e0e6c2fc8a150ad6075c10281fb015a1acc440828b0ec6296c2208599014202ce08581ae815b0dec1c7839b0c3a17da041c38f06f60e6c2fc8a150bee26ec009807390aa184442e406980d2069c3d6406f841e2842034c1a70f561e8c059832303f61ea2025c4a3157d008e5178388801f008c025800f01ea01cc0f18231046a05541ee8520801f048c0fd804b004601bc007811500d2060c1fd85ed02aa08cc57f406f841e07440c9404b83f6012c07c802501f9012e01181fb071a012c29a80fc8097083c33281f9123a12fc20981d10226020c0bc84030095008e011806f01ea01cc0f18231007501be0a281fb0046048c00780ad00d306540ae842e801f003c4c68073042201bc08d402383f6051401180f901f9008e09180fd01e62afc26984c100d205d408a80ad018207cc011819b05760732060c333018203c20bac00f0236263413e8174815b07ac05641558382064414f89be815b0e5c4ca81e9015a09720a2c025041e19940fc891d02aa05142f6804a82ab083c26080691286020c1f081e504f1044e16682ed05190096107811302aa00920bac175048903f61c682a106ee08e407e85f70bf2151c2b5825b043a0e8c49187fe84b7096c40442a18e2626ec4014215842a1e22146c7111376200213cc4030399096e51c871a839b02b455d81cc832717b40ca402d937a064c0c48a01005a273a10ec9230e1d082602782df0392082407b4091873617dc50985f9009e0b7c52e81d3060a10cc1f584e5069e10dc02c80910b79050e1f58a15143e125450a828b14b6287c1828567078e10cc0a141fd86460c743b541ed863a0e720dcc28711c60dd207ec0fd106103be1d383a901dd057615a81ed02b905b658585f8829728ec0dc413386ea1d8c4384073832a154c03940d9850e0dec094406989a613040d840318ec60dd43974001818a0004018837b06be077a018c1df00b601e43d28afb00d100364428a4910bd000600081fd00190006062800d01b229ac000838f006205b41bd81190eea04b4392403186f600041c7805104a21e1c3958673015604cc09880bd0061036600680c510c60b1c1bd814b00020e3c028835f0f0a1cac11c81ab050e29240e480f70bee159c05e854701b105b63b8847310d9052e0a5816d0ee21dcc3b08469063a0d0a0b6c38f155a284c2fb839f063e0c8c46e414b871e0872006c00d0189034630f82dc8103106c246848f08210036040800104b62b641a38b37072e0ca415280d1033e00342d9831105560aec0b683028103096c040800114d60a2c0a581a704921c1a0a5c14b0f55020622b837b00021c243d68a390ad6020212dc00104a70dec125424f8ff21c2417d87ac84970e34028870513761ea20a5c38d06f611ec16f804f14920e6c26f84dd08d617e42b58a1502960a241c483ed09460aa43e6424986d21bfa063c28b018d06162b58a15030900c61c7828b06f20e6c03e80310bf108de0d5892683fb0dec1cb838f03fa0e6a10ec2b502ba02bc2318b1b026507f61d685f6839f1eb4051870883170de41bb87e6825b1114144812c82330c8c22a40c7871e03dc0c581c8818b03140ff80170e62223c19180c7018a1ebc1c7837b073a17e45368891023216fc197833111120e0c09b4119802e1ebc1c78731111e0c8c062837b073a17e453688910ad61d8c04e839108820a2c06385f714262a6c44381bb04920f8a063c079018b005c41a87af071e26ec3984099871e26dc08c8a38806315ac0ce4017802e08dc0ff81fd013208dc03c821d079a0a2c59a838d06f21ccc44d8895064605dc06284cb15320e741c8815100621d8c14e88930bfa11f406381ce843b0a2c1c68379066229f41f381c9009e0b7c04a80590bf209e41f584e5086a0244182821d088609ca0fec099046e0e341bc807904b60e742fb85f90a8e181c55a87b0813308dc1bd81fd00f22cd407b82df01fe136c2c78099113d08de1258237049e0e3c129871f07ce14b426d8329051e109441c4253849608dc153824f8f360e3437b89b706b20c7c251816b0f6508de125828d046e0e3c28c837904a61c7c420883b064603e41ce836b068e093c02d4253871e094c18d82a10e7a22a4158c31f05c2228a150c357059e1cdc170873484a70a2c1c78379073a00fc2fb85f904f215ac50a889b0ec6296c0de8252846f0a9c1c783e7125629d41f5828b06f21a7438f8841064605dc232839d084600a43b18b4304f2110c01780e5046e042c1f9428d84961e6c3dd838d06ae1bda125c1fd10c621141ae874081a30ca459b80d114a108de41b87331522226a0fec8630f7d04161c78379073603dc0e485f9020a15ac1e4808d0ec501f61c78379012a0e6c2fb85f904a615ac0de876280c70e2c4dd4017851a005c3de8063115607f4421807900fa29f20fec73f071e26dc18d831f05c22292031c06300f20e3c11c807d8bee17e450986331536083c44e40638e7e092c2b585f910861cfc1c789b714fa0c6c03188b0802f0a341508017046e) (ReplayFast.packedGroup 6 0x9c0c3850504ea16dc4f68019137a00b401a802b12f2048448b402d82a60f3c1e58a071306280a00cc167033206840d189e1139e245c00c8a00804f001c06b8027130617fc50189bd007606fc11f893880370ddc0ed83b1000e00b40fb80dd083e13d427b83fd1402036400d8a050902230a016c00704ca080c4de80d7005a06240bc89ce81af0e3406b402d805a00ea06cc0dd083e100c500801b059227ba00dc38d018a0e642fb854700361154143874d05a21d0a06bc70d0746205a069c38f02da0e6a019c0330fb9033608b830081931fe43f180ad0f8d031e0bc820881871f2c0a48798818310e423785af0c3102fe2fe85db0bee17a4092851305a902de0038239109102b60648a7c80371f1c00d80c48133003c0884051871e0dec1cd805100e9023e0f680758bee284c0e985f90ad60dec14380d906ea029406a8a13027a01d2044c29506e901c62ab856b0bf2088a035c05100e901a63a28a39108d012e17a864a801f155c2b585f9044201c2003c37b0432001c000838b00d2012c007801701ae26ec384404b801e1bd400782190096001c000801700421ea411482df0f5a136c035400f86f6003a043c76102d61dc2041c095088e0242007c007001e083c10c800107160db41cd400f801e01a410c8007002e00041af80f70212035c3af400f801e08640038082801f08640038017001e0002034c8630097012c10c8007000201a4044838b010d022610c800706f604fc000406986f6012c10c8007000204fc3d5404b86f608640038001002e03dc07f804b00d20cec1a6808908c2163c59384051495022607b810906be1d7c33080c6809708640038001071601a4044804b050e26ec38386ff07da1c22044c06906f608640038001002e023c107809914fa03dc2fc80ff0ad60d2c070808881330dec53e835f0bf21c94396897d0e5d023e1bd825114fa03dc2fc8109142a1d7c3aa86110eb9021e4dd870680d3115c003801704a6086400380690107083c000807d86da29f2034c219000e000400b825306f60d34007807d027e01a43ae407d86f6071a007c35f01ee04243914007800e003c1b88b0702b203e4265814f01f6023c10982110362030c589407386f20ddc438406f8c0e1f42003c00f10c6001a035c4c50a460dbc290850f094205c2007c1f7001d001e003806b0dea001c035837b00de0a2c1c7839b0bf215ac50a81290a3603842518659020a1994391406f80d6001c397406b83f601ac003806f050e1c14222809480df01ac003870880d707ec035837b071e0e6c2fc856b0bee284c00381d706ea0d2c05287750cf6020a035c37b000e0e3c1cd85f9142a0b743b88289071e0e6c2fc856b142a14741a58375037a17dc10c80e505be013c03e814280af0c6c174401380ae074a003c1fb00e601ac1c7837b073617dc003805b00260e3c1cd85f714262a6c2fc8a1510b6217c1918391143e0a2c006c3c70121001e0358073071e0dec1cd85f7001a14140eb834d00de001c540885e800f0e3c1cd85f9142a15ac2fb8a13143e296c14587630c660f1c050809d040a021c42a82df009e29740e984a5016a001a043c38f073617e42fb80f703920c142b3810102160b2a039c37b130a15ac2fc8217013201aa037c4f907fd01ae1bd81fb049e069c14581fb0f461a043d48323073e17e42b58a150ec62d0c50f851d013a0cf41e384a50882013c233803184e6294a006c031071e26ec1bd8031071e0e6c2fc8a150ad617dc2a38a13001e01bc02d80df001a221414586330ec62d0c50f851d04fa084c04d80e1094610fc0ab8241036e01ac0ac8140801b0dec018838f073617e450a800f02e62924039800c80df003c54d817312062172025c7a30f5a0e143d54031871a0dec1cd85f90ad62854018804b13761eaa025c9bb0c221eb2018c7e7152a1e8a007c00f0062012c07c80cd09a20954120404b8096003c05681d706f60ce41c7839b0bf215ac03787730cee1cb406c837501ca03a407a406f86f602b41c7839b00de17e42b585f7142603641ba80a51492075c3aa86610107039403ac1d3017e2972037ca490e4501a61c78a39136e15a41918a1311de2a6c46d404b80de0e3c4dd806f071e07ec2e385fd0bb617dc02580df001e01d4041880911020c8c0348867081e0b5c156807e810701bc1c7803103f6171c2fe85450096003c056808304da03f2041c0750ffe216c191840d0c6e0a640698483087e02bc04d8463131203bc1b18a3480df012c06f800f015a0dec0fd80f101b60c7c19180690fb1012e025838f1376012c00780ad00de0dec42e81c710ed01be10d880504da215a025c00f00ea012c0fd80630fd6028c19180d280971e2c3d5804b04da1e7a034c397010e0adc0618a62809701bc007403180d2003c10c837b01820cec07c8083071e0e6c2fc856b0dd2083c025867b0e5e1d7c01880d9013e029407b81c902020a4405b404b843203e41bd838f073617e450a833b00960dec32c80c681070dec38480830bf229f408940c180d20dec0eb80c1071e0e6c2fc86030ad600c4079867b0e5e1dd406c80a501ca03d607b80bf039103ce1bd856b00622854145863314b6081407981bd0b8503ce39286110e59030603487090e0e0a2c124406980d203e400786e9041e03cc1c780c1137603d2089ca6b00b503d6442885f06f6))) (q (q (ReplayFast.packedGroup 6 0x64076802b06f60e3c016876680570e3c4dd876a80330064008800f071e1464143837b14d6020c02d4019805600441c781dd06f6003c00c8789027e044a00cc457003100ae00c820100220e3c0ee8007001e03b43a8871d004f01040a489bc803300640038011005600ec1c781dd050e0dec01380d30736039c2fb85f91426151c2b58375013e0124339818f03ee1cf2024c011071e0774028403f94d6077a013c38f03ba0dec3c28049004d00ee1c781dd00f500ae008802b03ae080a015c38f03ba0dec03a839a804f0e3c0ee837b011e1e1200cc011071e077400780ed00220dec1c7878703fa0e742fb8547007201d2008c01904020064008803f004e0dec015803b1466190c1d08a3900ad00ee01f81a70e1100ae003800f0022010400c803f005600ec383838d082a26da01dc00f003200440038041005605ac213828f0946287c32183a114721bcc0c68155080a02140fd81808057073c3fd87990186109c496828f031a00540fd816e804f003c00381650f95004600881a70df900460038027002200fc1bd803b0e120c7c015403f88ae006201dca3306fa190a008c01904020042015c2710e110046008870700761f6a008c00706f6006401381fb00221bf43d980a3035600da008c007001e009c00c81fb01da0dec140801109460df432185a30712073c06184910f7d009e3e0803b0df100660078019004e00ac38287f914e210fc1de402b801e009c00c838d07461c2420a803e804f006400780ed004e1c143fb837b147215a42b585470bf2248c0d487d1019a1faa013c00f0032009c1c6828706f60e8c03081df0056012c4d3406186f606a42fc856b0111015e13786f280570e343a981f700ad0066015803d071a00640fb802b007a0dec125805787461bda01ec70500770c7c13840198056009c00c831d081e034417d8708805700ec37e4027801e001c076802b004e09bc0d386f2804f0e341d1870680330e343cc82cf0f1d003e00c800f000e21243928027007a1e8c43881fb08f220ea026c63914b500f622b8027801e00643d18725071e001c424886d0646009c039887102320e7414280290bee17e4220884910e22854142851b0ad61c9435181330252028404e80e3044a00ce5098a5d0166159a013c00f003221b400c800f0e4a0c8c3d1838f000e21241bd828302320e742fb85f90bfa151c2b58545025204ac07180e7013a009c43785471426006400787a30e4a1a8c52e892b1246042c2328855035e0f8a013c3870f46149421f8a750066121200dc38f06f60e6c2fb8a1300d500660078019003601141c780070e4202ac14b81fb0189006e00c838f06ee006c0078019007a0e3c1bb800710a2213c39080b7064604642fb85f90bfa03142b585db077e013402b884b03ee032c3fe802700d1015e50981d3055a0d4403f884a807b0064007803d008a0e3c1bb80070d42214c427828b01561c84191839d005217e4220856b142a1d8c0948a1f01420274072833d00b2297417880b5089500f600783770032011401e40278646009a022c28301b900f61c78007109e1c84191839d0bfa151412c843f090a0efc019c409035900660078019000e1e7412684570f59006600787a9001e001c3ce83770dea0c8c2ab856b0bf20d12007c007001e0064019835d000e003c00c80330e8e0dec3b980510ee2115c3ba8a3305c6018402d40338dfe0dec3e18a390ad615cc2fc8645007a00cc22b87e280670c8c1a2401f950218e200cc00f000e0064022835d06f61f0c3f3801f14720d642b584a30bf205ac1c6839d063e00ca022c37b0dfe1dd4022805700c20e242518011010d01861c786390c86284c2a385c514ba24ac1dd839c80af1dd43a3828106f6016c1c78082808b0e3c3ba837b005b150416e401988ae003c00c835d003f0bec3f14019801e1bfc02884570ee1003e02b801f005a00640308063001e17d432183a11471003e00c802d003e015c030806300ca003c022821480cb003c3fd406386ee001c0318065008a2612032c3f106b1018e00387cb071e08f2030c02d000e007c0384057805a016c00f80570716001c04c401f8032007c0b5802d000e109c03083df094614141bb80630512146c31f85e501ae0ddc1988a01137a01941a040638032007c016806301af0a9402d4063800e00b400c801f051e136c03187090ea20bdc2ab409981321d4422c874e80af018c02d402d88ae007e016838f003226ec00f402d8032007c1bb82fb130a15a42b585470bf229f43f5838d00ae26da00fc007003e00b403d4045819615a2016c28101b9007e00f85690ad6151c2fc8a7d03be0e3419382e88033001c016801901ae0d7402240d780320ddc06b4019805a00640038071850e01c41c780dd0e9e0fb43a8407181321be2016c01900e2115c00380d906ee00b414080db001e037419187f681b30ddc37e8745050e0362038c45700e103761bb80d981d6034a038c37700e2035e18f80da80e300640038377071a01c41cd85f90ad6155c03dc0510e9901c637c800f0e0d00ee17d87d8806b1ecc01087d8805b230c3a283a50f8100661bb801908ae0a1c0168557049a03ac2b580d30bf200cc14d8708805b001c015838f073626ec2fc87510e8a285448080108057069c37c402780f6103c16b401980e2006200dc39b04ce17e200cc0070036) (ReplayFast.packedGroup 6 0x7e50a859d0512147c48f81c2803709cc05d817f026900360018068801700340fd8003010a003400f81fb001600e400d807304d209b402a88630061006e00d805c803f0214006802b004a07ec005805d004e01cc02c801f14b5009e013820f029608ea013c039006209bc00d8054804b07d402781fb00d210fc22282590055006e01281f8801707ec00181f5001617fc0b081fb0036013c0348445011600aa00dc00b00aa07d42ff815f02c225ec1158a0c8017009c008802b03f601a40fa804f0072002c2098147088a296c32085a10a8a071404d83030636121420783270035009e12c800b8022016421f81fb03ea24a400583db0082005c12b80810862009c0cd81e902f60132020c07d03ea07ec12a838710c6113c2918053046617b413f819503ca079c21783270571009e12b8081033607cc4a18182801b009c006806e804f07fc041400d810a06ec101808500e201b40068a95010d00362b48011001a010413480650652009a043c45700d502160fb82010107000c0384081874e254a009c64b0ca218ac2b58a150afa1844009407f870206ca000c001036901f600082be80f70004162405d80020172001c001000501e600086a880eb0004335407380021d62038c0010e7501be000883e80db00043dc406b800222e2034c0010efd0196000889880c7000446c406180021dba02fc0010f890166000870280af0004426405580021d2a028c001119d013e00087288097000442c4049800221fa023c0010f4d0116000886a8087000443e40418002203a01fc001100d00f6000879280770004417403980021c5a01ac001064900c60008780805700043c1402180021fd200dc0010ec9005e00083b280230004021400780021d641348716800300040fa8006800300040ff80068003000400b80110f76006c01087f906f20e0c1c6868b000e01e4018839d024e00ac2fc84ed0f8e2ad43e8403186360c7c17087d880570a2c1bc838d073a054409385f908da11ac272856b142a04dc0958a1f065e027425880308043006c0088001002e1eec1c6837b00421ea40d589b7007a028c0dc831b076a1f62010c07904d604fc3fb401b800200441c6801b0ff2001c03c8a7d01920f9c2fc8ab500dd006e0008011000e1f8c1bb8079145604fc25187f7160200aa008c03b0716006c00b8323000200e41bd8021073a03143df86850bf200441c8856b142a1ef4221844107b20c5450f80e1013a128c25383490c5e2a4c14e832f006a00fc2df4039800e117c515826b094604e43de837b035213842fd8543077a0ee401a401b8076005c000801b0316008406287bf015a1ed200dc001002e001c51584a30272031417c87b4802f00ec000838d0e0a00e437b40018036005c0008041052e284c13d40418082006c0008b350eb6083c03e40418036000400b838f0073011c3a9401b803600e4020803b018a01144548049117a012c18d82b080970de41c78475073901261bd813f117609ac0034045871e0ddc19882df0392013c02c84e901620302020c03b003600e41bd8323018a0e3c1ce8127084605442fb85f9016a02c42328a1303a60d3c2e082f10ad60a0c1ec8305021d00fe05f82af04e500e61bd835f003700e439e803b06f6196c062813f0e7e001c01f8741050a05dc3b18b4301ce038c00d403f818a09ac022873680730e3c01c83e90e9900e601d8b35008200e41bc8285007e1d6c1c7839b009e07242fb81d907c500fe1bc8285071e1d4c234812d0c962664182803e807300e4023c20d0ca101065368006807f072408383d080230de4008403b80f2001a019c6e10a3d00b6226817d167e0152015c7e305f21f1a014c20f008e133c49e40279426151c1958a5d02b624aa00cc34d021900461c58226801f1084040400d818a2232000c2190001001e00780190226009c1c78019001a0dec0078011000e00a454f832701360b8442989b9062900a61c7837b10d20e6c003884705060e3c1bd85f9030a02540198864804f0064006800f00221eb414987a0803300341bd800f0706004422b830b14d600643d281df10ea2184291852506460a8c19384bd089e01b42118093028100661bd81a90bee151c4818011001e03b41bd81a90bee151c2fc8007001a15ac01380290031009e3ce87a1052a0c52006c00f004e044c013800d06f6003c1c1801108ae0c2c53587a503be21d42918525063e04641df84bd089e20f41f780c70281009e53e85f70a8e17e4006800f0022006453e85fb0a8617e42b585f70a8e00341bd8011000e009c481802994262a6c1bd8011000e1cb442886b300562172013c79d0f560f64270822b077100361bd800f0022001c0768a6b00b60e3453e85f9142a009c014802d05161474006851a805b1cbc441831f034900a60038011001e0dec0768a6b00b629f42fc80270ad617dc1c6831d005a0a2c014803388860242016ca1315360dec003872f10a61adc42f802b95420a0c1ec831500be013c07380e3013a08142328032804f1e740cb87ac8047047408f40198046115c0c280188047240c440401992062212008c00f00220dec00c838f153e026c4dc8374803300441c7800f0032008c4dd876906f604fc01f402380220d74008800f003203b4015837b000e00b401384290a2a145c26d84a3004629d2013c745004e1c42016c00f0022)) (q (ReplayFast.packedGroup 5 0x19c00e400f801a001c0058001050a003c0ff800b001a001c008828500f2011c05c801914ba010c2bb80a90ad605f42ab87630652184c0224011802200040068007050a002c0ff8269001e012a009c329019d004610081ff007e0034009803c80030804006801103fe00fc0038001002704bc0054011840207fc003800102920034142800b15ba15dc2b58a1507021d8c1ec8557013608b4019804480132a8c2ab80090089003e051849115922a52003c00d001607fc0038057152a15a45098add00bd003622b801703fe115c0248281040200ec0a4800b014612442d183a10b36284c1ba8365155a0082004c32d0611001e008800580ea001c0188059000a01cc0048219001a0e04145807b002500360048005000e00ac29a8061004a0164039803100f60e54296862b0c9619442b5857d03a600341438a6d009d00361bf8075025604a4017808d04da0a4401c854f03ee01c4053824707f100260038005006201cc02a8059001a0474015400580120d3402c8007006201d40028055004600ac006c45700b900160048243069a016403a820f079a0f0c005802b0ad6045c16380290b1e018426d84fb09fa0dfc53a862b0ca202f42be81d3033a0014027400980b2001c01881df001201741008014801300c400d824309c20e4c03a800b079a240c31583c30056193405e80bb0ad614d42e7806106aa002407f8277050e2c9c027816903fe0034007401b966a01ca00cc07f0045002610780ff04be098c202837f0252038407480d50cca002452585650031004e0098648802b01541378038801f072c2984007801e0174194845700560e0423d800f00aa0144038805900ea08040ff8039009e033c0a481ab136200d42f1801b0aee005402d821f000d006e1c0856b03aa1d8c2ab843f01361804030401583560e540988a5d0206041c05d81ef014a00da007c05100e201641ca807510c600ac0138069001e083c0ff8201009e06ac194801b0aee04c452e80ff015e163c593807702fa101c00a8ae51249006e1c0856b003e2d0c3b1843f01c2026c5608302801f01d402c805100e2218c015802700d20a2c1c0839500e608040ff803906e2013c03081ab0082003c0ef8a9b02c613b408483310aee11b4235804d00360aca007cb37001e0e5c56c819f0622261c15e809680a3075c005404d894a082c1874041829a12bc22381f0801f2cdc007851515b2136c0f084f5028210f42318a19128d009e1c0812d07c90036234800c804b003422b8024802f005c0284025804a08040064025801a07ec0068025004200ec0358063002e014410380b903fe012413085a7046d009601584570019) (q (ReplayFast.packedGroup 1 0x40038219001a07fc1008013008e02e44a581ff008e07ec10085b314ba00642bb80430ad62d0c2ab80e1008a00243008b3d089a123c01685150246) (ReplayFast.packedGroup 0 0x50006002c00781ab0276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18128 : (runProg 6 (evenMask 217) (s18128,get4 s18128 0) p18128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h96 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u28 := (R (R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108) u128 128)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s18128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u88 Z1245 88) 96),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨(R Z167 u12 12),Z5503,(R Z167 u12 12),(R Z167 u12 12)⟩,(R u29 Z1505 29),Z2846,(R Z4193 u79 79)⟩,⟨⟨Z524,Z6766,Z524,Z524⟩,(R u102 (R Z1972 u101 101) 102),(R Z3047 u127 127),(R (R Z4778 u72 72) u79 79)⟩,⟨⟨Z985,Z7311,Z985,Z985⟩,(R u45 (R u14 Z2339 14) 45),Z3488,(R (R Z4895 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5398 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1315,Z2665,Z3829⟩,⟨⟨(R u14 Z258 14),Z5545,(R u14 Z258 14),(R u14 Z258 14)⟩,(R Z1737 u38 38),(R Z2942 u125 125),Z4317⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6918,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z2049,(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z4800 u72 72)⟩,⟨⟨(R u88 Z1027 88),(R (R Z7377 u44 44) u108 108),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3531,(R Z5212 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5427,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1359 u92 92) u94 94),Z2736,Z3877⟩,⟨⟨(R u103 Z342 103),(R Z5593 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1818,Z2982,Z4397⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7060,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2159 u44 44),Z3331,(R Z4824 u72 72)⟩,⟨⟨(R Z1116 u24 24),(R (R Z7560 u64 64) u128 128),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u49 Z2523 49),Z3595,(R Z5237 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5467,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1408 u92 92) u95 95),Z2782,(R Z4001 u72 72)⟩,⟨⟨Z459,(R Z5781 u112 112),Z459,Z459⟩,Z1854,(R u63 Z3005 63),(R Z4676 u112 112)⟩,⟨⟨Z931,Z7143,Z931,Z931⟩,(R Z2239 u108 108),Z3417,(R Z4861 u72 72)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u113 Z2558 113),Z3670,(R (R Z5293 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5324,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1266 29),(R (R Z7839 u64 64) u128 128),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2628,Z3771⟩,⟨⟨(R Z190 u72 72),Z5514,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u29 Z1509 29),(R u88 Z2870 88),(R (R Z4235 u79 79) u112 112)⟩,⟨⟨Z531,(R (R Z6817 u64 64) u128 128),Z531,Z531⟩,(R u103 Z2010 103),(R u28 Z3067 28),(R (R Z4782 u72 72) u79 79)⟩,⟨⟨(R u28 Z991 28),Z7323,(R u28 Z991 28),(R u28 Z991 28)⟩,Z2382,Z3500,(R Z4901 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5406,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1322 28),Z2672,Z3852⟩,⟨⟨(R u102 Z283 102),Z5568,(R u102 Z283 102),(R u102 Z283 102)⟩,(R u102 Z1756 102),Z2958,(R Z4349 u112 112)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6955,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,(R u103 (R u102 Z2059 102) 103),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1042,(R (R Z7500 u64 64) u128 128),Z1042,Z1042⟩,(R u113 Z2507 113),Z3540,(R Z5218 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5436,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1368 28),(R Z2757 u38 38),Z3881⟩,⟨⟨Z357,Z5639,Z357,Z357⟩,Z1824,Z2987,(R Z4404 u112 112)⟩,⟨⟨Z894,(R (R Z7088 u44 44) u108 108),Z894,Z894⟩,(R Z2186 u108 108),Z3341,(R Z4832 u72 72)⟩,⟨⟨(R Z1121 u24 24),(R (R Z7605 u44 44) u108 108),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u49 Z2528 49),Z3632,(R Z5244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5471,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1415 28),(R u63 Z2796 63),(R Z4025 u72 72)⟩,⟨⟨(R u14 Z477 14),(R Z5853 u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,(R Z1865 u108 108),(R u63 Z3016 63),(R Z4702 u112 112)⟩,⟨⟨Z936,(R (R Z7162 u64 64) u128 128),Z936,Z936⟩,(R u45 Z2302 45),Z3451,(R Z4865 u72 72)⟩,⟨⟨(R u88 Z1180 88),(R (R Z7776 u44 44) u108 108),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u49 Z2579 49),Z3716,(R (R Z5298 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5337,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1286 93),Z2649,Z3794⟩,⟨⟨(R u1 Z207 1),Z5519,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u88 Z2882 88),Z4256⟩,⟨⟨(R u76 Z542 76),(R (R Z6855 u64 64) u128 128),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u103 (R Z2024 u101 101) 103),(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z4789 u72 72)⟩,⟨⟨(R u28 Z1003 28),Z7362,(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u63 (R u45 Z2394 45) 63),Z3508,(R Z5201 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5412,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1341,Z2680,Z3860⟩,⟨⟨Z302,Z5574,Z302,Z302⟩,(R Z1787 u39 39),Z2964,Z4356⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z6994 u44 44) u108 108),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,(R u45 Z2084 45),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z4813 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7539 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u113 Z2512 113),Z3566,(R Z5223 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5440,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1375,(R u102 Z2770 102),Z3885⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5688 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1831,Z2991,Z4444⟩,⟨⟨Z906,Z7101,Z906,Z906⟩,Z2209,Z3375,(R Z4836 u72 72)⟩,⟨⟨(R u88 Z1134 88),(R (R Z7622 u64 64) u128 128),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2549 113),Z3642,(R Z5254 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5492,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u28 (R Z1436 u12 12) 28) u32 32),(R u103 Z2816 103),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u76 Z489 76),Z5858,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1894 u38 38) u39 39),Z3028,Z4716⟩,⟨⟨Z962,(R (R Z7250 u44 44) u108 108),Z962,Z962⟩,(R u109 Z2318 109),Z3456,(R Z4885 u72 72)⟩,⟨⟨Z1193,(R (R Z7786 u64 64) u128 128),Z1193,Z1193⟩,(R u49 Z2590 49),Z3735,(R (R Z5303 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5358 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1307,Z2653,Z3824⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z5527 u112 112),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2916 u61 61),(R Z4296 u112 112)⟩,⟨⟨Z554,(R (R Z6873 u64 64) u128 128),Z554,Z554⟩,(R u103 (R Z2029 u101 101) 103),Z3158,(R Z4795 u72 72)⟩,⟨⟨(R u88 Z1016 88),Z7368,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R (R Z2456 u44 44) u64 64),Z3525,(R Z5206 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5421,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1354 u92 92) u94 94),(R u49 Z2693 49),Z3873⟩,⟨⟨Z308,(R Z5579 u112 112),Z308,Z308⟩,(R u103 Z1797 103),Z2975,Z4364⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2122 109),Z3321,(R Z4820 u72 72)⟩,⟨⟨Z1091,(R (R Z7549 u44 44) u108 108),Z1091,Z1091⟩,(R u113 Z2516 113),Z3586,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5449 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1400,(R u102 Z2776 102),(R Z3989 u72 72)⟩,⟨⟨(R u1 Z420 1),(R Z5700 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1844 u44 44),Z2997,(R Z4572 u112 112)⟩,⟨⟨Z924,(R (R Z7130 u44 44) u108 108),Z924,Z924⟩,Z2235,Z3394,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1164,(R (R Z7748 u44 44) u108 108),Z1164,Z1164⟩,(R u113 Z2553 113),Z3651,(R Z5273 u79 79)⟩⟩,⟨⟨⟨Z148,Z5497,Z148,Z148⟩,(R u29 Z1477 29),(R Z2835 u127 127),(R Z4040 u72 72)⟩,⟨⟨(R u76 Z501 76),(R (R Z6730 u64 64) u128 128),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u102 Z1965 102),Z3035,(R (R Z4771 u72 72) u79 79)⟩,⟨⟨Z980,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z980,Z980⟩,(R u45 Z2332 45),Z3463,(R Z4890 u72 72)⟩,⟨⟨(R u88 Z1234 88),(R (R Z7801 u44 44) u108 108),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u113 Z2604 113),Z3759,(R Z5308 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R u113 Z2615 113),Z3764⟩,⟨⟨(R u76 Z175 76),Z5504,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u29 (R u14 Z1506 14) 29),(R (R Z2865 u24 24) u64 64),(R Z4196 u79 79)⟩,⟨⟨Z525,Z6770,Z525,Z525⟩,(R u102 (R Z1973 u101 101) 102),(R Z3051 u127 127),(R (R (R Z4779 u72 72) u79 79) u112 112)⟩,⟨⟨Z986,(R (R Z7313 u44 44) u108 108),Z986,Z986⟩,(R u109 (R u102 Z2360 102) 109),Z3489,(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5399,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1316,Z2668,Z3830⟩,⟨⟨(R u14 Z261 14),Z5547,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u102 Z1749 102),Z2946,Z4341⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z6946,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z2050,(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z4801 u72 72)⟩,⟨⟨(R u88 Z1028 88),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u49 Z2496 49),Z3533,(R Z5215 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5428,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1360,Z2745,Z3878⟩,⟨⟨(R u103 Z345 103),Z5613,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1819,Z2984,(R Z4401 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7061 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2183 u108 108),Z3333,(R Z4826 u72 72)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7590 u44 44) u108 108),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u49 Z2525 49),Z3596,(R Z5240 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5468 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1409 u92 92) u95 95),Z2787,(R Z4003 u72 72)⟩,⟨⟨(R u14 Z465 14),(R Z5843 u112 112),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1856,(R u63 Z3006 63),Z4677⟩,⟨⟨Z932,(R (R Z7145 u44 44) u108 108),Z932,Z932⟩,(R Z2240 u108 108),Z3424,(R Z4862 u72 72)⟩,⟨⟨(R u88 Z1175 88),(R (R Z7758 u64 64) u128 128),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2575,Z3690,(R Z5294 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1267 29),(R (R Z7842 u64 64) u128 128),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2645,Z3773⟩,⟨⟨Z194,Z5515,Z194,Z194⟩,(R u29 (R u14 Z1510 14) 29),Z2872,(R Z4237 u79 79)⟩,⟨⟨(R Z533 u12 12),(R (R Z6841 u44 44) u108 108),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u103 Z2011 103),(R (R Z3073 u44 44) u64 64),(R Z4785 u72 72)⟩,⟨⟨(R u28 Z997 28),Z7324,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u45 Z2383 45),Z3503,(R Z5193 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5408 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u28 Z1323 28),Z2676,Z3854⟩,⟨⟨(R u102 Z292 102),Z5569,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1762,Z2959,(R Z4350 u112 112)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6957,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,(R u103 Z2062 103),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4809 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7524 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u113 Z2508 113),Z3542,(R Z5219 u79 79)⟩⟩,⟨⟨⟨Z87,Z5437,Z87,Z87⟩,(R u28 Z1369 28),Z2762,Z3882⟩,⟨⟨Z366,(R Z5643 u112 112),Z366,Z366⟩,Z1825,Z2988,Z4408⟩,⟨⟨Z895,(R (R Z7094 u64 64) u128 128),Z895,Z895⟩,(R Z2188 u108 108),Z3357,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u88 Z1122 88),(R (R Z7611 u64 64) u128 128),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u49 Z2529 49),Z3633,(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5489 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1417 28),(R u63 Z2802 63),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨(R u14 Z478 14),(R Z5854 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1866 u108 108),(R u63 Z3017 63),(R Z4703 u112 112)⟩,⟨⟨Z941,(R (R Z7172 u64 64) u128 128),Z941,Z941⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3452,(R Z4866 u72 72)⟩,⟨⟨(R u88 Z1181 88),(R (R Z7778 u44 44) u108 108),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u49 Z2586 49),Z3719,(R Z5299 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5338,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1287 93),Z2650,Z3800⟩,⟨⟨(R u65 Z221 65),Z5522,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u88 Z2885 88),Z4260⟩,⟨⟨(R u76 Z546 76),(R (R Z6856 u44 44) u108 108),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u103 (R Z2025 u101 101) 103),(R (R Z3102 u92 92) u108 108),(R Z4792 u72 72)⟩,⟨⟨(R u28 Z1004 28),(R (R Z7363 u44 44) u108 108),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u45 Z2395 45),Z3510,(R (R Z5203 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5413,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1342,(R u49 Z2682 49),Z3861⟩,⟨⟨Z303,Z5575,Z303,Z303⟩,(R Z1788 u39 39),Z2965,Z4357⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z7002 u44 44) u108 108),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,(R u109 Z2110 109),Z3317,(R Z4814 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7546 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2513 113),Z3575,(R Z5225 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5441,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1376,Z2771,Z3886⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5694,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1834,Z2992,(R Z4450 u112 112)⟩,⟨⟨Z907,Z7102,Z907,Z907⟩,(R Z2210 u44 44),Z3385,(R Z4839 u72 72)⟩,⟨⟨Z1140,(R (R Z7632 u64 64) u128 128),Z1140,Z1140⟩,(R u113 Z2550 113),Z3644,(R Z5270 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5494 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 (R Z1437 u12 12) 28),(R u103 Z2819 103),(R Z4033 u72 72)⟩,⟨⟨Z495,(R Z5863 u112 112),Z495,Z495⟩,(R u102 Z1962 102),Z3029,(R (R Z4768 u72 72) u79 79)⟩,⟨⟨Z967,(R (R Z7258 u44 44) u108 108),Z967,Z967⟩,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),Z3458,(R Z4886 u72 72)⟩,⟨⟨(R Z1200 u95 95),(R (R Z7790 u64 64) u128 128),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u49 Z2591 49),Z3741,(R (R Z5304 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5359,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z1309 28),Z2659,Z3825⟩,⟨⟨Z247,Z5528,Z247,Z247⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2921 113),Z4300⟩,⟨⟨(R Z564 u79 79),(R (R Z6880 u64 64) u128 128),(R Z564 u79 79),(R Z564 u79 79)⟩,Z2030,(R (R Z3181 u61 61) u64 64),(R Z4796 u72 72)⟩,⟨⟨(R u88 Z1021 88),(R (R Z7369 u64 64) u128 128),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3527,(R Z5208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5424,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1355 u92 92) u94 94),(R u113 Z2708 113),Z3874⟩,⟨⟨Z314,Z5581,Z314,Z314⟩,(R u103 Z1808 103),Z2976,Z4372⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7026 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2136,Z3323,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1095,(R (R Z7550 u44 44) u108 108),Z1095,Z1095⟩,(R u113 Z2518 113),Z3589,(R Z5231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5450,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1401,(R u102 Z2777 102),(R Z3993 u72 72)⟩,⟨⟨(R u65 Z440 65),Z5702,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1845,Z2999,(R Z4655 u112 112)⟩,⟨⟨Z926,(R (R Z7138 u44 44) u108 108),Z926,Z926⟩,(R Z2236 u108 108),Z3395,(R Z4845 u72 72)⟩,⟨⟨Z1167,(R (R Z7749 u44 44) u108 108),Z1167,Z1167⟩,(R u113 Z2555 113),Z3656,(R Z5274 u79 79)⟩⟩,⟨⟨⟨Z160,(R Z5499 u112 112),Z160,Z160⟩,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z2840,(R Z4041 u72 72)⟩,⟨⟨Z505,Z6735,Z505,Z505⟩,(R u102 Z1966 102),Z3041,(R (R Z4772 u72 72) u79 79)⟩,⟨⟨Z981,(R (R Z7286 u64 64) u128 128),Z981,Z981⟩,(R u45 (R u14 Z2333 14) 45),Z3464,(R Z4891 u72 72)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u113 Z2605 113),Z3760,(R Z5310 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5321,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1254,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z1254,Z1254⟩,(R u113 Z2616 113),Z3767⟩,⟨⟨(R u76 Z176 76),Z5506,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u29 Z1507 29),(R (R Z2866 u24 24) u64 64),(R Z4197 u79 79)⟩,⟨⟨Z529,(R (R Z6805 u64 64) u128 128),Z529,Z529⟩,(R u102 (R Z1974 u101 101) 102),Z3052,(R (R Z4780 u72 72) u79 79)⟩,⟨⟨Z988,Z7314,Z988,Z988⟩,(R u109 Z2361 109),Z3495,(R Z4898 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5401,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1317,Z2669,Z3841⟩,⟨⟨(R u14 Z264 14),Z5548,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u102 Z1750 102),Z2952,Z4344⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z6952 u44 44) u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,(R (R Z2054 u38 38) u39 39),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4806 u72 72)⟩,⟨⟨Z1031,(R (R Z7494 u44 44) u108 108),Z1031,Z1031⟩,(R u49 Z2505 49),Z3536,(R Z5216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5429,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1362 28),Z2749,Z3879⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5633 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1821,Z2985,(R Z4402 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7082,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2184 u108 108),Z3335,(R Z4828 u72 72)⟩,⟨⟨(R Z1118 u24 24),(R (R Z7598 u44 44) u108 108),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u49 Z2526 49),Z3613,(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5469,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1411 u92 92) u95 95),(R u63 Z2789 63),(R Z4009 u72 72)⟩,⟨⟨(R u14 Z466 14),(R Z5844 u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1860,(R u63 Z3011 63),(R Z4699 u112 112)⟩,⟨⟨Z933,(R (R Z7152 u44 44) u108 108),Z933,Z933⟩,(R u45 Z2297 45),Z3427,(R (R Z4863 u72 72) u112 112)⟩,⟨⟨(R u88 Z1177 88),(R (R Z7769 u44 44) u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u49 Z2576 49),Z3710,(R Z5295 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1278,(R (R Z7847 u64 64) u128 128),Z1278,Z1278⟩,Z2646,Z3774⟩,⟨⟨(R u1 Z195 1),(R Z5516 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1659,(R u88 Z2873 88),(R Z4240 u79 79)⟩,⟨⟨(R Z536 u12 12),(R (R Z6847 u64 64) u128 128),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u103 Z2012 103),Z3080,(R Z4786 u72 72)⟩,⟨⟨(R u28 Z998 28),Z7353,(R u28 Z998 28),(R u28 Z998 28)⟩,(R u63 (R u45 Z2385 45) 63),Z3505,(R Z5194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5409 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1327,Z2677,Z3855⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5572 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1765,Z2962,(R Z4351 u112 112)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z6958 u64 64) u128 128),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,(R u102 Z2068 102),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4810 u72 72)⟩,⟨⟨(R u29 Z1057 29),(R (R Z7532 u44 44) u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u113 Z2509 113),Z3555,(R Z5220 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z5438 u112 112),Z88,Z88⟩,(R u28 Z1370 28),(R u102 Z2763 102),Z3883⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5644 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1828,Z2989,Z4412⟩,⟨⟨Z896,Z7099,Z896,Z896⟩,Z2189,Z3359,(R Z4834 u72 72)⟩,⟨⟨(R u88 Z1124 88),(R (R Z7612 u44 44) u108 108),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u49 Z2531 49),Z3635,(R Z5251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5490,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1422 28),(R u63 Z2805 63),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R Z483 u12 12),(R Z5855 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1868 u108 108),(R u63 Z3018 63),(R Z4704 u112 112)⟩,⟨⟨Z959,(R (R Z7208 u44 44) u108 108),Z959,Z959⟩,(R u109 Z2313 109),Z3454,(R Z4883 u72 72)⟩,⟨⟨(R u88 Z1184 88),(R (R Z7780 u44 44) u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u49 Z2587 49),Z3722,(R Z5300 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5347 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1293 93),Z2651,Z3813⟩,⟨⟨(R u65 Z226 65),Z5525,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2895 49),Z4288⟩,⟨⟨(R u76 Z547 76),(R (R Z6863 u44 44) u108 108),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u103 (R Z2026 u101 101) 103),(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z4793 u72 72)⟩,⟨⟨(R u28 Z1009 28),Z7364,(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u63 (R u45 Z2398 45) 63),Z3521,(R Z5204 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5418,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1343,(R u49 Z2687 49),Z3866⟩,⟨⟨Z305,(R Z5577 u112 112),Z305,Z305⟩,(R Z1791 u39 39),Z2970,Z4360⟩,⟨⟨(R (R Z750 u13 13) u31 31),(R (R Z7008 u64 64) u128 128),(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,(R u109 Z2115 109),Z3319,(R Z4816 u72 72)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7547 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u113 Z2514 113),Z3581,(R Z5228 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5447,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1380,(R u102 Z2772 102),(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R u1 Z408 1),(R Z5698 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1839 u44 44),Z2993,(R Z4451 u112 112)⟩,⟨⟨Z920,Z7105,Z920,Z920⟩,(R Z2212 u44 44),Z3392,(R Z4842 u72 72)⟩,⟨⟨(R Z1146 u94 94),(R (R Z7734 u44 44) u108 108),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u113 Z2551 113),Z3647,(R Z5271 u79 79)⟩⟩,⟨⟨⟨Z141,Z5495,Z141,Z141⟩,(R (R u28 (R Z1439 u12 12) 28) u32 32),(R u103 Z2829 103),(R Z4036 u72 72)⟩,⟨⟨(R u76 Z499 76),(R Z5864 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u102 Z1963 102),Z3033,(R (R Z4769 u72 72) u79 79)⟩,⟨⟨Z971,(R (R Z7265 u44 44) u108 108),Z971,Z971⟩,Z2329,Z3460,(R Z4887 u72 72)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),(R (R Z7795 u64 64) u128 128),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u113 Z2602 113),Z3756,(R (R Z5305 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5378,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 Z1310 28),Z2662,Z3826⟩,⟨⟨(R u14 Z249 14),Z5529,(R u14 Z249 14),(R u14 Z249 14)⟩,Z1712,(R u113 Z2927 113),Z4313⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6888,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z2047,(R (R Z3182 u61 61) u64 64),(R Z4797 u72 72)⟩,⟨⟨(R u88 Z1022 88),(R (R Z7370 u44 44) u108 108),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R (R Z2459 u16 16) u64 64),Z3528,(R Z5209 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5425,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1356 u92 92) u94 94),(R (R Z2731 u101 101) u125 125),Z3875⟩,⟨⟨Z317,Z5582,Z317,Z317⟩,(R u103 Z1809 103),Z2978,Z4373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7055,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2146,Z3325,(R Z4822 u72 72)⟩,⟨⟨Z1105,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z1105,Z1105⟩,(R u113 Z2521 113),Z3591,(R Z5232 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5451,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1406,(R u102 Z2779 102),(R Z3996 u72 72)⟩,⟨⟨(R u65 Z452 65),Z5770,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1847,(R u63 Z3000 63),(R Z4656 u112 112)⟩,⟨⟨Z927,Z7139,Z927,Z927⟩,(R Z2237 u108 108),Z3399,(R Z4846 u72 72)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R (R Z7750 u44 44) u108 108),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u113 Z2556 113),Z3665,(R Z5275 u79 79)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5500 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u93 Z1493 93),Z2841,(R Z4044 u72 72)⟩,⟨⟨(R Z510 u78 78),Z6742,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u102 Z1969 102),Z3045,(R (R Z4774 u72 72) u79 79)⟩,⟨⟨Z983,Z7307,Z983,Z983⟩,(R u45 Z2335 45),Z3465,(R Z4892 u72 72)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),(R (R Z7816 u64 64) u128 128),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u113 Z2612 113),Z3761,Z5314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5322 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2617 113),Z3769⟩,⟨⟨(R u76 Z182 76),Z5509,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u29 (R u14 Z1508 14) 29),Z2867,(R Z4216 u79 79)⟩,⟨⟨Z530,Z6809,Z530,Z530⟩,(R u102 (R Z1975 u101 101) 102),(R u28 Z3061 28),(R (R Z4781 u72 72) u79 79)⟩,⟨⟨Z989,Z7318,Z989,Z989⟩,(R u109 (R u102 Z2363 102) 109),Z3498,(R Z4899 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z5403 u112 112),Z35,Z35⟩,(R u28 Z1321 28),Z2671,Z3843⟩,⟨⟨(R Z270 u38 38),(R Z5567 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u102 Z1755 102),Z2953,Z4345⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6953,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,(R u103 (R u102 Z2057 102) 103),(R (R Z3209 u94 94) u125 125),(R Z4807 u72 72)⟩,⟨⟨(R u88 Z1034 88),Z7499,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u113 Z2506 113),Z3538,(R (R Z5217 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5433,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1363 28),Z2752,Z3880⟩,⟨⟨Z354,(R Z5638 u112 112),Z354,Z354⟩,Z1822,Z2986,(R Z4403 u112 112)⟩,⟨⟨Z883,Z7086,Z883,Z883⟩,(R Z2185 u108 108),Z3337,(R Z4831 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7604 u64 64) u128 128),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u49 Z2527 49),Z3620,(R Z5243 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5470,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1412 u95 95),(R u63 Z2792 63),(R Z4024 u72 72)⟩,⟨⟨(R u14 Z476 14),(R Z5845 u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,Z1863,(R u63 Z3012 63),(R Z4700 u112 112)⟩,⟨⟨Z934,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z934,Z934⟩,(R u45 Z2298 45),Z3430,(R Z4864 u72 72)⟩,⟨⟨(R u88 Z1178 88),(R (R Z7775 u64 64) u128 128),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u49 Z2578 49),Z3715,(R Z5296 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5335 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1281 93),(R (R Z7851 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2647,Z3793⟩,⟨⟨(R u1 Z206 1),Z5517,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u88 Z2879 88),(R Z4248 u79 79)⟩,⟨⟨(R u76 Z541 76),(R (R Z6849 u44 44) u108 108),(R u76 Z541 76),(R u76 Z541 76)⟩,(R u103 Z2013 103),(R (R Z3100 u92 92) u128 128),(R Z4787 u72 72)⟩,⟨⟨Z999,(R (R Z7355 u44 44) u108 108),Z999,Z999⟩,(R u45 Z2386 45),Z3506,(R Z5198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5410 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1332,Z2679,Z3857⟩,⟨⟨Z300,Z5573,Z300,Z300⟩,Z1773,Z2963,(R Z4352 u112 112)⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z6970 u64 64) u128 128),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,Z2083,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4811 u72 72)⟩,⟨⟨Z1065,(R (R Z7538 u64 64) u128 128),Z1065,Z1065⟩,(R u113 Z2511 113),Z3559,(R Z5222 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5439,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1374,(R u102 Z2768 102),Z3884⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5645 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1830,Z2990,Z4416⟩,⟨⟨Z905,(R (R Z7100 u44 44) u108 108),Z905,Z905⟩,Z2205,Z3372,(R Z4835 u72 72)⟩,⟨⟨(R u88 Z1133 88),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u49 Z2532 49),Z3639,(R (R Z5253 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5491,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 Z1428 28),(R Z2810 u39 39),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u76 Z488 76),Z5857,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1869 u108 108),Z3023,Z4712⟩,⟨⟨Z960,(R (R Z7214 u64 64) u128 128),Z960,Z960⟩,(R u109 Z2314 109),Z3455,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨Z1186,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z1186,Z1186⟩,(R u49 Z2588 49),Z3733,(R Z5301 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5348,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1304,Z2652,Z3823⟩,⟨⟨(R u65 Z232 65),Z5526,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2908 49),(R Z4294 u112 112)⟩,⟨⟨(R u76 Z548 76),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u103 (R Z2027 u101 101) 103),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z4794 u72 72) u112 112)⟩,⟨⟨(R Z1012 u24 24),Z7365,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3524,(R Z5205 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5419,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1353,(R u49 Z2688 49),Z3868⟩,⟨⟨Z306,(R Z5578 u112 112),Z306,Z306⟩,(R u103 Z1796 103),Z2973,Z4361⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7016 u44 44) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2121 109),Z3320,(R Z4819 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7548 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 Z2515 113),Z3582,(R Z5229 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5448,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1386 u31 31),(R u102 Z2774 102),(R Z3988 u72 72)⟩,⟨⟨(R u1 Z414 1),(R Z5699 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1843 u44 44),Z2996,(R Z4452 u112 112)⟩,⟨⟨Z923,Z7128,Z923,Z923⟩,Z2232,Z3393,(R Z4843 u72 72)⟩,⟨⟨Z1148,(R (R Z7741 u44 44) u108 108),Z1148,Z1148⟩,(R u113 Z2552 113),Z3649,(R (R Z5272 u79 79) u112 112)⟩⟩,⟨⟨⟨Z147,Z5496,Z147,Z147⟩,(R u29 Z1470 29),(R u103 Z2832 103),(R Z4037 u72 72)⟩,⟨⟨(R u76 Z500 76),(R Z5866 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u102 Z1964 102),Z3034,(R (R Z4770 u72 72) u79 79)⟩,⟨⟨Z979,(R (R Z7272 u44 44) u108 108),Z979,Z979⟩,(R u45 Z2330 45),Z3462,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),(R (R Z7797 u44 44) u108 108),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u113 Z2603 113),Z3758,(R Z5307 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5380,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u28 Z1311 28),Z2663,Z3827⟩,⟨⟨(R u14 Z255 14),Z5530,(R u14 Z255 14),(R u14 Z255 14)⟩,(R Z1735 u38 38),(R u113 Z2928 113),Z4316⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z6894 u44 44) u108 108),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z2048,(R Z3183 u61 61),(R Z4799 u72 72)⟩,⟨⟨Z1025,(R (R Z7376 u64 64) u128 128),Z1025,Z1025⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3530,(R Z5210 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5426 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1358 u94 94),Z2734,Z3876⟩,⟨⟨(R Z323 u39 39),Z5584,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1815,Z2979,Z4396⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7059,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2156,Z3327,(R Z4823 u72 72)⟩,⟨⟨Z1114,(R (R Z7556 u64 64) u128 128),Z1114,Z1114⟩,Z2522,Z3594,(R Z5233 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5452,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1407 u92 92) u95 95),(R u102 Z2780 102),(R Z4000 u72 72)⟩,⟨⟨(R Z455 u77 77),(R Z5779 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,Z1848,(R u63 Z3004 63),(R Z4675 u112 112)⟩,⟨⟨Z930,Z7140,Z930,Z930⟩,(R Z2238 u108 108),Z3412,(R Z4847 u72 72)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R (R Z7752 u44 44) u108 108),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u113 Z2557 113),Z3668,(R Z5292 u79 79)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5501 u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),Z2843,(R Z4192 u79 79)⟩,⟨⟨Z512,(R (R Z6747 u64 64) u128 128),Z512,Z512⟩,(R u102 (R Z1971 u101 101) 102),(R Z3046 u127 127),(R (R Z4777 u72 72) u79 79)⟩,⟨⟨Z984,Z7310,Z984,Z984⟩,(R u45 (R u14 Z2336 14) 45),Z3467,(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),(R (R Z7819 u44 44) u108 108),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u113 Z2613 113),Z3762,Z5315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18128 ok18128)
