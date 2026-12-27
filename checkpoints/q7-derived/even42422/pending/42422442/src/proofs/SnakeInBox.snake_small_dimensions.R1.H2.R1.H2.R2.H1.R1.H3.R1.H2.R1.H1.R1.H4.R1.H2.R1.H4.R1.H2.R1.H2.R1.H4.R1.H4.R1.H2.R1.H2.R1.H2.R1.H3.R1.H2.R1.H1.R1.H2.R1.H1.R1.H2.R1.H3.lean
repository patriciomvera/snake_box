import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s22662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362691) (lf 57349) (lf 57349)) (node (lf 417827) (lf 882790748511567884) (lf 417827) (lf 417827)) (node (lf 4899528713) (lf 9445399575458545303564) (lf 4899528713) (lf 4899528713)) (lf 13577380159482652917808)) (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 936833944711200790) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 140748495257636) (lf 16309215443) (lf 16309215443)) (lf 3162383)) (node (node (lf 11879440521) (lf 7379517379178834346028) (lf 11879440521) (lf 11879440521)) (node (lf 31339772796967) (lf 1130534359494672422) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 1062957271447273528) (lf 6241820749) (lf 6241820749)) (lf 3424599)) (node (node (lf 100615582834823) (lf 116560447045686) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309023) (lf 1062963871671484496) (lf 4228309023) (lf 4228309023)) (lf 15906676901) (lf 819744752982736926))) (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 747682759824424974) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 107761669537806) (lf 114912455614601) (lf 114912455614601)) (lf 7986667575)) (node (node (lf 1253513) (lf 95667980976156) (lf 1253513) (lf 1253513)) (node (lf 131403519221927) (lf 2056248) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 13288128568) (lf 1761367) (lf 1761367)) (lf 3522847)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 1130534360165761072) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 9445831952908610863174) (lf 14967038111) (lf 14967038111)) (lf 3211625)) (node (node (lf 1253401) (lf 13422395464) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 1130534364192292972) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577798375) (lf 900827139401121836))) (node (node (node (lf 9463472261) (lf 7822194189957278826520) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1098963530759962638) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 114359142055956) (lf 44535388872717) (lf 44535388872717)) (lf 17181868264)) (node (node (lf 9887797121270128132100) (lf 117658213859356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 747687708499165220) (lf 11879702701) (lf 11879702701)) (node (lf 5839167513) (lf 129755660517446) (lf 5839167513) (lf 5839167513)) (lf 3359023)) (node (node (lf 117108257235091) (lf 7822320302841473335342) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 891820488761327684) (lf 1548443) (lf 1548443)) (lf 942147) (lf 3416479)) (node (node (lf 10268885128) (lf 738675560167014408) (lf 10268885128) (lf 10268885128)) (node (lf 1663171) (lf 7674521149379438624776) (lf 1663171) (lf 1663171)) (lf 16040960235) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 98966247473176) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 1044920335634071572) (lf 11745468587) (lf 11745468587)) (node (lf 1071978771065159822) (lf 9445525681745670045718) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 3195139)) (node (node (lf 10671480967) (lf 900806791993557022) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 1130538757407031332) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 9445525689442251440164) (lf 2056413) (lf 2056413)) (lf 3506497)) (node (node (lf 7822230218758660702340) (lf 7822320306140008218676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 1130517868967493702) (lf 4362575901) (lf 4362575901)) (lf 7315726437) (lf 864774695835664408)) (node (node (lf 990895282651873420) (lf 1130534357481406472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 7674728314962298044424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911023) (lf 900827140072210486)))) (node (node (node (node (lf 155659) (lf 1335372) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 1130531059214909452) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 9395699724) (lf 44535120437257) (lf 44535120437257)) (lf 16443662547)) (node (node (lf 9740205143286557491204) (lf 7822131141761518780444) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 1130533258909286422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704818709) (lf 129753513033766) (lf 5704818709) (lf 5704818709)) (lf 3162391)) (node (node (lf 14027202701) (lf 8264961094718503436332) (lf 14027202701) (lf 14027202701)) (node (lf 65424633258023) (lf 138000520904752) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101304989) (lf 8707755023276515573828) (lf 15101304989) (lf 15101304989)) (lf 3391835)) (node (node (lf 118208171532435) (lf 900825483691229248) (lf 118208171532435) (lf 118208171532435)) (node (lf 516127) (lf 1098992668690514000) (lf 516127) (lf 516127)) (lf 1892455) (lf 107212987531294))) (node (node (node (lf 7158066364012550996100) (lf 7084252369413516525592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 137998239203342) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595131529) (lf 7674593210272011567118) (lf 128106595131529) (lf 128106595131529)) (lf 16577781975)) (node (node (lf 1006739467) (lf 100066027552796) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 13288824902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 16509747256) (lf 65426780905495) (lf 65426780905495)) (lf 3260709)) (node (node (lf 15944596496403) (lf 7084369475098456277038) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405154423445291032) (lf 138001863180344) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 8657838161) (lf 3375473)) (node (node (lf 31337759301641) (lf 14227767372) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197744817) (lf 1130537662861443182) (lf 141300197744817) (lf 141300197744817)) (lf 16040911047) (lf 11543085091))) (node (node (node (lf 10000375941) (lf 6715398552731947221016) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 16845537300) (lf 15637733513) (lf 15637733513)) (node (lf 100344237589254090412032012) (lf 9445480644649884631060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1720445434319323198)) (node (node (lf 10537246853) (lf 94568603549726) (lf 10537246853) (lf 10537246853)) (node (lf 12953460909) (lf 137999715598372) (lf 12953460909) (lf 12953460909)) (node (lf 6510256201) (lf 127557308317776) (lf 6510256201) (lf 6510256201)) (lf 3424567)) (node (node (lf 86321931657349) (lf 7896161322331974303790) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564827) (lf 1044942876092203076) (lf 1564827) (lf 1564827)) (lf 1990885) (lf 3441023)) (node (node (lf 1286299) (lf 1130500272620437512) (lf 1286299) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 108860778528776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 864790095440904244))) (node (node (node (lf 4765048839) (lf 864774696439644184) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 1130537656821645332) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 8560172038198548529174) (lf 53331750395977) (lf 53331750395977)) (lf 3350935)) (node (node (lf 1302671) (lf 8265105202209998159902) (lf 1302671) (lf 1302671)) (node (lf 64325255864341) (lf 137999849816102) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 9076590809066900946982) (lf 2056415) (lf 2056415)) (lf 3227973)) (node (node (lf 30238650343447) (lf 963869282075770932) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559221) (lf 1130533262130511942) (lf 12953559221) (lf 12953559221)) (lf 7852630117) (lf 954846689523949592)) (node (node (lf 10551960965571011592206) (lf 1153059502443986952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503909063) (lf 7674737322161552801800) (lf 15503909063) (lf 15503909063)) (lf 8657952873) (lf 13087719478)))) (node (node (node (node (lf 1138821) (lf 14227767331) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1098963530625744908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047094345) (lf 140746884644876) (lf 7047094345) (lf 7047094345)) (lf 13724904574675183108148)) (node (node (lf 1122439) (lf 6715389547731715719196) (lf 1122439) (lf 1122439)) (node (lf 26941189316623) (lf 1130538756467507222) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 107763951239216) (lf 134705007206597) (lf 134705007206597)) (lf 3391773)) (node (node (lf 936845489046913160) (lf 7896071249239915102252) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 93696104730988573316399126) (lf 1130512369932877872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338079) (lf 9445669822222513602628) (lf 6510338079) (lf 6510338079)) (lf 3375457)) (node (node (lf 118209782210711) (lf 12885524544) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 1130533264412213352) (lf 12819292335) (lf 12819292335)) (lf 7047274535) (lf 13087522846))) (node (node (node (lf 2483101701) (lf 6715326495137909162008) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 936833944174329870) (lf 11745419399) (lf 11745419399)) (node (lf 1044945627757707400) (lf 9445615749340171108366) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17249001717)) (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 16846225512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 127556503011396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211559)) (node (node (lf 46731190542357) (lf 8264961095818015064110) (lf 46731190542357) (lf 46731190542357)) (node (lf 499763) (lf 138002668585016) (lf 499763) (lf 499763)) (lf 123709958095056) (lf 3277173)) (node (node (lf 1677893641) (lf 123159530176596) (lf 1677893641) (lf 1677893641)) (node (lf 140750441922736) (lf 1130538762775740532) (lf 140750441922736) (lf 140750441922736)) (lf 15503777959) (lf 819750800632234030))) (node (node (node (lf 13221666949) (lf 7822203197156533583896) (lf 13221666949) (lf 13221666949)) (node (lf 15637815433) (lf 792718756500865044) (lf 15637815433) (lf 15637815433)) (node (lf 14027382927) (lf 10066788374) (lf 14027382927) (lf 14027382927)) (lf 1056865)) (node (node (lf 774704907278172292) (lf 810734799445983262) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 1130512369127571492) (lf 1466419) (lf 1466419)) (node (lf 1549285556453179416) (lf 140753058660456) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3359035)) (node (node (lf 117108257235077) (lf 7084369478396991160372) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056371) (lf 1071964473856475204) (lf 2056371) (lf 2056371)) (lf 1892547) (lf 734172511369134104)) (node (node (lf 10478164980977407000588) (lf 891797947497889800) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 954873085387358340) (lf 9445471630853560107016) (lf 954873085387358340) (lf 954873085387358340)) (lf 130307833233580) (lf 954862082686738484))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 738675561106538518) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 9445669796933746163734) (lf 15101206729) (lf 15101206729)) (lf 3547567)) (node (node (lf 11745222795) (lf 783720898263105580) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 1130512369261789222) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 9445669805729839185958) (lf 1728667) (lf 1728667)) (lf 3227975)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 1130537660177088582) (lf 12685058205) (lf 12685058205)) (lf 7852564517) (lf 13087473688)) (node (node (lf 855771350710796430) (lf 698140415009931276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453701) (lf 8560226073697495678984) (lf 44535120453701) (lf 44535120453701)) (lf 7315726417) (lf 963875879145463872)))) (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 1130485979371716622) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 1062926485121597452) (lf 114912455614661) (lf 114912455614661)) (lf 16443547829)) (node (node (lf 1122437) (lf 94568469331996) (lf 1122437) (lf 1122437)) (node (lf 61026049777679) (lf 11141341222) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 134152230699056) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3359007)) (node (node (lf 1543675923) (lf 954857684640301100) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 1130531061630828592) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321431) (lf 8560226107782356140102) (lf 15101321431) (lf 15101321431)) (lf 3539297)) (node (node (lf 7896026205551489900690) (lf 8265105220901695832128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1581121) (lf 1130537662458789992) (lf 1581121) (lf 1581121)) (lf 7986798663) (lf 819749701120606252))) (node (node (node (lf 4630618117) (lf 6715389545532692463640) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 1062934733740933134) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663115) (lf 82473304375316) (lf 1663115) (lf 1663115)) (lf 140753999134952)) (node (node (lf 24740957888517) (lf 963856087936237596) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477615) (lf 16846274670) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553853078) (lf 135253084520516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326247)) (node (node (lf 46732801187861) (lf 7822284274044454305838) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584834534455200006170) (lf 138004682096696) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 843877) (lf 3342711)) (node (node (lf 84122707067016) (lf 698139315229851656) (lf 84122707067016) (lf 84122707067016)) (node (lf 614467) (lf 82472499068936) (lf 614467) (lf 614467)) (lf 1908967) (lf 900815587818102830))) (node (node (node (lf 1543577607) (lf 7379508360984463310872) (lf 1543577607) (lf 1543577607)) (node (lf 127554490237064) (lf 891797948303196180) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040648847) (lf 7305658333195195957270) (lf 16040648847) (lf 16040648847)) (lf 17248821441)) (node (node (lf 1215997189164187654) (lf 864777994974527518) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12148170899) (lf 1130534359360454692) (lf 12148170899) (lf 12148170899)) (node (lf 12765570287955020955674) (lf 135255903092846) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3350935)) (node (node (lf 117110136348821) (lf 864790089602433076) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 1130538759554515012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925283) (lf 810737553325326360)) (node (node (lf 121506572181645) (lf 1130531058946473992) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 891787497708126216) (lf 1630279) (lf 1630279)) (lf 15906668716) (lf 864791194952532022))) (node (node (node (lf 11208417415) (lf 10201169944) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 1130500273559961622) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 108862657576996) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 11745353871) (lf 7084360466799689891884) (lf 11745353871) (lf 11745353871)) (node (lf 1098977826827436180) (lf 1130531060959739942) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 9445795912016963928112) (lf 1810525) (lf 1810525)) (lf 3375437)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592303) (lf 1153030366660919366) (lf 4362592303) (lf 4362592303)) (lf 15638241477) (lf 954852741669879836)) (node (node (lf 8191210140077751713934) (lf 1130494775330652172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436416071) (lf 9003074032256896827400) (lf 5436416071) (lf 5436416071)) (lf 8657903665) (lf 109964249628744))))) (node (node (node (node (node (lf 155653) (lf 13423370312) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 891797947766325260) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 9445408582657800060940) (lf 57729259986953) (lf 57729259986953)) (lf 7986913395)) (node (node (lf 1188963496369373188) (lf 6346391615862070296604) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6936768500368374268044) (lf 1130517865746268182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 96768163708966) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 14026924169) (lf 819749695282135084) (lf 14026924169) (lf 14026924169)) (node (lf 31339772698647) (lf 1130537658029604902) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 1153029265336860728) (lf 6241820701) (lf 6241820701)) (lf 3490135)) (node (node (lf 118207768879239) (lf 8265105215404137693238) (lf 118207768879239) (lf 118207768879239)) (node (lf 516151) (lf 1130533262801600592) (lf 516151) (lf 516151)) (lf 16443547845) (lf 864777994370547742))) (node (node (node (lf 1335435) (lf 15033983072) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1130494775464869902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 114358739402766) (lf 128106595147913) (lf 128106595147913)) (lf 13798700558169410289718)) (node (node (lf 13490135177) (lf 810733699934355484) (lf 13490135177) (lf 13490135177)) (node (lf 131404458762415) (lf 13154607172) (lf 131404458762415) (lf 131404458762415)) (node (lf 7986667591) (lf 13959299128) (lf 7986667591) (lf 7986667591)) (lf 3178789)) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 1130537658700693552) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826975) (lf 9445795929609149972560) (lf 1826975) (lf 1826975)) (lf 3309929)) (node (node (lf 13745439023113) (lf 116561655005256) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601584) (lf 1130537662727225452) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15638257863) (lf 94568939356204))) (node (node (node (lf 10000343173) (lf 7895981166252251250712) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 1130537656418992142) (lf 15637733541) (lf 15637733541)) (node (lf 59928820162573) (lf 127553281785876) (lf 59928820162573) (lf 59928820162573)) (lf 2056435)) (node (node (lf 10537246859) (lf 123155772080156) (lf 10537246859) (lf 10537246859)) (node (lf 12953460911) (lf 1130494776941264932) (lf 12953460911) (lf 12953460911)) (node (lf 6510272585) (lf 134153707094086) (lf 6510272585) (lf 6510272585)) (lf 3457327)) (node (node (lf 99516339626131) (lf 109962840309806) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 1130512371275055172) (lf 2056381) (lf 2056381)) (lf 106994141370981130044981282) (lf 3359103)) (node (node (lf 10268868744) (lf 1130493675550572552) (lf 10268868744) (lf 10268868744)) (node (lf 1728707) (lf 9445408580458776805384) (lf 1728707) (lf 1728707)) (lf 15906726091) (lf 11677491246))) (node (node (node (lf 4764852231) (lf 8264961083723387158552) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 1130533258775068692) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065127054) (lf 891795194289520662) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3219847)) (node (node (lf 11745222791) (lf 109961766567966) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 1153011674963247140) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810587) (lf 9445615761434799013924) (lf 1810587) (lf 1810587)) (lf 3522881)) (node (node (lf 7822230220957683957892) (lf 7896107282434980642868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1044943975603830854) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 900803493190197272)) (node (node (lf 8117414155484147122316) (lf 1098963530357309448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430052551) (lf 8560172030501967134728) (lf 14430052551) (lf 14430052551)) (lf 131407344877742) (lf 954863182198366262)))) (node (node (node (node (lf 548883) (lf 622659) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1062934733606715404) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 107761535320076) (lf 7047028805) (lf 7047028805)) (lf 16577880275)) (node (node (lf 1188989885655097350) (lf 86871887822876) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8707709974640019669132) (lf 1071941933532561430) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433429) (lf 130853024677926) (lf 7852433429) (lf 7852433429)) (lf 3277079)) (node (node (lf 14027202697) (lf 100067101294636) (lf 14027202697) (lf 14027202697)) (node (lf 65424633159703) (lf 882802294390292528) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 9445624786226239815748) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 118209782145171) (lf 109964048269376) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 1130537660848177232) (lf 12953575607) (lf 12953575607)) (lf 7449944167) (lf 954849988058832926))) (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 882790748645785614) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035209) (lf 9445480641351349747726) (lf 128107132035209) (lf 128107132035209)) (lf 16577781943)) (node (node (lf 9597722763) (lf 864776895462899740) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 16845946950) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038389123694614) (lf 17180917816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309861)) (node (node (lf 29139004465171) (lf 7379517380278345973806) (lf 29139004465171) (lf 29139004465171)) (node (lf 1405158271937331224) (lf 108862053597240) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 12987084341976450695248) (lf 3457393)) (node (node (lf 1677910025) (lf 14362001484) (lf 1677910025) (lf 1677910025)) (node (lf 106115624304816) (lf 1108016360619688046) (lf 106115624304816) (lf 106115624304816)) (lf 16040911015) (lf 11544059948))) (node (node (node (lf 11074117765) (lf 7084333434206809341976) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 738675560972320788) (lf 11879620745) (lf 11879620745)) (node (lf 100344827939109294114947084) (lf 7674728321559367811092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1720445433782452286)) (node (node (lf 11610988677) (lf 7379481342685233922078) (lf 11610988677) (lf 11610988677)) (node (lf 1450157) (lf 882795697320525860) (lf 1450157) (lf 1450157)) (node (lf 6510256153) (lf 129756331606096) (lf 6510256153) (lf 6510256153)) (lf 3178809)) (node (node (lf 99516339658901) (lf 116559910174766) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056383) (lf 1130531062973005892) (lf 2056383) (lf 2056383)) (lf 1876163) (lf 3473791)) (node (node (lf 1302683) (lf 137997836550152) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 127552476479496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315742765) (lf 900818892459933748))) (node (node (node (lf 9597689991) (lf 7822284261949826400280) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 1130538756333289492) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 9445615753738217619478) (lf 5436448841) (lf 5436448841)) (lf 3449251)) (node (node (lf 1433743) (lf 117658348077086) (lf 1433743) (lf 1433743)) (node (lf 64324987297813) (lf 882796796832153638) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 8707745999584586399782) (lf 1826971) (lf 1826971)) (lf 3293509)) (node (node (lf 47830836387863) (lf 12080218164) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 1071965573368102982) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 963853888912908312)) (node (node (lf 10551960982613777399830) (lf 698136016963354636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430036103) (lf 8560181037701221892104) (lf 14430036103) (lf 14430036103)) (lf 7449944145) (lf 900825483422752832)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1130537656284774412) (lf 12148121765) (lf 12148121765)) (node (lf 5436416009) (lf 738667308461096972) (lf 5436416009) (lf 5436416009)) (lf 16443662549)) (node (node (lf 10268778631) (lf 7084324429206577840156) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060967) (lf 1153059503383511062) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470204565) (lf 108863462883376) (lf 134704470204565) (lf 134704470204565)) (lf 3473693)) (node (node (lf 114361021612172) (lf 105564659515436) (lf 114361021612172) (lf 114361021612172)) (node (lf 135801968320663) (lf 936845489918836784) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 8707908145663846449220) (lf 778327) (lf 778327)) (lf 3408225)) (node (node (lf 118209782145159) (lf 7896161332227578953792) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 1071984265065775208) (lf 12819292319) (lf 12819292319)) (lf 7986864231) (lf 783720904101576748))) (node (node (node (lf 4630585349) (lf 7084261376612771282968) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 1130517865209397262) (lf 12282290311) (lf 12282290311)) (node (lf 1044949476249747592) (lf 9002947934765865107470) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577896681)) (node (node (lf 1155085) (lf 900805692481929244) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 15838961772) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 129755526299716) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227943)) (node (node (lf 46732801155093) (lf 100067235512366) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 138004279394360) (lf 516147) (lf 516147)) (lf 140752589668572) (lf 3162487)) (node (node (lf 3825410069) (lf 123159664394326) (lf 3825410069) (lf 3825410069)) (node (lf 140750441906352) (lf 9445363544462503018504) (lf 140750441906352) (lf 140750441906352)) (lf 9076870068535266164902) (lf 864786796906020910))) (node (node (node (lf 13221798021) (lf 7895990173451506008088) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 1130500273425743892) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966988943) (lf 130851950936086) (lf 14966988943) (lf 14966988943)) (lf 1056833)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1044925283906158628) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 134156257230956) (lf 778333) (lf 778333)) (lf 3391803)) (node (node (lf 117110136316053) (lf 7379517383576880857140) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 1130534361507938372) (lf 1400987) (lf 1400987)) (lf 1892515) (lf 711652308504789016)) (node (node (lf 10478164998020038606868) (lf 1130512367248523272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026930679425286276) (lf 7305658325498614562824) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130307833233580) (lf 12080930868))) (node (node (node (lf 10134610055) (lf 7822320290746845429784) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 1130493676490096662) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712329) (lf 9445831926520331796502) (lf 1712329) (lf 1712329)) (lf 3178761)) (node (node (lf 96217938911367) (lf 7822203208151649861676) (lf 96217938911367) (lf 96217938911367)) (node (lf 846776247694688404) (lf 936839992360697894) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 9445831935316424818726) (lf 2056395) (lf 2056395)) (lf 3260743)) (node (node (lf 84023517546404981246148614) (lf 7822284278442500816950) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 1107994370387132486) (lf 12684992669) (lf 12684992669)) (lf 6778560549) (lf 774708756574732316)) (node (node (lf 999886538786652302) (lf 10403020812) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4899528773) (lf 8707800026287440527368) (lf 4899528773) (lf 4899528773)) (lf 7315726385) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 10403037198) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147973) (lf 9445831921022773657612) (lf 128106595147973) (lf 128106595147973)) (lf 16443416757)) (node (node (lf 10268778629) (lf 783712102170083356) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943850287122169894) (lf 16845684774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098995421161226388) (lf 135251742343216) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3408159)) (node (node (lf 3422724115) (lf 11543347244) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 1062946279485440048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 8707800060372300988486) (lf 1843423) (lf 1843423)) (lf 3195235)) (node (node (lf 7896026202252887867526) (lf 117660629778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 70922862534705) (lf 1108013062084804712) (lf 70922862534705) (lf 70922862534705)) (lf 7986798631) (lf 864785697394393132))) (node (node (node (lf 2483200005) (lf 7084324427007554584600) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1130533258372415502) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 96766955749396) (lf 44535388921869) (lf 44535388921869)) (lf 17181884660)) (node (node (lf 42333143932933) (lf 10469605404) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477613) (lf 16846323828) (lf 4362477613) (lf 4362477613)) (node (lf 9076798001593970114710) (lf 140750642741316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391789)) (node (node (lf 83418980840614172431630340) (lf 7896071250339426730030) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 138005084799032) (lf 1564861) (lf 1564861)) (lf 827427) (lf 3449251)) (node (node (lf 84122707067016) (lf 1130485978969063432) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 6124994647185017716744) (lf 680003) (lf 680003)) (lf 1908965) (lf 900827139535339566))) (node (node (node (lf 2617319431) (lf 810731500911099928) (lf 2617319431) (lf 2617319431)) (node (lf 127555161342088) (lf 1130512368053829652) (lf 127555161342088) (lf 127555161342088)) (node (lf 1071978771065159878) (lf 9445480645749396258838) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 17248813248)) (node (node (lf 10671480971) (lf 7822284265248361283614) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 1098968479434702884) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 140753461313646) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 6641530511650192507012) (lf 7896071253637961613364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 1153029267149291588) (lf 1548349) (lf 1548349)) (lf 1990819) (lf 810731500307120152)) (node (node (lf 846763051944411276) (lf 1062934733338279944) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027736550504451858498) (lf 936823494652919816) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1957999) (lf 864791188510081078))) (node (node (node (lf 13355901063) (lf 116558433779736) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 137998776074262) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 114360215797796) (lf 14430150867) (lf 14430150867)) (lf 3326217)) (node (node (lf 9597722761) (lf 810742496027377708) (lf 9597722761) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 1062940781927301158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 9445831940813982957616) (lf 6510321749) (lf 6510321749)) (lf 3457357)) (node (node (lf 87421443301511) (lf 954863182198439990) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592287) (lf 1153059506604736582) (lf 4362592287) (lf 4362592287)) (lf 15638241445) (lf 10940022812)) (node (node (lf 303139) (lf 792718755963994124) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 9445795890026731372552) (lf 57729796874311) (lf 57729796874311)) (lf 7047094321) (lf 963880284506996808))))) (node (node (node (node (node (lf 90119) (lf 116561319460940) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 936833944040112140) (lf 1368227) (lf 1368227)) (node (lf 5436416069) (lf 90169349013516) (lf 5436416069) (lf 5436416069)) (lf 7986896947)) (node (node (lf 9740205143286557491204) (lf 6641539521041959993372) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 1044920335768289302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 107763280150566) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 14027202703) (lf 7822239236948668891180) (lf 14027202703) (lf 14027202703)) (node (lf 65424767508519) (lf 1130538757541249062) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241755165) (lf 1044949469739221048) (lf 6241755165) (lf 6241755165)) (lf 3277145)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 1071971070926241872) (lf 4228243487) (lf 4228243487)) (lf 16443547813) (lf 900806791725080606))) (node (node (node (lf 1335443) (lf 6346382606463792283672) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 792718756098211854) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 140747018862606) (lf 128107132035269) (lf 128107132035269)) (lf 16577880279)) (node (node (lf 1646729) (lf 98966515908636) (lf 1646729) (lf 1646729)) (node (lf 131403384938639) (lf 16845930564) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839052823) (lf 15972810808) (lf 5839052823) (lf 5839052823)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 7896017207143898185774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1130538758212337712) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 9445831958406169002064) (lf 1843297) (lf 1843297)) (lf 3391851)) (node (node (lf 31337759301653) (lf 117661166649416) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705568816) (lf 1153051255569743899) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15638257831) (lf 107213927055404))) (node (node (node (lf 11074084997) (lf 94568200896536) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 1130538755930636302) (lf 11879637129) (lf 11879637129)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 2056427)) (node (node (lf 11610988683) (lf 7084324430306089467934) (lf 11610988683) (lf 11610988683)) (node (lf 1450159) (lf 792723704772952100) (lf 1450159) (lf 1450159)) (node (lf 6510272537) (lf 135253218738246) (lf 6510272537) (lf 6510272537)) (lf 3195187)) (node (node (lf 117108525670547) (lf 954858784151928878) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 936856485035114564) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 3383707)) (node (node (lf 237595) (lf 1130494775062216712) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 9127264264) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 13087653934))) (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 1071941933398343700) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770662473870) (lf 936831191234314262) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3227907)) (node (node (lf 1171591) (lf 10603823134) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 792724804284579878) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 9445624768634053771300) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 109963242962996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 1130531063107223622) (lf 4094074909) (lf 4094074909)) (lf 7047258181) (lf 107212584878104)) (node (node (lf 1302559) (lf 1130537656016338952) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 8707745983091911983112) (lf 13490512007) (lf 13490512007)) (lf 7449976937) (lf 12215148598)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1130533258238197772) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512329) (lf 114358605185036) (lf 4899512329) (lf 4899512329)) (lf 9224480056519836713138)) (node (node (lf 1188989885655097348) (lf 6420241642551826022428) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8707709976289488437388) (lf 1130534358420930582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135043605) (lf 140748629475366) (lf 64327135043605) (lf 64327135043605)) (lf 3326231)) (node (node (lf 96766553849992) (lf 7379562415175108132908) (lf 96766553849992) (lf 96766553849992)) (node (lf 93694038668630720082395158) (lf 1130511270421233712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338135) (lf 8560226106682844512324) (lf 6510338135) (lf 6510338135)) (lf 3539291)) (node (node (lf 100615985488007) (lf 954868679756578880) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 1130538760359821392) (lf 12953575599) (lf 12953575599)) (lf 7986815079) (lf 10940039198))) (node (node (node (lf 872488965) (lf 6420178589958019465240) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1130511268139532302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044949476249747652) (lf 936826793187803150) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577650871)) (node (node (lf 13624254603) (lf 7822284264148849655836) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 13959913552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 108864805060676) (lf 118211661586583) (lf 118211661586583)) (lf 3326245)) (node (node (lf 46731190509587) (lf 7822239238048180518958) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405158271937314840) (lf 138001997414456) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 141302345474257) (lf 3482023)) (node (node (lf 3825410071) (lf 15033172044) (lf 3825410071) (lf 3825410071)) (node (lf 1153027620231151792) (lf 1130538762373087342) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781959) (lf 11543273516))) (node (node (node (lf 13221601413) (lf 7379481339386699038744) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 1130493676355878932) (lf 15637815461) (lf 15637815461)) (node (lf 14966988999) (lf 8560172037099036901396) (lf 14966988999) (lf 14966988999)) (lf 1720439936224313406)) (node (node (lf 11611119757) (lf 95668115193886) (lf 11611119757) (lf 11611119757)) (node (lf 12953460909) (lf 1130511269615927332) (lf 12953460909) (lf 12953460909)) (node (lf 5704851481) (lf 140751448047696) (lf 5704851481) (lf 5704851481)) (lf 3211577)) (node (node (lf 117108525703317) (lf 117659421818926) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466539) (lf 1062957274601717828) (lf 1466539) (lf 1466539)) (lf 1876131) (lf 3506559)) (node (node (lf 1269907) (lf 882790748243132424) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 140746616209416) (lf 117111478853765) (lf 117111478853765)) (lf 7315497005) (lf 900818886352986164))) (node (node (node (lf 10134560903) (lf 7896071238244798824472) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 1153006726691160084) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223437) (lf 9445624760937472376854) (lf 6510223437) (lf 6510223437)) (lf 3482023)) (node (node (lf 96217938911371) (lf 123155906297886) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 1130511269750145062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 9445615762534310641702) (lf 1728715) (lf 1728715)) (lf 3342661)) (node (node (lf 47832447000599) (lf 116560312827956) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 1130534361642156102) (lf 12953559197) (lf 12953559197)) (lf 7315693605) (lf 10939990040)) (node (node (lf 10551960982613777399822) (lf 698139315498287116) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486466154191170060422) (lf 8707754990291166740488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449944113) (lf 900827140743299136)))) (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 1107970729880502284) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 9445471633052583362572) (lf 57729796874249) (lf 57729796874249)) (lf 16443662517)) (node (node (lf 110511187370119) (lf 774704902915325980) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060943) (lf 11007123492) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653364932) (lf 129754184122416) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3490077)) (node (node (lf 114361021612168) (lf 900814488574951468) (lf 114361021612168) (lf 114361021612168)) (node (lf 855784546461073558) (lf 1130517867491098672) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054815) (lf 9445795923012080205892) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 6715326495144419672198) (lf 8265096213702441074752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226783) (lf 1130534363923857512) (lf 12819226783) (lf 12819226783)) (lf 7449927751) (lf 878297596391964716))) (node (node (node (lf 1409392645) (lf 8264852997332330070040) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 1044920335231418382) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249731208) (lf 9076734911060837531662) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17249001705)) (node (node (lf 24740957888523) (lf 109961632350236) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416622125) (lf 16846258284) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 130855037943876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260711)) (node (node (lf 29139004465157) (lf 7379562416274619760686) (lf 29139004465157) (lf 29139004465157)) (node (lf 516139) (lf 138004547862584) (lf 516139) (lf 516139)) (lf 140752589668560) (lf 3252619)) (node (node (lf 3825410057) (lf 698134917183275016) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 81372987424776) (lf 565315) (lf 565315)) (lf 1908841) (lf 900815587817930787))) (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (node (lf 127555161342116) (lf 137998641856532) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040730767) (lf 9445471638550141501462) (lf 16040730767) (lf 16040730767)) (lf 8657838145)) (node (node (lf 9961448981879698046982) (lf 8264961087021922041886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 92487031301390908245950482) (lf 1062939682415673380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778315) (lf 135255768875116) (lf 778315) (lf 778315)) (lf 3506491)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1098986071620747332) (lf 2056363) (lf 2056363)) (lf 1990891) (lf 774708756306296856)) (node (node (lf 10478164998020038606860) (lf 936833943771676680) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670170696942895236) (lf 8707610875103090622472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906717868) (lf 12080144436))) (node (node (node (lf 11208351879) (lf 109961363914776) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 747682760361295894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1843409) (lf 96768029491236) (lf 1843409) (lf 1843409)) (lf 3211529)) (node (node (lf 10671480967) (lf 7895990184446622285868) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319574692) (lf 1130517866820010022) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 1107982273275691056) (lf 1663131) (lf 1663131)) (lf 3293511)) (node (node (lf 87421443301523) (lf 7896071254737473241142) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 1130538759688732742) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 878297595318222876)) (node (node (lf 999903581552459926) (lf 738675560435449868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 9445669789237164769288) (lf 57729259987013) (lf 57729259987013)) (lf 8657936433) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 738675560569667598) (lf 15369281669) (lf 15369281669)) (node (lf 110514274869385) (lf 9445408583757311688718) (lf 110514274869385) (lf 110514274869385)) (lf 1103514964915290292)) (node (node (lf 110511187370117) (lf 7822203199355556839452) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122169870) (lf 11812429872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 140749300564016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440927)) (node (node (lf 10134659219) (lf 7896161321232462676012) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 1130533260654116912) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321375) (lf 9445669823322025230406) (lf 15101321375) (lf 15101321375)) (lf 3260771)) (node (node (lf 7896026205551489900678) (lf 123158187999296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11806208975238779568176) (lf 1130538761970434152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6912794663) (lf 864785690951942188))) (node (node (node (lf 4630683653) (lf 7379472332187444281368) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1071941932995690510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 9932570644) (lf 59928551710733) (lf 59928551710733)) (lf 16510779624)) (node (node (lf 42334217805837) (lf 7896161312436369653788) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 16846340214) (lf 11879702701) (lf 11879702701)) (node (lf 6510272597) (lf 114362497499206) (lf 6510272597) (lf 6510272597)) (lf 3457325)) (node (node (lf 86321931657363) (lf 105564793733166) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 138005219033144) (lf 1548467) (lf 1548467)) (lf 942183) (lf 3187075)) (node (node (lf 10268885140) (lf 10402988040) (lf 10268885140) (lf 10268885140)) (node (lf 1614019) (lf 7231799291609604079624) (lf 1614019) (lf 1614019)) (lf 1908937) (lf 107214061273134))) (node (node (node (lf 4764803079) (lf 7822230218754297856024) (lf 4764803079) (lf 4764803079)) (node (lf 127555161325704) (lf 936833944576983060) (lf 127555161325704) (lf 127555161325704)) (node (lf 999913480043151502) (lf 792716001547780118) (lf 999913480043151502) (lf 999913480043151502)) (lf 3162371)) (node (node (lf 11745222795) (lf 7896071241543333707806) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 1130537657895387172) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 140753863966836) (lf 1810643) (lf 1810643)) (lf 3408193)) (node (node (lf 7822122132367603810436) (lf 105565196386356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 1153059506470518852) (lf 4362575925) (lf 4362575925)) (lf 8929278100447367282850) (lf 819744752580083736)) (node (node (lf 990878240020267148) (lf 1130533257969762312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664485213765386246) (lf 1062924286098341896) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 909359) (lf 900819991971561526))) (node (node (node (lf 13356032135) (lf 8265105198911463276568) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 1130511268676403222) (lf 130304007577765) (lf 130304007577765)) (node (lf 16309199059) (lf 129753378816036) (lf 16309199059) (lf 16309199059)) (lf 3195149)) (node (node (lf 11879440525) (lf 7822230229749414133804) (lf 11879440525) (lf 11879440525)) (node (lf 1098981675319459988) (lf 1130533259983028262) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 936856480001851448) (lf 6510321741) (lf 6510321741)) (lf 3539277)) (node (node (lf 100615985504407) (lf 12214435894) (lf 100615985504407) (lf 100615985504407)) (node (lf 532543) (lf 1044949473161969744) (lf 532543) (lf 532543)) (lf 16443613413) (lf 10469531676)) (node (node (lf 319523) (lf 85221546852364) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 9445831918823750402056) (lf 44535120453641) (lf 44535120453641)) (lf 13577380159482921549872) (lf 13422362659))))) (node (node (node (node (node (lf 548871) (lf 117660831105100) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1044920335097200652) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 96766418878476) (lf 57729796874309) (lf 57729796874309)) (lf 16577896691)) (node (node (lf 1188989884648439812) (lf 711654508132024348) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 1130531059885998102) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7852433477) (lf 114360350015526) (lf 7852433477) (lf 7852433477)) (lf 3277077)) (node (node (lf 14026907785) (lf 7896026213243641315372) (lf 14026907785) (lf 14026907785)) (node (lf 65424767508503) (lf 1153012774474874918) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 1062963868517138488) (lf 15101305045) (lf 15101305045)) (lf 3359067)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (node (lf 516143) (lf 1130534362313244752) (lf 516143) (lf 516143)) (lf 15369543845) (lf 900827138461597726))) (node (node (node (lf 1597587) (lf 6420169582758764707864) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 85221681070094) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 9445471634152094990350) (lf 114912455598217) (lf 114912455598217)) (lf 16577880247)) (node (node (lf 13490135177) (lf 7822239228152575868956) (lf 13490135177) (lf 13490135177)) (node (lf 7010555477762724118670) (lf 13288128539) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7986667543) (lf 16375513144) (lf 7986667543) (lf 7986667543)) (lf 3227941)) (node (node (lf 1220629) (lf 98967723868206) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 107762541953080) (lf 35737953542169) (lf 35737953542169)) (lf 6510338129) (lf 3285391)) (node (node (lf 1677910037) (lf 123158724870216) (lf 1677910037) (lf 1677910037)) (node (lf 11806492703664571351088) (lf 1099009161364930670) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16577847527) (lf 954857684640038947))) (node (node (node (lf 13221568645) (lf 6641611576436974796824) (lf 13221568645) (lf 13221568645)) (node (lf 15637815463) (lf 10403086356) (lf 15637815463) (lf 15637815463)) (node (lf 100344827939109294114947140) (lf 140747421515796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1720445434319454270)) (node (node (lf 95118293049483) (lf 7895981169550786134046) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460911) (lf 90170355810340) (lf 12953460911) (lf 12953460911)) (node (lf 5839069209) (lf 140750776959046) (lf 5839069209) (lf 5839069209)) (lf 3277107)) (node (node (lf 117110136283283) (lf 11677564974) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 1130517868833275972) (lf 1564843) (lf 1564843)) (lf 1925349) (lf 3408255)) (node (node (lf 253979) (lf 792718755695558664) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904130) (lf 107761266884616) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040943819) (lf 819754099167117364))) (node (node (node (lf 4764917767) (lf 7379562404179991855128) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 1130534358286712852) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 7674728322658879438870) (lf 1712209) (lf 1712209)) (lf 3260675)) (node (node (lf 11745353871) (lf 116558836432926) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864357) (lf 1130500274633703462) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 792724797640802342) (lf 1827019) (lf 1827019)) (lf 3195205)) (node (node (lf 1237015) (lf 954862082686812212) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 1062958374113345606) (lf 4094009373) (lf 4094009373)) (lf 7047258149) (lf 954852741401444376)) (node (node (lf 10551816850382935736334) (lf 1130538755527983112) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 118210990497927) (lf 9445615746041636225032) (lf 118210990497927) (lf 118210990497927)) (lf 7449976881) (lf 12214362166)))) (node (node (node (node (lf 1106053) (lf 963886874261880899) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1071941932861472780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 129751768203276) (lf 57729259970569) (lf 57729259970569)) (lf 2007157)) (node (node (lf 10268778631) (lf 6641602571436743295004) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 1130537656955863062) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 11811618864) (lf 134704470319301) (lf 134704470319301)) (lf 3375389)) (node (node (lf 114358739894408) (lf 7822284272944942678060) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104730989123407855638) (lf 891809493645049904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 8707800059272789360708) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 118208171532423) (lf 963875879145537600) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 1062977065811017832) (lf 12953575583) (lf 12953575583)) (lf 7047274567) (lf 10603749406))) (node (node (node (lf 1409359877) (lf 6641539518842936737816) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 891797947900542990) (lf 12282355879) (lf 12282355879)) (node (lf 936859236700815496) (lf 1152999578522812430) (lf 936859236700815496) (lf 936859236700815496)) (lf 1112522164304265398)) (node (node (lf 13624270987) (lf 7896071240443822080028) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 15570526312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 114362363281476) (lf 135804116066455) (lf 135804116066455)) (lf 3162407)) (node (node (lf 29139004497941) (lf 7896026214343152943150) (lf 29139004497941) (lf 29139004497941)) (node (lf 516157) (lf 114359611818040) (lf 516157) (lf 516157)) (lf 1153045214564942032) (lf 3195253)) (node (node (lf 31337759285257) (lf 117661971955796) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922748) (lf 1153052356893474926) (lf 140750441922748) (lf 140750441922748)) (lf 16577781927) (lf 13087637548))) (node (node (node (lf 11074183301) (lf 783709903146827800) (lf 11074183301) (lf 11074183301)) (node (lf 15637717129) (lf 1130494775867523092) (lf 15637717129) (lf 15637717129)) (node (lf 16040730823) (lf 8560226080294565445652) (lf 16040730823) (lf 16040730823)) (lf 2105473)) (node (node (lf 95118293049477) (lf 6715425577628246376478) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581233) (lf 891802896575283236) (lf 1581233) (lf 1581233)) (node (lf 6510157849) (lf 130857453863016) (lf 6510157849) (lf 6510157849)) (lf 3277113)) (node (node (lf 99516071190661) (lf 123156980039726) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466523) (lf 1130533261996294212) (lf 1466523) (lf 1466523)) (lf 1925351) (lf 3539327)) (node (node (lf 1269899) (lf 1130511267736879112) (lf 1269899) (lf 1269899)) (node (lf 1026937276696404162) (lf 8707601867903835865096) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906717924) (lf 954862087988478004))) (node (node (node (lf 11208302727) (lf 8265006119719660945432) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 16845553686) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 8560226081394077073430) (lf 6510223433) (lf 6510223433)) (lf 3514795)) (node (node (lf 10671480971) (lf 6715398563727063498796) (lf 10671480971) (lf 10671480971)) (node (lf 103915996881045) (lf 891803996086911014) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 9445624769733565399078) (lf 2056403) (lf 2056403)) (lf 3162439)) (node (node (lf 30238650327059) (lf 117659824472116) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 1098987171132375110) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 10201096216)) (node (node (lf 86441664369572064459407374) (lf 1130484879725854732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 9445624753240890982408) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 954868679756505152)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 1153006726154289164) (lf 15369347237) (lf 15369347237)) (node (lf 7047028745) (lf 9445480640251838119948) (lf 7047028745) (lf 7047028745)) (lf 16443547861)) (node (node (lf 10268778629) (lf 7895981168451274506268) (lf 10268778629) (lf 10268778629)) (node (lf 25841409253391) (lf 16845668388) (lf 25841409253391) (lf 25841409253391)) (node (lf 990909030104334484) (lf 130853695766576) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522845)) (node (node (lf 114361021595784) (lf 109962706092076) (lf 114361021595784) (lf 114361021595784)) (node (lf 1107989974220161190) (lf 1044931880975925296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778271) (lf 9445831951809099235396) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 116561118134336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864796144030826654) (lf 1099005862830047336) (lf 864796144030826654) (lf 864796144030826654)) (lf 7449927719) (lf 810742501865848876))) (node (node (node (lf 2483134469) (lf 86871619387416) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 1130531059349127182) (lf 15503515783) (lf 15503515783)) (node (lf 1925323) (lf 9445831922122285285390) (lf 1925323) (lf 1925323)) (lf 17248985321)) (node (node (lf 42333143932939) (lf 954848888547278876) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719405) (lf 15973179502) (lf 3288719405) (lf 3288719405)) (node (lf 1108003719927611542) (lf 134153572876356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309863)) (node (node (lf 46731190509573) (lf 864786791067549742) (lf 46731190509573) (lf 46731190509573)) (node (lf 417835) (lf 130852286480440) (lf 417835) (lf 417835)) (lf 140752589652176) (lf 3277175)) (node (node (lf 84122774184073) (lf 1130481580922486792) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 9445399573259522048008) (lf 581699) (lf 581699)) (lf 1621353597059760200) (lf 900815593925050414))) (node (node (node (lf 1006706695) (lf 6715425574329711493144) (lf 1006706695) (lf 1006706695)) (node (lf 1044931881714614408) (lf 882790749048438804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040681671) (lf 6494001593950499291158) (lf 16040681671) (lf 16040681671)) (lf 8657838145)) (node (node (lf 1215988393071165446) (lf 100066161770526) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12282405043) (lf 1071946881670430756) (lf 12282405043) (lf 12282405043)) (node (lf 778267) (lf 140753327095916) (lf 778267) (lf 778267)) (lf 3522875)) (node (node (lf 117108525670533) (lf 7379562419573154644020) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 1107993270875504708) (lf 2056347) (lf 2056347)) (lf 1925315) (lf 783709901133471768)) (node (node (lf 85837127663780156267462668) (lf 1130517864806744072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 9445480638052814864392) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 130307833233580) (lf 13087703092))) (node (node (node (lf 13355835527) (lf 963853888912982040) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 1130494776001740822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206729) (lf 11006312484) (lf 15101206729) (lf 15101206729)) (lf 3260681)) (node (node (lf 11745222791) (lf 95669054717996) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574676) (lf 1044926383417786406) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 1153018270220484656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342663)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592311) (lf 1153030364848504859) (lf 4362592311) (lf 4362592311)) (lf 16443580645) (lf 810737553593761820)) (node (node (lf 999903581552459918) (lf 747682759690207244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 40136939708425) (lf 8707908112678497615880) (lf 40136939708425) (lf 40136939708425)) (lf 7315529777) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1130493675953225742) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 96766553096206) (lf 128107132035271) (lf 128107132035271)) (lf 2023543)) (node (node (lf 13490004101) (lf 7895990175650529263644) (lf 13490004101) (lf 13490004101)) (node (lf 131403519221931) (lf 1269816) (lf 131403519221931) (lf 131403519221931)) (node (lf 1098999269653250196) (lf 13153894456) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490079)) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1071953478740197424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 8707908146763358076998) (lf 1827031) (lf 1827031)) (lf 3178857)) (node (node (lf 7896026205551422750854) (lf 954873077803089992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96718788228421268288241712) (lf 1071986464089030764) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040927463) (lf 900814494413422636))) (node (node (node (lf 4630814725) (lf 774702703892070424) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1130534357884059662) (lf 11879637157) (lf 11879637157)) (node (lf 59928820162629) (lf 107762072190996) (lf 59928820162629) (lf 59928820162629)) (lf 17181884648)) (node (node (lf 9887652997285959254020) (lf 116558702215196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783085) (lf 17181925504) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167561) (lf 127556637229126) (lf 5839167561) (lf 5839167561)) (lf 3522861)) (node (node (lf 99516071190675) (lf 900815588086579246) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 140747891277880) (lf 1548459) (lf 1548459)) (lf 843843) (lf 3219847)) (node (node (lf 84122707067016) (lf 16845438984) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 7305586267904576503816) (lf 1630403) (lf 1630403)) (lf 13355938164705535279146) (lf 11677319203))) (node (node (node (lf 1543626759) (lf 8264952076524132401176) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 1130517865612050452) (lf 3154485291) (lf 3154485291)) (node (lf 1071971074081079438) (lf 9076590800270807924758) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 3187075)) (node (node (lf 1171595) (lf 105563719991326) (lf 1171595) (lf 1171595)) (node (lf 16308953267) (lf 1107975678689460260) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 9445480653445977653284) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 7822230220957885309074) (lf 900818886621462580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 936857584546742342) (lf 4362575917) (lf 4362575917)) (lf 1876069) (lf 864780748853870616)) (node (node (lf 990895282651873428) (lf 1071941932593037320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736542807803314182) (lf 1152996279987929096) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943791) (lf 900819985864613942))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1130512368188047382) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 130852890460196) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 14026924173) (lf 98967589650476) (lf 14026924173) (lf 14026924173)) (node (lf 1499191) (lf 1071947981182058534) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 1044942872669356088) (lf 6510321693) (lf 6510321693)) (lf 3408215)) (node (node (lf 118208171548823) (lf 7896161326730020814902) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309039) (lf 1130531063778312272) (lf 4228309039) (lf 4228309039)) (lf 15906676933) (lf 13087506460)) (node (node (lf 352291) (lf 137998104985612) (lf 352291) (lf 352291)) (node (lf 7047028807) (lf 9445372553860781031436) (lf 7047028807) (lf 7047028807)) (lf 13577380159482921353264) (lf 13423108168))))))
set_option maxRecDepth 524288 in
private def p22662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38461da85651c2139966ae839c9cc30edc73043cb876a0f2a731c1fd045938fe0fe85911c7d08f603c8205062608f2730c4a507c1385e0fe8e169cbf16447134e5d815a13da72dc5631be539662e085ce9caf1b9c0444e559b82020a729c3bf00f612bc1f64e518e6e1c9c35a808c9c9301441e9446380b63922195c39b0655117e22f84e708c51abe18286af01191a0639e86808da31d1436883389c9f16ec2ae4e2783fa389a70fc4a51c3d39362ba8d6487bb0edc1ee4e1f876e167470f8e4b860638a2711c0691c4638a2724c59b011a180c31187390d71127e316831a8937126c26e849e9c7701a471d4e239c461ae21eac3bd07a9387e70f83e08de3036434186f09c8f142c0ee4e4589da139c2584e43867e0a9a720c38b062a0cf41d546898e7a1a2229dc3070c4514e629d85391c7f0c0c1164e3d877a01341e94e3b9c42387c0464e3980ba38967128088811b07f40464e37876e0c2c2548e291c3f387c37a4e35877e15d4026841b07a538ce2ca83de9c6306140e04e2f80ba388239cc6d90e711c6e39f871b0a851cce39e87328007000c0b94dd183fa016c046c59b1ba1022e0458001011938b61da8033079536f62ce8db88dcf36f43734e2b80663852714c1fd0b3a08b26e1c1fd03520c0c6e1808a9c4f0a441154e258cf6388e36c86f71b9938861db859909460f8270fc70f0d6d38762b085b69c3716dc70ccdad0e3d385e149822a9c2b0ed42b78487079512e62de8432896f12dc27284b89c27181c2c1855c9c2312241e54d4d877a3532707c05902e6000c0444e078616381a254c59909520f82706cdf300ba1c8c33cc089063b1c3c33c431b86360d1418e4e0783fa381a0ccc0e903311cd635986838e6a1a0a705c00f032d38260fe822b1b820222703c59100ca08b2345c7270d150bf623a8da885f30bf419e82f89c0b071c28783890c9234f40f54e038a3e0f8c2584e018a0e37fe28c85309bfb05fc29084b49bf7053428584989bf325746fbc35d06be23fa0cec1b5036230f20ccc19d0036066266eccdd19020bac6234df59bea30f40d68c389beb06cc0d38c508bb304740ad45d58a0e14c22a3c5d90a8e175235ec72d0d791afe37286be9be7163c2db48338b0e088a418c5c10bc503be0778028905f20cc4178321106137c61c883149bdf15142a385e29bbf196429a46bb9bbe1aea6f6c57f1ac937ae2c880691bd316dc6f3c65f0e3d083e0fd803704e2083a6f2c11d02c1378e0ac82f69bc3147c27b4ddf8e821d1a6ecc1451bb13776102823d8b5e08f229bc51b0a62137c22d43d7877a141c1eb45358a6e136c29a46d78e9e0ce437286d69bb714842584749861e1cee3a486c98e761b226ecc50b074d07de1ca81f690bb122c42e41e1839207826ebc38d0bc5375628e853088fb11f4306472f8e7e1cba6e9c20704c600a26dcc05d1b713746182822c8ddf19cc32fc65f0dde0f7a6e7c01d0ab937362ce83df876e0f7a6e5c2a30bc5372635487318e4e1cc26e3c34106a60a0a6e2c2050b5615726e1c22d1b83352c3394dbf810e1a963528dbd8e7e19d26ddcd4b0e3d36e61db83df1b6f021c6dac6ef0e7a19ca6d9cb3b05ca29a2305c55d0c86182c27b4db186f20e7a1e4c3b5079136be1db83da9b5b1cf43774dab83f6083a304c6430c1136a628d85308c13182427b4da78aca102c2db46af86521abc39e86ca9b4b04740ae4d4f8726353a6d1c1c7070205a40f543b38a560e8c38a87170dc107d60e581f482cb194c4ce415f82be004c0b243b187660cec1d8466380a20f42330c00d0cc619826d0c52b0c96367e69d87109b3b0afc6b04d9b8af20f3a248c567041d123e247849109ed361e00380011b0d36661df841f0b460fb26cbc2d7062d365643986cc8d9f1c9c3674d93877a0f5a6c8c3bd0406014c0144d8f890a13426c6c57f07ad362e51f8a3d09ed36262c3805307a521ce39f86a48d5b1224439411f823e0d62334c6690d5902c60e780b09b0f15942db8d6707951c1639387049b0b114422782ac9af30cfc15646999af21a626c1c5db05593606388852a9aff081411e4d7d823a0652697c5091a5d35ee13082bd055935e63a287109aef055c0a280289aeb05040a8802883bf142c0ef41f78a46072c07c81f69ae708142d8823c8dd31ba433fc7350cfd35be0e48d6e8d0f1c9c3434d718e7e1b9a381c7410d751c0638b87028cd719ac3804d6f86da0782375c6eb0e1e1aaa6b6c5bd086935ae0bf81c09ad3001c0008565079216dc6b3c6e70e7e1c826b2c5c10ba1358e16183aa8e871ca42ff472b84c20aa2394c7430e8a1ca2336c66d0e5535861b583aa863f0c7c1a682b09abf09841444d5d8dba1a463a086909ab7084c1b782829ab30d7c48b4d5785ae3556130836f06b1354e1b8814b074d35460a981c29a9f072c0be81f49a9b160c1ea4d4b8e7a1aba1d2cd3107491b8e3a7839f0ce319c43714d49812606040e046c38e5a1b0a360c7450d81351e08e80289a8b072c0fb4d4388f612626a0c6db1a7f1d1434c4d3d8e9a1a7e38b869e9a771d143a14d3987560cf418b4d3786d20eaa69ac36f050934ce1d18d318e861d1436d4d2f86e60782337c66f0d29077e0e4814d03bd0e9e0e481de874b0e9c19783a49a5b071427f836103a534ae0e3851106f607aa694c0a70385349e19283770749) (ReplayFast.packedGroup 6 0x84c16c82f29ed7059c73b4f6381963d8a7b4c64f1e953d9e10982f29ecb17743254f63818a00a27b0c0df01613d7e1658f5d8426094a7adc2d705ed3d6639d86488d931b2434e4f578b060f4a7aac3730a123c727a9c09303813d4610982f49e9f11ec2594f4d87d215727a5c4750a693d260a982f69e8f141c17e4f4580ea00a27a1c5dd0e853d0628d85329e7f01ec6be47438e86192a6a7c51d1a9d3cf6361829a9e4b0e547924f3b8712192469e81ec9e7304bc0e94f37869a0a1279ac47b09293cce1d58f31868e0a12225c4d508953cbe0ac83a69e3f3c7c3264f2d8d8e1d32795c6210c913c8e32c8f229e531464299450186c6140405e8f278272075a792c0e71c253c8e28385329e430b3c1d84f1f8e021d3278ec0cd03c13c6e13285ce9e330e2c69b4f1782ce187c18c4f15845e0a9a62cc5091add2f4e28481e0875f0e2c1d74bbb98b22f4c034806717752f4e62c8bd300ca2efa62cc05900b6017462c4db580b610042ce80891b6a0f82789c5731d9501c621180709b2b3b5c1738d949e23015c0414f0f835e3b24786c6a501151bae01f8ed70dd638520ecc04902c607240ec84f69a8f01cc6a34f0b8b3a08aa784cdbf1d953c1e18e808a854b01d41524f058242056a781c0311b7e3bb2780c1b501153bfe01981b51caf395c70a4e8f891a3a3a77ec0330e4d3bee2c885b69df316446d34ef78152089c330c0d502de198275ec02f081a3af277ac57105d6020c35282109cdb15cc736432d87360cb2779c6770d9e0ca2778c31d01053bbe02683d09ddb159c7654eeb8b0e014c6c94ee9805a36e2773c03301113b960168057010d3b8e20c8e3c9dc3068c0444edf8ae63af276ec579084a38f26a6c0511a993b3e2bc8ece9c2f165c70b4edb8b2e1c3a76bc2e71dad3b662b983c89da3165c0168ed09daf15c41084ed585ae0c626cacd9506513b4e2cb805b1da30a640438dc104553b3e20d83d2810b015c7198db501093b3603087349d9700dc1358daa9d9300f417282109d8f01941818e628e6b02a439a4de980d216442b283f51bd13afe01f83f51d7e0842762c2d707220c62761c4db09693b060bc81249d7f21cc3908df29bc311ec6f044e589ca14c2334c03f0ae63af417286ed0cd2084275ec48907953aee1b583ab068e0a2275cc6d70c8d3ade28f84b09d6b21cc1084e9386063a4a736c03f079608442428e6c854b0a942d58d7e9d433a846d74e6180ce3982759c38b07591bc60318e33052a1bc2758c2d705e53abe27284ed08c13ab627584f508b93aae2ba8e589d53124c6c94ea78a9e173a752c61b09291ba62b580a9007209bc06086e907913a8e24a81609d431c143794e3f80ca38fa739c5651ce53a7e28d85d49d3b141c24b4e9b8a4a196a74ccdad1b993a5e2b285b69d2b17043864e938aca08b2748c5630b6d3a3e2b783ca8ccb199406c4e8d808e3a2e2bc83d28e6b0a4439a4e89872607c2743c2d902493a1610280288ccb1a0c3324e8389ce14c26a6c4931a9901c6038873e9d032b3c56884f6863f0e4418f4e7f8a4607ca72fc0611cbd39f62c8822a9cf716a41f64e6f8c82181c31f4e6b80c6384235cc6b91b99396e2bf83d29c971394276845c9c930e4418b4e37818600a270fc6590761384e28e8d448e6b036439a822a9c2337342ce82910d731bdc35c822a9c1b36a428d8e788d0f1a1c0064e09832e066c1c985231a891d1631b83b08e8316c41f6473f8b460fb239ecda90a3639ba39bc3bd1c911cb602d8e088e4f100c70647258b2239aa357c05b0d5d1c760348e1e8e2f0ffc72d471580ae397a231c30508c51c3e02d8e268a73019429c470d877a384a385c0691c6d12a61db84a88e1301a4725449183f612420e9c1c503a5079e0e381e683db071c0f6421183f608420eac1c503a9075e0e281d683a307140e843c7876a0f1a0f7c1c703dd07ae0e381ea83d3071c0f4422783fa089a1f0c3b707c108ae0fe822a845307f411446e588163842350c6e50d411a5e37286968d8f1c5c36346d98e2e1c5233dc6d90cf51bd638786f48df71cb437d45bf8e8216fa362c7410d890ce63a083388da71d1436946678e4e199a383c7270e6d0b5639f82d48cfb1cfc33e465d8e7a19722dfc7250b7d150e38e854289b31c3426c46d38e0e1362363c70b09b11b1638484d886731b4c19c42d58d8a0b52333c6c705a90036333800c8ccb1994006465d8cba0032723c1c91c8d38ce0318e329cd314246ea4e2980d238a2717c4011c5d20ce101883288fb190c23e420f8ada083a6e6c0691b99198e1de86629b3b0e346ce4d8d877a36326cdc3bd1b3534be0e48d2e824b0734092460d8c8618320edc1c903b507760e481dc83c707240f142238406088a1e8c3bd07a10fb61df83ec83e7072c0f941f9839607e20f8c1cb03e10f4e1de83d2879f0ef41e74e538b5a394a6b9c07d1ae536261de8d889c370d341a3831687b7163c1db8e1b07b536860ba8028851b102c6d0422d8b2207f4734822c850f0a1c19f828c9cf3137c2304e77824e06f273ac0a901b1384601e8e109ce716347348e069ce3136c737c4df08b9355e2bf8e3c8dab0e446ab46958d2a0ce438b86d49cdb0b840b046b98db21ae26f3c58f1bcd368601e8da71ace384239cc50f1b411a3639c868c9cd70234734cdbb0b6d399e2b2858f1bd1)) (q (ReplayFast.packedGroup 6 0x106c1db805d1e12020c1fb83fd168a2e2402882fb14ba0bac44788fb016e04a432e441b8102044422c85f716bd0306195856d1d961aac18e865f006e00ac22780c11e123b9402e8455145d03060028401068209bc1a9828916de082c1a084e3069e13c42068b4100a20bec52c849905d6122c47e40058ada3b2c355831d0d4e19fc137802b0836030400280a91e12020c20081b51656116451346e78802104c5af441b8ada00ac1a083530512110c37380510dea0fbc212841b1e1201745af46f584de366c31b861b11fe1bd42fa8b3e8deb17d41728a6c8dcf111431b85f516b50cae137803700560d041a98289039a073c19586e71b22013c10c86f50eea11145938aeb14ae06bc02d80830ce6352c046863316ad1dd60e4889511f6138c27887750272125c48c477594ae16f420689148deb246c2228b2716aa295c17488fe8dcf0204129467d87921b9c043432b8f7a197c1378081006e00ac00b84e309e2090c3ba8a1d02220cac05486f50cea19f40608445159601442bc84251b36371430984988eeb11542fb8c7a86571ef432f859f006e0d041a98289143a02a419585df1afd1bd601586f4865709bc01582ff0eea19d433b867d0d9e03042228acb00a2292c3ca832906560ba4571863715b51ef61218ac68dd31114374448d891a0bac47e47a3835e2c9a3d0c45117091e560d78ac68eeb3c045b3802b09ea13ac27184f107de06d47888083143a017402c8e8114e211443a0818518f6110c41f46f5836a3c4232fc5e7156d00de0e681cf0cbe00dc10186f500521e543ba826f17011dd61a981c90692282c5cf87a105522bec14987bd017a1dd23d0c2430bda2e3a3cacab306820d4c14481cf039a00dc10180290dea082c32f83491f7e0aa43d18e10806f197c1a08353051207341a481cf13b62d9c01b82a9040a1ebc014403796ce07340e787951c221e8c5cf8ad5052600dc57d82050f4200a23d1c7950f4613d40e684eb039e110c2228fbd170a116c14983bf1d0a2bca7dec1cd039e11cc7e080290a9a0f4c7de4fc1877a3ef62f38b509c23282c5c0c5e7141d2d9e5b38fbd14152d9e135826f15a92d365a6829505222bfa5a6c4f509d6138c2788a210526362a4edc34106a60a2458d89db13f5197e1a083530512197c58d89fb0dea276e5628271039a073c3d18443088a2c4c58583bd005208142a683d3084e109412b46f593f62c6c0e681cf040636440148b0b077e11142b58039161e1bd43fc83c9014a1bb44e3867b1f891bd61fa83f7162e093c4e3465f86820d4c14481cd0692073c7e086f50cbe0a9c4ed82031b2200a41df8b4d13ee27ac5008a0300c238441fa83f7140e093c4da4b4d84de2d9c3ca49db86920d041a982891f82197c15386f5039a073c5a6826f13b61e5401483bd16cf1e8c2228aeb052228aa5a6c9f713d627d4148826d0f29276e1a4834106a60a247e0865f054e15642a985e28cbf1bd41a0835305123f0422c8455039a073c5a6826f0f46276c22183bd1b222bcc5af802918f61674034854d041e0f4c35183ef0cbd2d3622a85f7140928e66e080868f4b0dec1d047a3839a073c3d187a50051276e4ed8443087e28024edca05088a2d1237ac34106a60a247e081cd039e2bec37a80290406153451c8b4d17022d9c2ce8a0b04062b5401b854d07a60fbc6dc80a513b52e061e9841d0836095a51cc34106a60a2457d820315aa282c1358f130d461e8c6a58441170228e42278b66947316740348a388deb0d041a982891f822bec50583bd077e2d345b380390b3a01a437a8ad504d615cc3d28dab08821a8c5c08d4b1473389c22a8a388deb2bec1df8b670b3a0ef45a680390dea2e3c12789db07ee36e237acafb077e2d9c034859d077a2d341fa8fc31f921bd41ef4fc98d6e397c2fd8a3902062e027e1c5b504b53f060e681cf040a00a41de83bf1f86282c5a68b6700723f0456a82410486276c5c7840f1f8f163c6dc4fc1877a2d3401c826b0f431e845c783bd169a15cc01c83bf16ce09244ed83f71f811e861df8b67077a2d341fa84910f421aac052831d13b63f1602e80869f873efc13687ae9f8301747844fbf877a3efc13787a5088a2b2c12185f316913efe4fa82430be6281a3cac1cd039e1e543c980289f7b09b44fa4fbb817a07527dcc153037d3ede1e183bf09653ed6290862d032212d22e3c6450b8e13da7d9c207040a0a9a057c50b015e02ac27b834303c13ec627f8f389f5f06240c780289f5b143c0e284ff0d893e661788f989f57099c1564fa9872614840c881f49f4f14840bf81f29f4b14840bf81f4831b0e4c0c681f09f4713b427384b49f4334ec69f83891f0e07b42ed80d308c93e7e23d851f07c6380c2598e058c3e059c7024f9d858a04520f7c38903dd3e6e2aa861c9f33161411142af8462094a155c2af068e0aaa7cbc14d1c8d3e0e1b88f829f2b053424b4f93830607027c8c57b04453e3e2848d529f1b120c0924f8b856e097c2e680bd04ed3e262ee8f878712145c3254f85887202c26b1c38d1ac53e0e0a581da9f0311b43a14f79871a3de27bfc50905f93d0e15b8f428e771cec32641ef9a7a07ba6c1c0d31b050ebe1b483ae9efb141c7944f7b824e070a7bcc2c71a6d3dde12f82b704ed3dd605081c29ec310e47b04f7386fa19227b8c38b07553dbe07582a69edb) (q (ReplayFast.packedGroup 6 0x2d2206ac00514c2035420b841316f9035603b807b00fa015406a8a07150a28d457b89d51401035602a807d00f601dc2fd8a311502281457989f3005a02a414880d493e73b944f94a618692001403b835300fa0a9c5598ae5144a2c5c4fd8b13005a10547698b1f148317042d485e291fb23f45724a2787ca10ba50bc57f077a105c10284f5039a13ac27184f1039e01444fa80291d0201e42c78a710356129473086f30e0a363c6c94a1181f604040024a0b839a073c2ab8559005128060168ee50152035606a867293eb07340e7820500fa00a232ec573007e36fc6d5416f8352022a06ac1fd0d02352c115822701aa14fc0b7865c87fb145c0f6420b87fa082a4e0cb13170a385c57947ed9a820e823ddcb1708062c3a343c6dd073919fe35e86de8adb0c2c497454b8d0e04ea01cc1ab094a36d2002c039014a00141a083530072152c02289c08a9707340e7856d0a961534014456d800a00e41a981cd0682073c50080290aae15b4127867e8adb073c0e68a010052155c002856d0ba51cd61cd87ec8adb27cc0e781cd140200a41df8005007215b42138a9d09ea0d4c1a084eb0506090450587bb16822bac2c7806913ea109c57584550e6a28aa505c3bf15ee2d8c2ce80691416115439a8a3494170efc27a84eb13e91eee1df83530692282c1548103169a1eec1fa865e94170efc1a9834908aa0a9c50583f515de28bc2c88ecc94170d041a487bb05720eac3f64a01800a0d4c1a082030ab219fa213c57f008e109c1e949f5820611924f6c029077e11724f1c3bf08b5276e27a84eb09c613c4501826b1d01275651a829115ed27365608291143915b61a9834113b60a0c002856d0baf15342eb479f9582397c569456d8ada00e40e681cf13aa0264014456d93c60f641a0835313b60a0c5568039153a00144e6856d13da27d43cf83fb07e22d223cfc099039a073c3cf802893eb07340e7804700520fe43cfc0a50f3e09ac54a49ed800a17041a0835313b60a0c2ba85d2939b0f6427a84eb0bf6273450345d78ab2175a4f1c34106a6276c141800513bf152c2ab85d293b72ab40e781cd040600e4022802913aa27cc0e781cd040601140148d91154611041f880a50ff127561df8aa893a30f642b649cd9c9a116a4e3c40d08262d124e0c2830a8d26e60da8b2690b30b9442c49b5810e370470b46f180b6395470b403980721bc455748fd93ee2bfc577849d14411bc60e781cd06820d4c3788283040600142ba82150052155c2e7483f805a00cc50047bd96de2e9c7198a408f2b16546dc477593fa2cac5938ac700ba15cc78446f5942a2d5c7898ade8de3151c00246ed806200b44fa46e9809e3e62353c05d1b6e38ba33dc5bd1005181e2068401168100e60028353039a0d040e780390c0e19ec3538d91050637b2353c44f0d4e103c20185f48d4f27441fa89cc8cf7001430385c100720d4c0e68341039e19ec2bf8d910cff0a0c2eb467b8cf6103c20a8b448cf7275420389cc8cbf17b45b5460780722a7420b85ed13bd17e6043805d155115b627a84eb08b5127605486f080732a740e681cf007212744da89cd1b22270477685ed10e6277c39081cf039a36444e085671be615b224ec49d154517d62278b40893b2a740028353039a0d040e481cf1b220a0c24e89f50ace00c42fa87210e4621cc18e821101160b840d081ab036227c44f680510bb117d60e781cd1b2227d42b385ed1be617ec5078a03089e281224ec57f093a073c0e68d910afe17b46b28ad6893b3bb478185ed0d56017418e85fb0ba612742e08b6a80732a7401c80048a9f01741f0403980722a7a24ec49d140a2e147728459146112762278451141e3b9451e40398aca07340e4849d0b6e0a3439087231ae221cc18e8f01136a26e401c8f13079638544e0848513c6013c1788162893b162c2c7849d0cea153c780856d93a217ec2b6449d9ae212722a7cf0113bd12762c8858f0b1a162c2fd85f90a9e12744ef89d10adb113c4ea449d9c5612742b68ba7089e2e222b6c57d0ada39645d5456d8afa181c3188baf160e15ae2e08dc4893b2dcc24e8b788a9f0efc4e88b7316f238ac24ec63116dd1236101820504a9106e2398116879315942b38b0b00a62b12094c58d0b6d030602e809f836a022201bc54f0bad001601b8005163627ec04f8b0b00a2294402389c700a62b1401581b1018210042098b0f162611445128057041e1a9404140c1808e271c0288a510362014c5628f0d041d027e00289fb163600dc2b5809f04e22b14022804f138e294420681b11d7a1bb405fc67b0115027e00289fb163611141a083530512246a002cab3006e0d041a982890cbe0014060809f09e2138c0238043092e02fc13783c9088a245448c84890252101452c844f14b90f260238aa282530fcc48a40c18cbe045c22a810c817f26d4023804500862d9c2f98a07017e18dc2fa8a16817f27b44fa8a010682138c1a784f114220bec24e848c800b27cc32f8037000a03041e480bf0be6115451a40bf80ba0edc137802b015217cc20d8b4900a601445698a6103f6083c35186a70d56197433f831d017e04a4041441b87ee1ba21e4c44f0be62d8a195c445081e0f22105c41508b22d8a060c081022d0016137865f006e00ac1a08353051207241a7832b041607ec2b68ecb0d461aac18e80050182) (ReplayFast.packedGroup 6 0x7240e7820a81ff00c401981c9039e035441f820b159503de02e808500ae2acc0e481cf01ee0cb42e980d501fe03441348281010e19cc6d68a010cba28ac7198b508ba70cb44e8459d9546197454a449d803e373a212c0a90cc103de00283d900ae2acc07b89d11566015c1ec800501ee017404386731a962a7404280d5084a124402e80870ce636b41218a010cea21cc1ec87751dae1ef431986a70de912461ec88fd169a3c2a212c05d010e19cc6a5800500ea2adc70b8a9881ef0d4c1a485c10b3e178c07b8455144903de27a84eb01ee178a1e4c4f509d620c407bc0f708b903562128e5a810b2a74007800500960124026802b01aa0cb41e484910b3a01742e985f5035e0214044849d0ce636b4500408596a2021451545f5801e0014024802b0f2a29922e9c795166d127624e81af0cf21aaa2cecb4114b22b3c2e98b2a8923003c00280d5065a13d427580ff08b50f260078005009a181a196cab31d56015a11bc59d0d71035604080d5044a08da06ac057001e00140258049009a0d4c1a084eb0692138c1a784f101aa2a64196841f1b3236146b9862d05e612d424b818509220f245658b27137221621e4c1b10d590cb602b800f000a012c06a804d005612440d8808b0cea19dc6b888730d9e0cb45938edf158d0cb60078005009a012402583c909e2138c24b802b065a2b2c2448e8f15b618dc1a084eb0692138c1d6852f15c60e6c2948994865b0b9424e8ed716aa18dc1968b5a8ba715cc787449d8ae63b22248c00f000a012452343c9968a297463d8669165d08de00780050096094a06ac40d001e0014024804d14ae2bac3d1800f000a012c0268acb0092295c01583530692271c2288d85164e28ac6b982e51e220bfc779405780ae105c02b80d515660fbc6ab89d480af2abc0408237077e015c01589f504b5015e1e4823701aa015c24885d3077e0f644fa804d0bea2d12248c0d5046e015c1df849113ea013458585ed16a1124606a82370792015c5598491093a2e142f68b1289232c2c57585f900b61244043449d8afe3b8a248cb0b169a197a02bc3c9046e035455981c9039e127402b800f00aa01dc248844f01a209a414080870cba2b144e6865e89232c4c2488af280af12741e4823700ae174e2278af300b6174c2278459092328c451c871480af12741e48237077e0354040805715ca016c248804b04ad12460e681c9039e00a4068820304d2197456240578bf22d342488057010e197e3398d4b1cfa29822fcc0d3092317b4248449d81aa08dc1df89f500920f2424e8a5114ba17b42278a64893b127433a8d710dc9174e2278b12893b06c4045449189ea13ac27184f10f42362a1e4c5fb153908de06a80811566127411b83c9005600cc018802f136a124423381c9039e034414085d31595124655981c9039e1bbc06882811596292c2bf8d930926285c56d879f1b761c5a1e4c3c9092219d42fc4491956613d40e484eb09c613c40e7887301a209a414084911f8e3a022e9c4331aad0f2655985c10196012c024804d079219d4043805d1682296456785651e1e2caa1e4cab310e60f2452b8acb0ace08442e982eb0afa2d521e4cd711f8e1b9452c4237956607240e78b0f00ba08dc0438675063a21cc391865f01a20f246f9465f956609a41408491158908de0e481cf046d127606a849d0e1e3f1c32f49db84d20342377c1c9039e1bbc06880ff050231ea387cab3005600c42f6870e936b13d40e484eb09c613c40e7820b1d011c3e0e481cf04162b5a377c1c9039e082c50e449d81aa2acc0e481cf13f608de0158031158a082e14080d081ab2acc002805501aa08dc03a807304161274377870f13ee2bbc53a802d0b1e021c3ddc6731b5a3982387c005046e01d41058ab301aa1274377807300aa1644387802d13e2370c4fe470f8b22001402a80870ce6352c73e870f052636e4587470f8b2236e45b546ef800a015458b8a0715ee2e4c01689b4893b1eec24e840116c5127620186ee841708dc22a8005046e01d406a820b093a2d8c5038af7005a36f224ec0d5046e082c55985c1093a163c6dc883f0afe173a24ec0d5161e17ec5af420b84162df42018b5e846f03540028055156608dc24e8b63161e28bc50180a90dde3b943398d4b0d02397c57780d9051e0a545b585ab10611bbe1f7840f1b122d0224ec00500aa1274201858f1dd2163c20189eb0dde27ca24ec00500aa2c5c5038a35005a100404386731a961274542807915ee1674387449d95662c5c51a8a07000a100424e8b9301aa02040b3807f0b56276c147883093b7100402a802d010e19cc3408e74846f0354002805515661bb43dd80870cea21cc11b89da944b08c415349db96c62c3c4ed8491159d08de3768ab301aa1eec7e380050102095c11b807900aa1bb455980d50f76021c3398dad0cea21cc00e8b1715a6281c51a8a851e263c2424e84a9169215c45c98b9b1d2a2e5a3ddcdc70f7610045b1840f168237b432f4a01943a38cc56b49fb8f762c3c58b8b1f0b1636e206ac005010201f406a82568833106472d422b8b2e385c115829914490356002807700fa015406a844f140a280458f8b0b15ca289458b89fb081e3b42500ca0114da28f42f68a3494db27cc3398d4b14c21c5476d8b9294c32bdc2f68afe940b10646c44a0187de362420b89d5881a)))) (q (q (ReplayFast.packedGroup 6 0xc5c112829a8e930e0c31087490ba508e611c82a688fb184c23e4ac79a7e34ec4e6834d13812b161b285030272074a560c377074127061c489c09567010c0ad47b987021ee2557c47b1bf92ab62d0862e8d931a440e9430f82e2145418786c903d52aa630b855c8097012c02482f284eb0d7c13a4aa3870607e60fc868e953f145c1c481ea953b0e240fc43fd87120ff254cc3a11a8227f254ac54719ad27ee1f188e98a3e27ea0b6c16d02d223a2418c8310c95099e1338f849517081c10282a8950b10dc6f0430d8d920c32540c5810ba129d6310864c8bc3177c2f0855c94e334c4536c35f07452996230845f086e3d32500c3931401296630d850b14b1273628b83891a7e34ec4e64a618c3e12ea52ec393062d29660ac8d4294af095412e806f1afd09de35e827686130e1c3608308853b0e1c2ee829c94a335741d04a3d8a0628f2525c17b1cfd291e2818361147b04c40e9406b80d601bc1534a1786de087c50b4a39802e009c0ae45ab8b56178a4eac61f02ce275242cc0ef1cfd189624086250c2a216251ac64f076127461c4851713a23e1a503c389140d28c616b83149443320c60f8299192d119626d84df08c90c061808a2088b70f8c28f845a945f0d341414a2b8e8e174a278c48b09e1289628a83890ba605c44e842ed85da0d62510c37f060a0a5c75c4a1d985e0c0c60e49f18a4607d44f88d44943716f412c4a1780820a0a50ac61f0c99281e13082a70e56034c2ed8a0707f90886110834894230e341648d36941f34f43ba4a079a7a3e1a501c5130ee9280631681910631078e28581e293fb145c6d149fb9c9612ca4fac2d713721b5432189f493ef0b6408e82f293eb0b5c36a83910c8a08ea4f9c61b02a60be24f8c17501dd27b6117831693d716f4320483190621d3a4f1c3e308bd276e04d81c293ab17e44e8cd3d03d527362fc8f1703d5271e36e83a28c57082431549c19f0e360c1fe49bd82fe03e24dcc36f0442186417a430986120a6a07ac17b1b4103be07a80ee936b11ec6fd4983870a07b2079c1cd05b23552076c0f301d91af635e869291fb050c0aa802890fb35741d1483590fa05c441a40ed81da00a246ac13f0051218e431898302d6235242cc2db0c1918ae16c802885f718ac17d483f8782278a1cecd41073920ce010819a83c705640f148318ce20e823dec167037912a61b884a88f7305c428a81ea8c4f054c24d423b8aba189c11d83168c570d3414546278c4e18ac2ae47b786e20e9a3dac51f08c11e8e1c38f428f4300ec77a434f8ca60d3a196c3f5065902be0e480ae813f016c04f40c1880203022b9c5731d7d1e7e1fa8e668c0f186c30347958b060f3a3bac3871ec9126628584988e87158c094474188f63e5238ac5171e751c3e1b28f388deb018471346678402199a16ac20105a91bc61b3865e8bf3145c2fc45d38706174a377c03f1db11bb62068e2a807b00f474746e786e63c72254c50b1e5d019e03384a88dcb0e3c70946b986da077a07cc52301f108ae2c1822a8d5b0efc4fa442988523a3203ec07d0e811a9e02988328cef0e2469f8d3b0ced19e61c78fa48cef145c2fc81eb0c3e059c25a466189fa11b4295465f8a0a3eea32ec5051cca3eea303c2d71bc517e61c486488beb08bc6f845d38a263caa0fcc5171a7e34ec0f583070c9103e61ca80f903f112660ac861b093116760668f828a97064474443099a76192c32384d706121b4227ac37103bd13c605480350a9513ae28a816b03d51246074810e884b148c211c0e91a89107e6cf864887930e4478a434f86fa177415c8742855b0aa415680ab1e890d261b78f371ea10cb601985650e4e163c2b28df300661c8438f8d711b5a0f2c260854e846f35c44398e6c84570144754420b88463a3207fc06d023a06dc0cd4057860608b2002c057137a00140358a10800b2acc07f809107de00140838d57155a101455140ff81fe13d40e684eb039e02440028107014a27b454e8a1b069208147d987b705222a6207fc00f0082001207bc069046d021601f85731b55015e5598057010a03dc07f860701aa1b9a07fc08500ae2acc27a835309d60d241df89f50416001403b82a7092211841df808513ea2acc02b80f701aa03fc2068aea81ff015c54e80f7077e02144fa820b000a01dc559834906a60a9c24880d501fe10345a889b90de1082e55983bf010a27d404081c9039e0344140825281ef2a740428ab300ae0d4c0e681c90692073c10580d501fe03dc1df89f5083e1144153844f169a1edc014805500f608ac068826905021672115c34906a60a9c5a687b50f720d3c04386750ce6352c340832d045627dc5108a75084a0c54495432d89ea13ac27184f1141e2bfc6c58ef71515082e10580f781ee2aa2105c0850416282c02b8ab30aea173a105c32d00ae2acc71a83bf010a27d454e835303920d240e7805500ee0a9c248820b079112462d1883087930f242f78b45138200cc51c43c98392073c56b8b5113b61972196c32d153a03dc00280551566015c2ba8a03005a021c3398d4b1d5a01d45778e171cb22daa196c005010201dc08840f781ee0cb441f86ed1dd6015c19680f7005a01744fe81b5011619cc6d68e21142a168433b87051a962acc04280ff000a0f6454e848509a212944f8807300f20f24248432d81ee00c454a8ab3010a) (q (ReplayFast.packedGroup 6 0xc243856f081a082c01f82e71dae13c435186a918e22f0c6a5873108a209443088c1d18c214f437a420b8c6a18cc73380530006089462a8c7b17a20c0c0d6845104a201c46138ce103f7113c316829105560284424400387de119c6888e55049e09240388e53094207ec2028d1719c6340c63586cb060601940d68689000636520fdc40519d9014e73386330c6a014c0fd853907de0fe420982190d9a0c04729844d035a082a180c24f04862f5a10ccd1d049233ba105c20b08260fbc5eb8bd100fa3b3c173821900a20c045db81bf1c66217229cc3ef1a4a33c412482431a3a2fd45458c7b1ca606d476b844d0d56016477841fb80a618d40fd8ccc89e306b427841fb8c6a07ec1fc8cc683f718d431980530d9a07ec1f785390826362463d4539841618d431980530d9a07ec1f78d8917a113c618183290d9613c46a585388d9b3494209820b17f907ee31a805307de394c0fd844c89e31b34365872f1a963932226cc710826082c5e141fb9cce0c0c0fd43019cf206fc237885e83f7399c1f785bb0c6a082c1e9802b00a239e46ca405387de39f422684511ca6399c31985a10c6a082c745800f0432014402981fb07da39e40df82250c5a094c16282cb059e07cc41781c719ba215c4238df9143a177418041fb9cfa082c3d083ef08a2394c76e8e670c6618d410c805100a639e40df8bb317ae33cc62d8c2b1892337c02c82e9023207ec3ad84f09767091c08647a19cfa11441f78e531dba399c31986351836300c5ff820b035a017c5d98e85182e090c7678c1500a21e846004e859dba18d473383ef1cfa394c60181ad0c66306c1818e8b0056014c6ca8c149cfb10a473e86350802331a73ec6351799347673e84010826347273ecbf507f22fba73cc1b503662eda72ace551a3a10146854e75881a342a688cd1117ce10145fa4d11882610346884e6d87e610045f34e5587b20fe472a4e678c6a32aa72acd1107e63472681cd031a2e338c6358ced035a0c0c17383289c9b184429e8ec69b9337241084e3590fa34b26cfc5110ca214ac6cf85f896830db45a0441f8a1e107a5efcbdf036a10346814bdf97ce2f7c1f981ad17de394c5e14ce599ca0fcc6714e338a0e350a008c011001e02745ab4e2f88e236a2715c2bb14d937c616b8f488daf0aec1cf460784be1b5c3ba45c98a163e52060c03101810d4e1b08df086830dc4303426786ca3ec2078c0f104cd00161a980050b920d041444a8b806231ea156ca8b0559378e28b8fa08cbb0d9c32e48b7917212f445b4929870624a22bbc3611bc508862bb82209c4f35341794e1b89fe1dfa708c36703a937ee19d83189be30d9c4894ded9bda269425e89a29bdb130c26489ae843f053c10f82f29bc729440ea4baf827e2eba6e7c37b09d5371e28f84b29b8701ec1f646998d3214aa6e0c5b10ab936fe4a584bd129936f64cb84bd133536ee4758db9897a239a17dc2fb07a136d61b381d296e736d42878b730e99107e20f852a9b6f143c1d94db58a1e3dca6d5c34506760bd2606cd730a9601f2222c44518193686090815c850b080c1424d9989460f6a6c8c37d0e71078e1b881e29b1f02cc6c5c36103a90a1610382849b07394c31e4d658296070a6aac4cb133d2ebe2418bae9a7b0d7c46442198432014417c431187063d64188486d90da21ac262899290db132c25e886c9907320c43d84c5135d320e265862b897a21fa17dc05305f50bde1b8862b05ee0bd410188fc985f08f42584b9384062e4a60fc3d3002a15725d7c2d91d812eae4c58469132100de2a28036974f0dec1d14b9f89fe13f445d4b9b89fe13ec45f4b9792ee1ee44cd48d5809223525c9c20504a52e3e34886f0971315fc1e74b8586c20d7c44c46998d3207aa17dc36f009a014417d407580e601d45184b8189fa23925bec4fd13212de614a829119152dce36c852a96df14441bd8b6b8a561a640f6483389fa13ec4d44019803220ca4fbc21313ed270669d8d3f04c20b041c889c08dcf142c3734b6781d23e9a554c01b001e058a309c61315512d8e3788d5d14d91aee7bb86bb0ee92d7e0508f9c85c70de428b865305760d7412f87750e8e1d3c38189d50ce209d4171839e96b70e4c212465f817a173432f4b579aea070a5a8c38902d22d42211c523071e108a5aac5050e1d2d4618689fc969b08bc7b74b458afa3e6c2e7486385a627520b6c16d10c51d0628587409683142c0f04b3f845e386c1e4483580f235fa0b6c16d10692cde0678b2f8292076a216c45908aa10b2595c223009e070a187c381061d2c9e1b285031e4d0b760bb82dc8dc71b8c2e94b1f8c363d2258dc1710e9129d61c18a74958f0e445634b17809e0a0a589c51f0ced2b9657289709497142c6f040ef81de292c014460b8b5a182a4eac25f06c60ce22fac391045e0e2428b85f513aa0c5a587c54719ae2c2e4d685cd12452c1e26981d295ff1a443874a9987122a6257dc2bd045e0e445034af789b639e2418c37d10611cee1c1873b062118e630e863895e734fc69d89c094eb144c53a4aef86d62bae1648f7095cb0c844c34ae3864e29443874acb864e2672168c33705a22b2a56fc5450bc52b6e1c783aa95af34fc69d83fd1f0e034c2ed82b095ab168c2ae465f9eee1af432f431f845e0c7a569c5bd04b52b3e1e4834d0be90b7616e85f49597) (ReplayFast.packedGroup 6 0x14e2044c303035202243848e3f16c9022632186b50d6e1a2c18e8e0f01121284019862f16b10ca657c8a7715e22bb40d485651df900ae0328293049a16240158af9138a29dc57884030f7606a4201808a80570194149824d0056169c5ce89e715222dd42018e3f03523c1c35b402b8b1201945dd8293049a0d441a583150b6600ac18189bb150e29fc2018de7085900ae2c48e631a961c7c35a86cf0a8a093403286450ade10b41e9828f057a174401584b313b227842f289dc80571624032802b13b238744ee402b8a8a16240d4872d00560ca22b7c58900ca2d945b6856f0bd23a445bd863116e115be20b89d287a716247318d4b0e3e093403283d3085912ce03281a908060ca42b782e10d4d00ae170802b044510b64dd8a87151a100c2f48e91152618c454743d387a60fbc38e43d3926617744f08b95080625e2149c06504b616e4101835106960c54032825b0af60a4c32286430ad20f4c2ae441995d229ec596870b16790f4e1df83c70b7a13a427783bf09760d441a583150fc21fec3108b3d160a0c0c54843c7878e273c2008b42878f0fcc20689d28527191432184e90b4218bc7db855c8453102c2088b4681ef113c5a340658452019407b840b154908a603283ef008a161c1e942278c5212c20ccc3ff08162d0a07bc24f1561019612780f7033201945b2419981ee093c30882411d322be2032c0f7049e18446a58b3304822be41258b1900ca2a1c3218199146e0a4403086f5044e02342c482ff0eb62e720ccc24f0482092c07b8b19077e18446a58b3315f21914279835709d213841018459172a165c149822903320c143058b9c83332e5458c85810bce2e42032c0650e120c0c70b8b65044e10645ca40f78c2236b46a5824b04820d2c1a8868901ee1c846b88199062a1aa42c88e5f078e01947638e1714522ce4730845916590f1e32184e909de29ec50c842d15220f1c53f84b300d218bc70b85a715190f1e32284f306ae13a42708203077e16b430585690b02161453e8a89151e0f1c2288a82885b0c1471d822914fe0a4c22c8a8c8333090412586110d1203dc3908d71033216242c8842d0d990666120824b0c221a246a5864303321aa472f8e6305fe1cbc39887a18b5a1d6e257862e8e6336b46a58e171cc60bfc32187310c5e169c6e68b6c8e6312841f08aaa8e5f18446a58e170e5e28a459c84591d322cb2397c6111a96385c6d6808d148a2eb422c8dcd16e91aa61208a9a885b09041df80450c8a190c27084ef040615a42ae8aed0b0a086c581803d149e06dc08e8ea28333093c120824b0c221a2407b87211ae2352c32284f30c860d5c27484e1040600040cc86a9077e16b42578e530c1615a4317858505fe10b45768e15160510b672f8229052610b45168e15148510b62168ab88d530904354419984820664354caab00d22a6a0ccc24103322a6c5508305157906661df83510696090418b824b0c221a246a5864506aa190c1018199054e1aa43978e5f052628fc2d485690aba28b42c0844f1ad228ec21f8a328e5f0efc32286430406288c14a8b010b5215a42ae8aed0b02113c6b48afd087e2bd2354c0a512550666127824106a20d2c18b83bf0c8a190c101863d0b0a15741f480a103311a266a58ae71612164471f8a790d121c846b886a9164a0c140468e29162201143978b0d0b0e10741e9472f800201141468d871c2a294c2428b2305e206dc6f246a99a962c2434487211ae238fc53c8dad0c8a13cc1ab84e909c2080c6e68b11077e16b4729860b0ad210842c08585161a2c5458e83c716451a2610186888c23092c120824f04061c7c3088b1915ce2c24344c689164a16447488b230c8a3be45868e1d0e1a2c742d38427164217ac58a46898b2216dc70e8565163a2c342b48427162a38ec2f58b110b522c82308c71f0496090412780f7156115a6322864304060ef42c3855c878f15a4243843f078d10661488459146d03de02286450c86080c07b83bf0c22161c2ae85a90be617b42fd8ba108322e1a308c3bf0c8a190c10186110aba16242d48e970bda2d4a308c5810b0a11542c885f315f911562f98e91174503de1aa834b0d121844354828f054e03dc2fd845515e903de07b8ef916851aa63548b2d15d217ec59884551cd628a2366c58f0b222bc2354c6450d521b2e2d385e28d531aa43658ef916b11b2e1828efb0aca388c5a146a995e214e457646118c8a190c10183bd0b0e15742d386110be62bf421385fb15e9184630885f30bf61aa471d8b69084e2d82354ccd5084e2e32308cb3d025215842fd86108d131a242f68b6c8d1317b42f98ba10a722d4c21385fb170d184659a8427166115be5b28b4b07ee276229ec6551ee514e62b283f51be513c61b681da889b121c2b786108603128c2cc86228433177439c41fb86f614441d940538a3a0e3c0fa40038c6a000c02982491919014e02983ef0c6a2f7c0fd420b9cda39d45f741fb8c6a18cc7338053000639b468881fb081a2f320fdcd1719da2f9c685824308a2338c61880311e221a9476b40038c6a014c65d863507de0fcc0018e53198d000e31a840d0006082c1278bcc800718d43198e6700a6000c1f9840d044a34846928c7317fa114418181ad04a201c461b81fb19f5082e31a8e6700a60fcc243820b19ca31b417384f0841718d43198e6700a6))) (q (ReplayFast.packedGroup 6 0xac12186450c86080c5b28b91077e16c42c0855c817f00ac121823f017e00dc015823f0c8a13cc1ab84e909c2080c0d785fb0b1a2c445928b1d077e160430541af806e00ac11f82430c862c645b28b910bde0efc2c0856b172902fe2fb85f1163100de03289bf006e021e0158243156100de015823f0c8a190c2c78403010e0ef42c38dc5006e191470e80bf0bda173c5d040bf8c8a173c58e40878806017405f8b290a7200cc391831d010d02fe0da84030b1e01741ef80bf0ded03de32185af062618ba041c065137d019e20889d6805f15942078e2c805700bc0158ab0807306846f2402f8b72080c2bd802d049a00e455080650c8a190c2b4855d005e2d0c01983c70106019a046c5f90a2e07ba041cb1106860d2c31a85bd075a1cd45bd406795e22dd402bcdd10d6e0c7404f402f805e0fdc33d402f805e2d645868343069618d42de83ad16ba0f1c39a402f805e2bb201cc02b1542019410189d9049a15ec2dc8569005a1914321855d0072279c1e389c906860d2c31a85bd075a1cd44f44039938a00be1a583510c3e0c1418b87e8805b191432183bf15a900ae550802b00ca16d412d802d005e27144e78de913a600e403089b707a611644f0403980ca37a44e985910c863be438f8d4b011a398c4f382ff0f4100be01680650b6a096c017805d0f3e100c2c78057006f100c02e8de6805f00b403285b504b62a840158203006e2bb45a1805b005e37446a5871f00ce10545a3844f16a6179401c40678b22015e70e803986522d3a017cb430c862d6401784af0b5a394c2af862f07de0bfc116403780ca16d412d8565081e00dc6b887210b6e3bec2c586cd06522c0457e844f0be22bd201bcaa1006e103c2b28039063a1c8c77d8056807300cc55080370072015e3768b02806f103c2b286430b0a00dc2c685b70e421c7c3918d711a960c747168dd1090a18741788a4f035e022a01bc585081e159432284f30c860d5c27484e10406015c1df855d0c1616242db87210e4635c418e8e2d006e1214178861c80af103c2b2803315e23bec391831d007100de5828a6b00b606bc044402f8c8a13cc1ab84e909c22d645a183bf0c1500b655080650b6a096c02b8067005e00dc01685610ac60ca45d1402d805a06d4393402f805e124c775403780ca16d412d80830ad215842b18a13174609ec01b4083954201942da825b00ae019c0178083080637aa041c403036a020c01689f904f61ba458187171e0e1c8a041c1b505261c9c13e85630dd22c0a017c083149e00bc1948292810706d4201805d0ad2020c7128403005e297c71d8a6b0b4e17ac5334083836a03dc084808285272bf40da85610e4d03de2018e38810700b401789ee80cf015c03285b504b62a844e280650ad20ffc71d89e70b4e019a02bc56900ca16d412d805713a616a4033c3d313c1015e55080650b6a096c2b4832900ae2bc45b4805b0ac217945b685a700ce2dd202bc5690b0e0ef432284f306ae13a427082030c1616a402b8bad0bca335202bc5690b52015c5d08b010ac2016c033c4170e49015e2c383c50bca17ac18a8b831ba23b8c35b8a0d063a00b401cc417013d00ae0328293049a00ac4e58ae9166629ec02d859100ae2cf4033803916523a5c391831d0356022201cc06513960934599806700b61914279835709d2138410183bd0b0e182c5968de709d2080c1de84e10c8a13cc1ab85870c162cb403289cb049a2ccc03385910e2e2cec01c827d1c3a2cd201cc4e904060ef4270864509e60d5c2c3860b165a1ba452a802f0071019e207840316522cb42d6856880af019401589cb15d2016c53d8293049a2ccc70386b71a960c7438f8057082e1d0c59d86e914aa00bc7704057852609340158b3304fa015c2f88b3480af0a4c126802b16662ba453d8e070d6235c403289cb04fa09ec59a89ff00ae020c20180671659020e30f841900cf03dc2f28b3880af00b42b0832a80570a4c126802b00ae019c57c8a8700b637440d486b7063a10b45a58033010510b61268af91ba21adc18e81a9085a1a9c17086ae885b093457c805b04f62824016808280cf0a4c03385e506522ad218acaf515da2814578406780560a4c02b858d06520c5457e8a77160215842f88059035212cc2db871f0e4636b418e8067011210b2259c40f080610b607b8af0862b0ca42c6805b011a352c38f8315151a2a2470e85f1081e100c07b8a7e86531914194431580b60c5404640f78b5215a407b4057849a01944ec89c51376015c1e989e10b52274c1ff870a87a719142f289dd065309f454040579c0e352c38f80650c8a190c1018569139e39cc29c840713a6275c1df855d0b0227742f2844f13c100ae149824d00ca00ac02b89d9138a26ec4f385911c7e16b46a585690e3e369c4e74057877e1914279835709d21384101805715f229dc5828059035216b430585690b0a2bb458183290111015e02b85ad173a2a4471f831583521adc18e8417011502262078ee680af016c1df86450c86080c2b4855d0abe161404483d30b22016c02b85b714fa2a3c18a872087a702245438b4b173206a40198e56865319d418acd710dd9022620b840d169500ae149824d06a20d2c18a8065005615a41e38bbb07a602244ec89c51d26273a044c3d301120ca21e9c643150e2a4453f8a7d0d9a18bc25083e11c32) (q (ReplayFast.packedGroup 6 0x18d402b802b06a20d0c17a8aa1036a118c17386ae80af2cec58180571761118e58182e70dd61f2c576857900590176550803100ba2dc4578809f9dae1a9404f405d8062017406086750ce621cc6d68ed71c4218d45d84459956218dc55f416182c2100455541619562040c55f82470c6a16ec32185a30c8a127439f84a10c6e2a8454d8abb08c62af2081cab10206190c322801717261062081cab1157e00ac1a18351020618dc17a4103957e2ac42148637020613bc2708495154a2aec24389610f9e0fcc55585bb0059042e1928a9882070b8431b82e9008613842778635020606dc08e816108521252081c63706960d0c1d584e909c2196c29882490056040c2208a96820713bc27484b506a20d2c18c8a7b0206042a220c2e715750ba6015844115922b741748a4c888336cc17382eb14a910662dc8e4e852300ac57082e514d5042e1aa834b054e2cf45148b0915d2129c148856c8073042c1678038878717b42f98ba10816109c5a94067882e019a11cc02b152d073e25189a480eb0c9c20c404b802e0e4413082d70daa03cc0e78005009600a403a8238877f0d3419f82f28737005c0648e3683472f140d18c3c85e3030c0ad40bf90da02fa15fc0170b0215aa13ec0131c1502fe4ca8999098221ba045c2b3158d005e05f8016810f0b5c4e64017802e022c04384411045022e22c808b002e0bc2045c77101160efc1e184c50fae20741ae83270a1e0df41d086db1a7609f429e87910c3e376a11fc35d047d09f669f8d3b1a560e6c29e423f864e0e82045c0170fed007e1b0808a802f08fc16680871046005c211827d0a1e007c15f85568a73034c29c45578aae158213ec08704f915863c887c5141e0ff210cc651043115461c58ed48603143c3ba4219870e086200fc23f06d6358c11f8551003e0c0215fc38d057e1caa2abc0d3002e1f1429ccb79144114ce0668282843b05a410e44eb824e074a1dec50f0a5508fe11f8473077912ce1c484ea89270e1c303448b95e636021e2c0eb05550f061b68f70877b021c41183bd078211bc1e243c18782277c66544898b9a1e8a1dec3bf077a02942174459810e208a22ac6551b210e761ce8dce889b0da4759444587061ce2111c22304b906be07381ae888319543fb443f888210fc607444386f638aa1e0c7af0b9a20321d6ccaf088a332a10dc0a30229074609380b303a101a61b68d62804f0d9c32f4017810e09f42ed85570aa2178c00b81f7010e208c28780270e9a1a7c36c8661010e208c28783bf077a0f0c3c4838903d6059c6e3880709d61d942e484bd1009009e7c38790802f155c2a885e303ee021c41185db1c36005c043882300d21e1c3fc8651071211b439c401787860ef42a885570bc603ac1df84731ce210bc0518017092e07dc1e0845d0a3e1dfc1d6821a802f009c00b83bd078628e4752815a885b0db41d544199b9e35043d2441589fe0d840fd40bf817e08fa1fbcb8f0e250f7e30d862687a70da47ad43cb87ee2f2a1e3cd5d03a50f1623687f8875b205c09887708737059c30f84b68657028c6b2432982ce34aa178c06910061fdc1788817099602fc3b842f1877e0ef41e1861b1d4a126424d84db0efe049c0a98d2d0ee21a3c2628d3b103a12c430f827b8a1e14f2043c51b0aae15441df83c108ea117404380eb0bc508fe401806984f601a411f82f104a2387a13dc823098620741df83c31b8e08fc034827b0c5a009c00f842301420652034c0690fed0c065778d7e80d30cac1ff83290602193c1de806919610cae1de8329077e32b2194c3010c9e0fcc20583bf00d232fa180c301077e331c1de83f319750c562848532860308fc1df830119420ef41f98c9e86030e6c18082f1862a0efc178840b197d0c561de83f307fe32c2180c3bd04a20c041f98c9086030efc64942f1877e0ef46564293858a03ac59f427d8ca2208a13dc3bf07863ada11fc3bd047e10041f98bc6847f0efc5e483bd077e1034656421d8a220e0434c421b903a1dc4013801f0f22065c0b58c38835f0e546a240878a3620fa034c3bf00d206bc66386370006330c6628ca10c0610345e4824f18f20b9c04341af87e601a61df83bd197632b431b8003196e32e464f86030b3210045e38249190a01a41828e630d6a1c1c18041a985ae0dbc7b3416f83fe080419c40bf877e0ef42de80a70861022e1be83a08113110c65940878ae200fc6e4844c8107020c61f84871889020e2458489196d01962e08adf0b9d016601f83ca807b398453d40398a62196a01bce151ace369a017c645054216aa015c0650056090c01780390b6215a401b840b081a276201bc9cf082e2d2a017c02f007100ce02c81a9011100be101802b03de1604017823f048600cc58c8b1d162a17942278b208067080c01581ef0b0200bc12180370066021a01bcb7f0be62e0a019c5f30bda113c5d0402f806e00ac11f8243040600bc2c281ef04f62d92017c0830056090c0328203005e00e42d881ef0ad2157c01e85f116962a1c019843f00b219f201ec467086a360a01cc037155500be01b802b040600bc2c381ef155500be0d780bf010600ac11f827d0b02087410d8b35169e2c745d184550e421c8c6b8831d005e00f40b7808b090a298c01c8a8884fb06bc01b802b047e080c0f7827b8bf62c420f7c6450c860efc6e041af806e) (ReplayFast.packedGroup 6 0x123e2ac854d06e60a162e78284890f08141048e4888c7005401282fd0a0e14240b18f7488b302845c944418f7a2a7a187c621061d04ce09881330eed109e0c2849e88330ce434343e186ca2b8a1efc3df06460c843af43df8eb20c943e443db802a0094104820305ea0bcc30d815c845b159c77d822d0e42000475a43c7840a0824316831687871e5c3aa812f0ee50d5656b86da86a3029c50d427184de31f41358c9484df09c41378c748137026c10a8252865b08bc6cb431d80e601ec73842f78fda07aa178c3df1b1227ca174c379056a2d8a173c0e91cfd0b9632d8c9c857f0e5400b42b18cee1b6a156c8e908be059c2ed89d085230ad46d8427f86da14245e9827f074d0a362418189096909fe02980ab0dc909e632a823e84ab0f8c6e3425184c20a9c6af82bf050509161b083c7003d08f623d8e02802f1474709801703e908ee2388534847309e413f8358846f3b5c30186a30e66188a11ac307060633a204ecc5f060a315a04ac09d012a00a2114c62d030a12da055c0ab0092005a108cd45041f0cec0f041ef8c12123c30e41cf86fa144c78f84aa802f005c6a34011802e00420ccc017183d04a600b82f68207005c5ab40f7802e235207ac01711f903be00b861281db005c07740c1802e03d204fc01710b1021600b85e080cf005c532405d802e27c202dc01713e9016600b82ac80af005c11d4055802e3eba01fc0171ae900f600b8d768073005c7b14037802e374a019c0170ab900a600b8028805f011c1e8402d805e00e4102802d03de160c015835106860bd402e8965040a07bc2c1805b047100b600b802f00ba00e4102802d0b6a00ac32284f30c8613a427084ef00663a042c78037007a0b8401f85af0aba1c342af82e91be6014438f8dad1cc2153c1f08a7313860154031823d062604740db8a1f01da35f201fc4ef09e600ac27484e11d0200dc56486430c7a160c6a6861d149a12140d98ea109a100f601c803309de13cc01584e909c23a0401b802d005e01742da834306a200f430f84b112c6389c31e403d802e00e401984ef09e600ac27484e11d0200dc016805d040a19143218ae10b5e15742af83da806f00ac25084a3094a2b8407b8a728067005c0168039005e0174102802b0c8a190c1a184e906a213bc2b380330b0635342ae82f30b1216bc2db84b10e4221cc01b8963042208d401d89530c4229aa01bc017005a159c01c805d0c861914102802f0066160c2ae8d4d0b5e00dc6cc8b2d05ca296a01bc291167900ce00b802d007200bc10285b50c8a190c019857f0aba16bc31e4033805a159c01c805d0b6a00cc59a8b691746163c6f982e70e421c7c4398dad0c7a0844730800115120f8425080f6806700ac1a8834305ea00b42b38039005e0174019805705d2163c6f980510e421c7c39188731b5a0c741078e611542005c10282e70182284c54789e500f204740db82f1005100ce015835106860bd402e8964805f017401c802d157e00bc11c8aa5006e2cb42c78567065a37cc14689cb0e421c7c52a80331b5a00f201bc5670dd600dc04f832d16e2019c01f85670c8635c443980590dde0214108848505c218742be85cd16d1027e27484ef13a6279431884b1039e279a01bc0371555019e39081290c622dd201bc6690dd6159c321858f0ae637cc17087210e3e35c46d680591cc2121401b8a690c3a09142be8198806f29bc019c11d036e010c11b402f847200e410281ef00ba00b40338245006e00bc552855f013e02143558873063a1c846d381290b1627845d680331ca62a3204fc2690a8e2ae42f28ab4806f2ca401f802f1672162c2f28037166a15f459d4067807200b455f864500ce2c2404f85ed0b562ce204fc35506860d2c2708d850205019e01685b5005609740168039040a07bc2af807d0b62017455f8067154a00fc114821110e61c846d3858b04a2186404f425196462ea42fd844f171508a6016805d007208140f78067154a01f42d88abf05c22aec04fc6690afa005c32284e909de18c430984b5013e06640218de48333298c2f98a52813f13bc27484b5036e2922033c6eb1549017601c802d00ba08a40cc844f082e102c4e7824507862c3202ecabf005a00e420b83ff082201744e98b61084e2da403385e516d9019e01785f3162101762088417040a07bc2bf825100ba027c03382450be62c5204fc3430696113c04f89e080bb2e84227805c84a308140f7857f082e0d0c1a585e513ba017404fc245013d00e601685b5005600e412c42478ce205861908ac0807300b42da802b00720952081c3ab1b52196a04fc3ab08ea196a01ccabf09d2138401c405d88222e0a016cab102060944016405b88822a8202bcb7105ce2cb2018c96b0b9a23fa016cab1157e040c0168247006218dc4f24031938a00ac4e189cb0c8a190c1a1834b06a2183c17382f5006218d44f34031802e187c18283170f8e1062016cab102062afc123802b006200b422c805715b900b60158ac315920d541a58351082610342008c7b159a2b44228844f0af218d40168a1f05622b6418b8ae105320c143d8405780562b0c02d8ac909e613a427084ef1dfe2b342bc80571d0238ec31a8ae080af00ac5618ac906960d4431a802d062e2b8418287dc80632ac40818abf048e00c40b084590c6a015c02e8b3d013e2c1202ec03100ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd8409483a30dba1a44213836f0265109e013801c8253009c077c12904d20072011c02301dd0fa6013845887870f0c013823507d10f0e1e183e986fa1fca1e1c02706ea3582161cda31a82349a14ec25f0539081621f8c0a804f081401382cf0c9e14d40774027840a11d401380ee840b08142ac854d0b9e335c1658444840b0b3c1e14089875a10fc04440ef81de207a0ccc16714c1009e013836d058615642a987c10bc617741028198804f1dec16182c90f821eac013880881df19543f9403d81de00f2113c47b0a3e0fa4113403d8a1600f46a143db80be02a4332420f88ce04520f8c1f303e2136c10743d582320c1c0d28172878f195443843a5858209841e442f389ce0bca11cc02b047101d61ae8074845b0e4411643598a0e14ba180c65106010a36290828c86670e2c6cb430b8a0e3cd217dc51703d10b4619982d080af0e4402b42e3838e0b8a033c51f00cd0a165c482fa845b0b145a642218aea0882103c47b04a9080e19d8424825308b410181290fe60ae43e0412982521fcc1168203856607e61b58284825308b41ac820704060acc136877b0566080c103826d06c207e418587a50db61b7469f86910eda04a469581a71a590c2e29e878c83f30acc101820704da0e6400a8025091a2e4c1d2830b02b6121c0fc8633075310a424d43a586de0f6a1acc2b308b109b61b98532845b0acc11a835884130ff414a8f86840b09b4102820906ee336a104cf21040b0cec10283a9050a08d2102c26d0676196c102802380461fca102c4630a120e9c170820318fe08146458209194a0bd431b8631199e3364182822d07de102c6a68cb484db0e9413683c38cb61fcc7bf8022874b15642a98dd684db09b41bbc6530fe50a162ac854d050909b62ac85531b960cec2ac854d050a080c6408c9d0ab215342e8823519ae09b41acc01d0f350c6e23b8dd4862f14142bb430385720e947c442ff86c238d2179c4ed08ae12c2175c37d0caa36da145c3610a0a074a138c5dd13a107e60fc877b06c2081409484ff10261f4c56286910dba12f440c837d15c60e843b68321084e1f920fcc6550253207c011c1f902521dec00a82030046118c1ed833b06de09c41be87ab101203442eb80bd078e1f941928c190cba09b460942718eda07e609485590aa6081421381f91f4a05fc1ca85e30f821f942ee8ca518a60c0c64541f9840a04a42318427040627cc3bd846306ee0e640fc833b06de09c43d588090ca62d8a0fcc37706c2082410182f3024e1e3440987e50a06194c12281f903a506661038209156e2ae41ac4133901214141b085590a9a081c10181d501660a2a094c463026606641ed836f10321db43d58513064a1f94094861f0ca60df400e8649056629c2138c205040e0acc13842a981d209ae23a8e0c83332064101846313e6204c10284bf06a21ffa099c77b026606641be820308c627cc1b0881910261e34289850304d60aa40b382eb02e21f92175c203040a32a45188dab0c623d2a154c65305ed09ae28982050412080c30f86210fca0c6c18b8167067607ac179869b04af049c36441998aa6156c6a7862f19521f9431088188267118c1ed836f0f561dec231813307b60dbc00a802301a23022099c0bd101104a6102849f063500ee0748e08803b11640948015004a080c011853902b600746408c9d188e0f0c13580d1182100760948539004a00540ad854d040a080c154801d04ae029401d813307aa1ffc621840b187d00ee2ac85530a9a156c0cc849a803b00ec00e42a98c6e1232133c69104cd007611a830b004a00540ad801d040618dc64782a90a7a065461e8df518ee329c1758758807708d4012801502b615642a9820504060bfc24686370c6a121c18d82a90bc6127c61d8c970942323c63a8c99193600ec2c982368a7304a410283db091a0cec29c8c8f193a18d46cb87e5064a1db229cc3db067608d4102820704e33dbc154426f84e209bc6074129846a005400e82030046158424681290c6e18cc2eb8c9d0552121c6558c8119ae09b429c426f84de30141368c068ac315942ac854d091a17442de823508c61ffc001865b046a080c6408c9d1956335c13685608acb08d424686370c66327465582a9090e0c2a2b1c36114a2291a1bbc37b06ee1e02297c5190a5d14f61028207072a153a251c50f0c950f7e12f85dd061104ce099853d0ecd04ce09984a30f9d0c2e1ef830a8ac3081410482030f361d5429c8327062e36ac3cb45398f361d54192879886171f1c3ec83270eb90aa6154879305761eca154c2b705721e6a11ac20904060aa419d853905ea1d14246409d8ac208d404e8c5c846b0c2c11a8ce68ac333d411a8c5e8a730aa41c7878d05520e343e08561040a0aa428b874706ea1a6c0f68a3506ea192c2ed85388ac3071c154838b06ea1f4c3d588630fc9157e34a8500888b11143d5455d88ee1752154c7ab05520eaa222c5cd10110aa61ad836906da0ec43e9848d0ef607143278205040e082432c85bd0c6a207c3ff831709fe143c23787e505a6124c3e082a90bb611122abc12f0ed9153e07382a68a7b1d6409c875089e7146c79144ef88ee377a145c5cf0515129632c8f20894704bc3bc449f840a00740128209032e29740cd44639efe3d1c231449d8a1238ba231c02508c600540ad854d0ab618744098d930105) (q (ReplayFast.packedGroup 6 0x174262881b002e017427f820307760ee47d687130a1e14ac2338144800f01742878203002e13fc1dd83b91f5a1c4c29584670e8e03dc00381570ec203d426284cf0fe21fac23d8fb50fb60e0c057415780ba080c00b83bb07723eb40ef86970dba0d841be83a11a5a06cc3b7400781ee077c34b83bb0772017400b8fad0dba080c0b9836106fa0e8469681b3000e1d4a07bc235057e05ca003c05d07760ee400b8fad0e8e09ec27f82030a1e0d8407b80070d1a055a0b9c05d0a1e080c00b84ff07760ee47d687130a56119c34d87470f063e1c07b83fd153e17e42ed87f101a6059c30f8172857f017400b83bb07723eb434d82bf02ce34ac3c742bf80ba005c0ef86971cee34b211ac05d0a1e080c00b84ff07760ee47d687130a56119c0ef86970e8e148c17380e9084a0dd432585db08c210e40338097092202cc0658d8b1c221e72102c61b07a5080e328805c83bf005c02e84ff038a0eec1dc850f09b102b623d8b12807318b42a84017802e20843be80ad0071002e0ef84cb0015077e3b484c5101d05ce7d187b48073205427d84cb099212f43b78801103600e4233850f07c619440b982050e2614aa0b9c017076e071c5bb878f0cf2196a01cc50f07760edc1dc83e304521f9c1c18039015e1d1c55386c4807314a401c40f58fde132c3b040ad815a1e3c07a876f099e1314400881b0ca23e7a07acf9701ea2004261881b0e8226d42c18e3c81eb02b43c786b90fea19542878f9f103603d407b40ad815a206c26281ef0edd02b60568801099e1dbc0ef833b1f4901d611a82211c0a371a005c4bd0ed5001e005800707760ee40e3837b0da601d436d8173060e0e820f7c20303bd03de1dd83b9038e3cb41c480f683bb052c5d78f8301de060c04781ba82af0eec1dc81c70d8a0faa0a2c747015f1924325861f0bb6109a056c521095211ec28581c9015e350c1d3849703ba185c19d8343079a07bc0fa80ad006502be290847b028a055c1bb80af006600741f382be86ef148423d850b039207cc6a2821100660d2c72e4349890606240a18e86852f073c0f8c0a10371073e0bb818101dd06360f880db81c2036c00e4055871e01520b5c0e1031903d627e880a80bb005c41040538caa0e8201cc3b71979005e14b805d01ea071428181cf097e144c10286ff002e0a5c01c878500a6059c0b584c10fbe353c3b141cf80ba144c14b80f50a060714102869b06921a3c0e7801700720ddc3dc8ac50fbe0ebc3e6437780ba12fc14b40f5878601741bb8017076a0ee4405877d18b203d4059878f0892071c1a486f88787073c27c8f4080bb017440d4377802e19641bb434987760ee428986d2852f005c279881480bb005c1da80391ed2017432c8cbb1efa366c1e88cd1008e105c5e641cf8cb2005e00b87f481ef01d4063c4a70bf1005e40580171efe073a02ec0391001005e14b877d0f1e005c1a484d300722004235805d1eaa1eb202ec1f70f8617341a740178f1e0a5c3be85090a3a1be437e8d3b0d7e005c3d685cd06be0174074821080bb1eb40598f7703ee1f0a00bc50906e634bc06383a7019e03dc00b87c306ea194c2ee8a030c8e206c30f8033051a01721a4c039100211ac1da83b9088e11242e680b31a5e1eb2184c3bb0772144c79685d2852f00e414b846b10010a5e3c7865306c200e41db834906ea0e4c1ca87e70f860ae42ee83a30db611d40748309197a308c6068297190d0d26212878e839f3da40e7423b86c20c9c732870e839f202c28b877d0a0a0d841bd81c707760ee436386d30e9a1b8437c83a304763e1a01cc0390f1e0f0c1a482e716b6059c15485db07760edc0e786210fcd0f0e40d847701d20f0a1f4c0a31ad50f0e1f1873c84fb0b5c500423b876a0ee42f385ef088d05ae1dd83b70c4212aa03ac1c707760ee426c86a103d500e611d83e9034207941dd83b70c9e145c1e1881b02d619643fa8dcf00ea28944e8869d1a7e1f543f385dd0cd61b6c16b87c30956110c1c8861f09821eb46cb8319102a00fc4dc807904fa11f45058038878711c41e1442787c6391422d44198a1214c21f5c37b0a8214fc3a3869b0dba17e40f5853b0f490fa60e383bb07721dbc71784f90a12202c3be80a306920fa440d85150da61a3c7bd828a87d311c429a83c38c9e38bc26e83e31c061cf430f80d30e290e6e05181be855b0f8c156437788ce14d21a4c4ef0fe90afe2908f4e84ff0df412f835f0831082669f8d3b0411099615c865708290886113850b03920f8c1104235844e147c28581c908f612c4701822187d600b46f0843708720052102c3b907761b120fcc6010e523e1a03bc0770e7d02260448204826716e41098d3504420d241328615004504a61af86d6820721f40ea403d86be0baa00ac015007902ae00a80aa812b005404a40f7802a0afa00bc015002d03d600a827e8097005402540ef802a0e6a008c015002103b600a81028183005407b409f802a03d2042c01501d9019e00a80c080bb005404f405b802a021202bc01500cd015600a805c807f005402d4039802a015a019c01500a900a600a803e804f005401c4023802a00ca00ec029002b0054013848f00460ddc00e87f2804b14246d44023804e123c11a4015804e00540fc8234802b1dec01187f307860fa40138015004a04a40ad87d301de009c2ab8c3a8253) (ReplayFast.packedGroup 6 0xe0602e88c8862f017448542778a22044e57980f48083044c08a804101a108f637880bd04ed0036328800c80c70e1c431400d801a108c03188e500c621e4057c4cf099626a47cf89a080c711b4031823d062e0032031c06309fa0ef43888d3b0a1e0e1c057423d80c60f6c27e85110a561c4469d8d3f047a0f744248381015f11cc05743dd8a22368c2658f9f125908f63168855099608f44a543db89fa144429587111a7e018c1c2819303d6034c1e5c16705df11cc4fd406380c60034177831788462332031c2ef00c613f418b43ad859e3dc2177c4fd043108862e688448333173446440b7859e34da031c3dd099e132c4a0402d9a7634fc28f8de3153e17e42768198802b144402e400d816e195403183db002a003423184cf0996238403a899e801b005405b83db06fa018c006846708c6143c057874f0ce2132c11f89a908f6126403a88d0802b018c1ed8463090600b41d681c90a160884177843f031e10e400a43ad899e3552103c46f11c1018e05b865708c602dc1ed800d0892149422f865b016e0f6c23183cb0a3e003423384a107de0f8c663840f0a4e132c243820708f601cc258862d00c635f41d68c46890f055c4a2445f88c602dc1ed800d09061126224845e890700340748467081d120623788b288c70f6c43c41578ca6055a181c6530605002e009800a85df0724525402b85de00aa230c36f1ed90a7615b829c82cb19440b2432d87220cb217bc37b05ed012e1b7804a88bf11bc49f44498a1e133c459836102ad0f6e236800c87ab34b40d9801e87970d8445d42f3864a112205bc991001a02dc234898a816f003443880b70ca2132c23688d91f3e263205bc0b7001906361c483e30a3e34fc69d81ed03d6034c0b389e31c96176c50a84ba816f1484233846d08de262407483e307b6278c22e85a705e50036328818d0942117c23083cb001a2154466851106f614ac38c8671047e249c52c84cb129500361e5800d119a14441bd852b0e221c4c38c8d3f0d2219c40f581a511410036006882c806b13fc27e889a801b0dec288884f0eae209c27e8b730a562dbc38887130e3234fc348867103d634b46c5801f0232017c1ea8035016e0032230c93d08bf063410c8b81173e01d4419445b86de1a4400f8a471a5a0c9409388d71eb6186c47341a586c234b40d287a488b3368c4bb42eb88e6278a0c6c65108be03a42a5818d07960df44998855064a143c29587190ce2007c22c80331141063622d845f01d2149432d8461006637dc0c68c251066115414a82ea88c32e7c10c445b88b6086222fc93d16fa0862223c25f088d116e5cf86e71065116611f892688af0de415a8a6c88930d8456044318b9a10c2148c35f05210dde0138d5a869311cc207418d8a1614841bb80c9042100ce2908349031a032406180db006607ca0c6c521069205540c6803301b602c2223c367038a0b4c2af415586e205540ed4431856e17fa058cd45068e02c410842278d4e10c200ac227002911066b984411b8d01160228043077e285a1dbc4fd076d11162378218888335cc617443f8c8a2a121edc3e31d5a0f6a207c3e3081d0f6e1f1851f13c6109c72583da806f00dc14144378b82167c2f14429808e010c24b442787c639c2207c51f08be117472284370d9506760ce8bb503662f12201c5451d4d0fde0248b16823f073408f43eb8b861ed21f3c4fd10f10f7642884c910990f6e2e385e287a713741a18f3f09610a26144858105050f2e27e8946878735cc31a85a5106a12da1ddc41708162f821dccd3f153d0ede2368218876b053c4ed43af89fe13ec45642a5931613244cb406387ba37346d78063191a165461282a519b50eb6379870509a206cc65543a7874e0eb41fa83ca875b32fc2078bc8874f32b46588403178d0e8616f8254871f15e46c941938a222daa0c5c19303160072029c37d0e221c6454e867100a50bb617687408687137476142ed9eae26d213cc37d04f10a163ca8284805700ac176432f86fa0e1c49442bd8992250a058c4df01610abe240860c81270af41098093055d05861ae8160844311ec1108dc685bf060c16f407588f601d218bc5110a560c260568710860f060c7a942df82f2007204ac01d012a3e4a15fc283050e15d478d410386c2040a128c1f712750036345800c81e701e407942478e320d7412342398b5e18ba11ac36503a907e62ee81f8840b0dcc59b40cf8292033c27842038ca6266a003c00707b50036003800c83bf001c38d41bd800e150a044c0890759066e27e89aa81e703cc36a819a8323357c141825105be08e20b9cac70e21055e1be82b91a661dd20a2c2b906f20eca07bc2d70be903d6388866080bb0fdc33040178a0a0e2418b8aa31b15002e0778b2e800f005c1dc83bb00ba13fc287820300163eb4389852b08ce1d1c0038815065e12f4264881b015e2002005c0f5000f077c34b801700ba13fc0e98127000e03dc3c740078016001c00b805d09fe080c0e28679037a206c0be83090fcd03de0ef8697002e017427f81d3024e002c1dd83b91f5a1a6c22040f58016005c1b283670faa1eb401cc21313e5002e3b7805d002e13fc26581df0d2e1c3c00380f507120e0c07b878b00161f443f18191007103de00b805d09fe077c34b832f03a6049c00380f7040a1f5207bc3830fcd03d602e84cf1002))) (q (ReplayFast.packedGroup 6 0x3e4073817502f6009c15342dd858208bc16e830f07490c7e1628c950576248a18ec35d057236c436e892310c6261a187c0e301ba026c00e42eb85e20b8e0518d5081270b041308092854f0284162810c852304fc0a7801c8127024c1bb426384c63d82100c1ff04021b42144ce71063a39ea13fc2e701d20c7457b8e7b1ce108861108f7684f3042467c42518b9a0b8a110c67f0521082605e86ba83c30df434786910412271a0e4c2d3061d050e1b887b7028603bc0f0418f856a0c84169827e80cb34342068bf0802f220425280171102142443c8f550a8e0884717847510ea11ac665401780ca005c43c8871105622041be8361039221140c788371e4a3ea442a818910fd063e28b815715f621520c4c51302ad01963298870802f21e400b8871105622041be83610a0a3c9442a82e902ae0ae44228513074621fc36e84750d2238040e9887b02722184173818f0312009c23a8e0101d23c94154840f00ca0a14044401790f220dc00b823f906e21fc0deca2510c9005e11f886510e220ac28b8361002e055c05980bd10aa211413081bc847f08fc32d886508ea147c28b8871105621841b0832102c2055c41886db10aa176c33b80eb1d5d08fe432887110562204430850508ea0c841ac8245027221ea0aac15501b508ce22b89468097131400289ab00961954002804b0c9e1314790899a843b0d7c0f1c46d057607ea0b9c46d02e601720dec2c11ab506be37888f682e71734225409f819a0b2c1098d5b077e098c04f809104663d7a05fc4bd123d012e262804a815f199c0de404b817e012c00280af02e61b8436c83c482e70df41db81731c56143c48386610e2207dc69f8da3118d02be057804b000a06bc1a08c82835f143c0d7837d076e05cc0f183d51c56225a0f1c68f1a7609ec30f832c82e738ac47a40bf815e012c0028173098a02fc06681e3190502fe2878985064a02fc0d7c6e10db219820b9c005098a13f42368219045a253205fc01f118102be0258005098a11b428784fd0a561c64338827912dd012e0578005009605cc0d784c504a211b429283010bba1d2c336843112221b9c05f41af89fa11b426288dd043a25d20b9c04b000a2d6c262846d0a1e13f446e83891b3e198410c81930e72187c388893b01a6176c69f8a9f02ce0c7a025c0af0846143c0b986610e2234fc262800511d6143c025417386da00140b984c5035d072e16783c0835f11b427e8219129903ce1b68aea815f131405781cb09fa0014287823f115e11b402e852b04322444389893b05821a441ca80e7035e03e4130870f09d20a9c079895a847f108c057c005098a02ba0b9c2c71ee102be28784fd015e08fc46e805d08da198410c89110e2224ec69f89c11b4625d2057c50f02e602bc33041738a1e23ac14482c702e61982144c4fd05120b34236866104321c4c44f8b8f11e90a2627e8f1908da198410c8713113e2bfc492426d8bb62bda11fc4c5115d02be47587111a7e012e6d18984807f00fc1ab804a801b0d7c1b08894800b001443c800d03ee001447280050ca202ba11ec0b9000d01d62e682bb00e9072615d8b62800b00340fb800480eb0d7c5b183350479001603a8005106d01d6328846d000a0f743888d3b1f0e176c38c867107120724006823f04da0a24715807505d621ac2648866851334ec7c385db00ea0bac42084c9107909b638c86710e261a44388838904da20ec4128361082a014c1598ac7107109b63788e2b105108fe00281c907ba1c4469f83fd01a6003469d8f870bb60b0415589c104c217e430f85250cb608fc066826d05120f6c2aa80750486356c31c41c9800a11b41ee871103920032216c1350256001a0e4c38d058e2bcc1308511085a072442243dd8a2219821c0c0eb055908fe438886510560d8402941c989fa14ac3898b8f105506961be8e2a800b19441e28381034a0724002823f00190f6e1b980cd0582357c14485ce847f1c64338837d047e0f7438c867107b50f76160826d0426234a144c37304c20334144426d84c209b21edc8d7064a34f4560438183920f6a133c0dd01c600720e4c5110cc206942888005001a1c4438c8d3f0ce2368c0e4837b088608fc48585110e2234fc6d180cd058209846ad89548393069413385110e2234fc22c4191872207241b98261019a0b040c88d7a85270b1411780a515a50696006862d052500163288267001a00140d283c50e261a4444586f11191069628883dd0cc2144438887130e3234fc34886711b4634ac0b381a5070210fc224c443112110fe3168ec487bb144433088b10e261a443788912800b00141e2c50f0cc100161e283dd000a1c64338837d047e222c38c86710e26116c00f8325119d00161ee83c5001a0b0413387190ce21c4c292865b000a2afc13c804b11090f761e283db84ce237a1e2c267001a144433083c507b5001634884fd0e1e362c0598005007e234a1edc5110e221c4c38c8d3f0d2219c46d189771a56069445443c593821c421c0c37b047e110c447422d84c208b2133c00d00d2099a175c0eb05d50c5e1b68b411bb203ba133c65104cd09de19e89ec84cf003416382771116143c1c0866114221c4c13388d284ef0e3418b8277069a144433087111a7e27346d188a8862f14441c683c51a7e2bcc6d1834d04c2273418b43c58a2203d21dec5db0789) (q (ReplayFast.packedGroup 6 0x4b216dc4bd08b908f6512890a837f12f451289048277243c25e891081b3144429584670cc211bc1c08914816b1c4c0b782da80bf13fc1bd8511057638ac17f86db0dba34fc3488d2b03da384402f8119017202d409d80d90d021a12096c1f7025a23240968b9b1132247c7bc89130f52144414782db01d614ac25e84c908ce24841568916825b07dc096888b025a07dc7bc88df026f01d4472412d825a22fc25e84c911820f1c45a412d8a222e6c14782e1007e3de4096899710220dec22182bb0db61b7417f8d3f0d2234ac0f68e11023208f2096c511051e132402e899106f6110c15d86db0dba0bfc69f8691024e04dc0968d2b03da38440b38007037e028c3fe43c781d60f1a1f3c98f097a26321e3c473055908fe54f800707f905c627f8898810f05c417b403f88c2021c025803f14220f1a01fc08705c21184160803f00960014232823e87672a7436d408788ca021c07ac04b078e120c28683e7106e2114438887906be0aec1bd846d0765021e32884650906121c28682e108c20e340258879010e03d2243c04b106d021e69f87b9010e2192241c04b000a21fa118c8c10f7222a203fc091046201fa23dc36709fe074a0a3c1470039119617081f708c1118e2a485450c5d118601c845f80960edc43c445d944a260222dc033106d11162de825c886302846b24301807210c41db89aa83e30d9c27f85dd060227443a381670d2213ac0f8443188620edc01c443b82ce0a9a218c651000a10c401c81dd173e177410c89d108de059c0e080a3134110c601988e4885f11144714421815607021e6c2e911810ed60258876874313fc445438f89fe13ec444431f88da11bc4d042bd970a055a14bc3e308e6028c25c421f88f6147c1f18473014610bc1e683a10872037c22e4039924e00b621d80330072087c1b4850f119a2bbc1668d370ca224cc1a28a25163e25344a5831f0e2200b41f182bc843f233410f88f70ca2144402e8946843f22842888d5302961ae426d84df128e151c4a588f70ca2173423686610992332c38889431bc610840e1417b82960a5c7c1403982f624f410f843b0066233401c894b0b3a228428887bf063e0b6e27f837b0a221c443898d3f0d220b6a18fc661128d0b6e69581ed063e34b20d7c38f086505ee21d803302f613d40508fb902ce233449e88a11a561a6c34881ae82f724f432a8033076a2334450894b05b624f41bd88f70f7e14440bd86db0dba0aec69f869105fe34ac0f6831f863e362a1dac43b03ba36fa16dc4ff09f6227210fc655127905ee49e844311ed021615d888c80ab110c4774033806605ec042892700aa24f20bdc42302f600cc4ae417b8066021421180c105d6087c328838702f612f44c680b1121d05ee1c3898f01622442064c387112622ac32880b1856e116a02ac3b500a90216019804b084621c2019c033124e0b6c01980c9114a002e0748523084a0b9c19d817502f603bc00580b10109046e212834705ce12447b08430815f046c05742db80660b6a22dc50f0bba17347c042db80962182019c03305b610ec1758dbe835f06bc4a3443b8096215216dc0c100090a661b782da80cf026408b403380ce00cc10fc36f084a0d5c1a2821e8067032402580328193143c21d4033905600cc254862b10f5019e32a829908b6354c7c180c90186019a060c0c1029e03040bf80970375116e5c2850f02ad0a661cc852508b600cc254845f0bb603a45ad82e70cb6309414c8c8d1ae601e4232814288bf012c22f8843097a210222dc45b009620aa22fc37908be115a22dc45b0096211222fc6db1a76128a22dc2e9009621e216dc61b163e37c4320863b05b62ab222cc35f02ad0e761bd839c8623145c0b8862106210eee12d82530b762caa18ec6e90c790c0e0e186e90c81007e1678971058a059432d801f059610f45858ba515960594181899d129e0df45ad831c860726744768303129d019622c83bb00c91166202841108262f8a225cc3903562ed221fcbf107fe2fa221ec2cb0a8d10ee1b0815683e7003c0ad4181830207ca20dc17707a907ce0bb8026824b0ae414d40e18146106a060cfa7175e036a033c06709ba136c0fa81f3068a038406d80c1024910c604b806681bb03747d5440f886a1a9c12e43dd9ef6075a1edc467021d0f5605081c0878b0d9c7c543959e7a1d2a18fc119026e001a13ac25f08ae19fc13a422186be0882081c357012e040a153c0a30381007e00f89ac83ff0b14567401f803e267209fc0a103fd007e00f8017027e0b2c050810311d9007e00b839502ca0c7c15382dd051e071c4618987003e28944b8832d13650a9e1b98205019a076c153813d04cd0c7e2a38b0b063d0e5600b8517027e0e54066837303b604f410280a1077f0b2c086826301cb039400e413f8cb605945874093812604fc230439591860d840ab894e86ef11cc08a43378a2e0e1c0b8862114ea1cec3a583371e79086e239821a869f10ec21e834e86af1094173834702ea05ec03380271ec10d061be86e2839f073c0e0433585a60c8458d41ff8596040e17380e902ea05ec013810c81771414081401f8ca60d841be816106420b4c36e801f03fe0ce200fc51706c214141be801f0aee0bdc12286db0176046469f800703d90cb65d78092842f16ec10b825c861f03f40848af681f33e5c0a6829681cf) (ReplayFast.packedGroup 6 0x2e401a88e5026e01544d084c9135101562888473055a06341f180eb0db608a422b816100a904de016896a826b05343a08e47009a030c17682df0735031e27e821c817304dc05c80c703360d7c09a40c7818e02e6003814d1c8e00d429280b8826f04641af8833018e04d60f189aa818f110c06386da8257031c3884119806a36ea06cc1bf0a5502e632d854703e22392053c32105ed017e053840e800f001c06980b901b203ac095805f0a2200b408c823c825700d405c88de82331a3c49e8d3f1305036e01c8ac51271036645880b98172001c06980d901d614441bd81ed0d3634fc36d811906c2036a08cc6910de208ca06dc3a3057223da06cc173006a02e400380eb119a0ba447240b9800e036c28880d306f607b469f86db01d6226422b88a080bf244c4c886f10d1e34fc69d80ad153e17e4253818e802b2dbc0fd829508a9001e00a800700be244c288805d1321022e3888d3f153e1c4c34884ff06ce11ec70880b9023234fc0e38389040208fa02fc0071161005601a88df000f001c09b801500be022c1b084ff0a220364236866104ca1c4469f8d9f015a34ac25388f481b3055c478408b802a04dc003805f06f60aec03a8443082a0bfc36d846f024e34fc69581670736268202fc511005a017c447888d010b0d740ab405f88861b6c1af851100be055c056889e80bf110c36d8d3f1a5634ec13d4007826e00540428485000e13fc02f89210612036202fc4c300be028c239808b144a0a4c481408b89fe14442368661082a1c4c159817e80bf144448a846d0cc2289420a871101162402003c36109fe0a3c1bd8511038e068402f82bb08860bfc36d86dd026a04ac69f86911a5607b46c5816f000d0216288802d03de225444780850cc107be28884430dc21b6433088ba826f04dc06d417f8d22363c0884173806a2322042c35d06f61c4438c8d3f0ce234ac0b08085074500f64ab818d12b5005601e803502e6236c456890f002a26320b9c3af005a22c40bf868f0d261a4437d871302e6144429584670a2219845d5818d07cd05ce46288d9017a05ca0bfc17f03dd031e69f8d3b018e2a7a09cc5010d7a0f12043c321010d00f601e8b9b04f20a3416d83610a2204e448c87a70cc211b4388871316de099469f869105ae34aa09cc37b0a222b1409c868f0d220bfc69f86dd0e260ae469581610cc223c40b381ff12050b6e01e8b9b04f20a341bd844300ea0aec36d841505fe34fc2378127027234ac4cf816707350a361b08511005a0b6c47d828d0cc10b6e288802d057a14ac221807508de1b6c4b3895f1a7e12f469583cb12d109e65cd851105b60d7413c88950cc211b4388871903f634fc3388d2b02c2021213ccb9b05b609e45cd85110a56110c33086db116e120469f832905dd0b6e01688a3043a223a16bc1d3085a075215ec36109fe0a3638887131a7e1a446958f6b03a509e61bd87110e3234fc3388d2b02c229b4042c167010900f601e8137806a04dc464403d806a0e3c4418887057611b401e423d82fe243c0f7cac511f105fe378847b131a04e44ac413b805a23fa06dc0351115021604281ff08910326059823480c70b4c1908748806b05f401a890b006a05f40fb897d057a24ca01ac03500c609e4064813b0642036c49040c982fe07bc5b3889680c700d4287813b070605fc06481c503ee08f403187470c92187c557818e847b2d9c4a640c9806a05fc0f78b67118100d60bf81ef006a0a3c01985d30e9e19c406481610846244a064c17f03de00d41bf828f00660b4c2e9874713aa07141b182eb0846032201ac1f711ee07dc01a88a10ba61d3c338813b02c20d8c0fb87470d22108c49b823d017a028c1ee4279924219e4489424586ba0b6a11ec4c3126905fe005817e831f0b5c4d5417f96b60a340fb827908462d9c0c740db9f4a0d140bf8fa709fe09140938f8d01b606ea0c7c1c5006608f44bf891d1292063c4c9423d838a08f41808905125a0ba44bd43018ba634c40b0428d83ee00cc13c8b5b114e0a345b388bc851b174c3a7867102c20c0213cc1f700660d04562868f0d2234ec36e8279097a00cc146817d06d10a360bf8fa70a1e3dcc30f828d0382036e04b80da86d305844978457120d0d0621181f716ce12f4457889f112e0f3445c423d83ee2d6c49c8973047a28aa180c42311590bae15a82db86420d0213cc42304f10b5e4a68921057b0e1c0584279805a12f413c81f7084a2d9c5ad8375131e244449d844712e909e601989bd12b505f60be83d4847b243c0318972810b0ae404241f191be06fc2e682bb04f2348a0dfc46d11c905ee075810c827707dc019412d816222ea016c02d05c204b41808033007e0bac6dc402d827607c4016413b82760b840968301007e13d40bd81be83e30b8401f813b029604b418086b903860b6c0a583710782092c758413b827607c4016c2e1025a0c0401683850a1a08f422b86db1a7e34ec0f5827b894e09ea11ec2e1025a0c0426184a11b7a262c30d8e9b13d507c609d82e1025a0c0411e84bd06d20b8401f82d7163e22fc170803f025a07c4016423d85c204b418084bd007e0bac22e413b847a0b84096802d0602143425083810986149432d82bd0276243430d89ea87030b5c170803f025a0c041b48b1f017d08f6170812d047a0c02096c2e1007e0bac170803f0862)))) (q (q (ReplayFast.packedGroup 6 0x4643483b710950016002803510a60edc0294007800600d441b8423002207dc001803508b600d400282e716b6059c00340118006121a003c86510e2018c43f400380060044166836b1ac600a4003846f13420edc4a14007814200f4288800709fe004400182cd0a561c4c348836b07560dd40c980d303860744086403d8022000c166802906d6358c56d800709fe030a014c21b010e0382008c011016a001c06780110052000c1608055054a028c0758473022202cc1f78261018a0e44067802900060044288800709fe14ac049851109fe1c443898691046a2544512803c80ab000c014805501460b04239821f0022033c00385250cb6264414c83890192257202ac003005200440678511000e13fc5d5852b0e22270469f80ad172d00a6014805508e6028c00182cb01b900a60088029016b11b44c84029819e0044014800680ab01540088007019e2eac28884ff0a561c4c348821901b5015600880cf000e2eac014c51109fe14ac3888d3f015a2a7c28884ff0a561c4469d8f891b3e129c49d4011819e038c014800305820044051847301b9004600182c104c20a3c00380110a220154330813680230d8428889a908da198406280110722260202ac37b06c2071405a402981c6033c00182c101d6012c00384ff01b2028c23981110166362c3478d3f1a56059c1cd802907ca015206cc31f01b1038e067800701c60d842888157128d038e067846d01b1029e0b380a681bb085c2228d6d042a364a06cc511000e13fc15e852a819f000c16580cf0006040c46f40cf819e0374287800709fe028c0758473022202cc6c586910e26000c08180d881bb143c00180cf0206037400380eb04c213fc292852b0e261a446c580b30cb60df439c841f0bb6187c1558d7b06760a0c121863e81bb11b410340cf8006040c46683b711c9032628884ff08da19840c9871301a61a440648110818f0d5c065811a818b143c27f848a80670bc41424007800e000c1b582cd0066028406681db019e02fe086813d0073012c072403391760edc45080031b3a001e05f88b1000e00e45cf851106ba031445080c70065031600180c5018f11b445d40c58a222dbc29580d30e3219c40b083a5115100e6001813f1115001e00388bb09fa11b445280c5043200e2062c5110cc21c440018d3f13820cb411840078006001c44540bf80060814066837303b604f405083bf0005025615c824480ff0ad413a405f86f2049202ac0e300fd014e00283b4807f0b8401f404b818a098a01ac1a1009500ce32b8144805b136c1e940118caa014a003c0e70065000e001891b000600d400380550d7223241c48171076e11b439c81930bb6034c01688f68007017c00880bf000500b61c682c71af2358a008c055000e000c0518d290282004402f86b9071204b407788a08007001c02f851100aa00d401682cf014202541ad83d51eea059c093800309fe074c34786911a7e1c4c0f4852b01a6083a001c055000e028401682cf07760f5403c80ed1eea00d404a833b067a017c35c88b5018e09742da85bb0b72000c23e802301ba1ae423788a1056e07e2063c6a70162090c72983a680bf001c01680c7059e16f402f40c78142001c1678f2100aa1ae401a802d018e0f547ba83a1012a01e419e833b005203e412e86350b7616e423e8023018603762ef80dc81f33dd41ea80a1018e1a9c12180b11ca60e9c47140ef858e099c1bb40c3885e2332058c243063902566b18f21059e02841d683bb07aa3dd403c81510282067c6bf83c30a8a088a02ac055123e015404a84c9122e001c1b68d63097a028c69481c10292248405882de80bf11cc02f409580aa025409d8899158a1a3c2648d3f122e10ec54f409580aa05ca045c4210385021e05184211a51015601a800700aa022c1b68d63010d022e02a8007011634a40a4813d01460db46b1802d01de025471880c31ade137426d8441018d03be02a8007097a0db46b1818e818f0b3c1dd40b181be0d22045c035000e01541b68d630116021e0438389135202c44a5408b8992022c1c4894301622682045c8e1076e232a02ac055018e2e6c45f808b017f34a4153812702ce11ec1dc868e8117268c288846f0a5608640454055818e0154003802d01de028c05f8d2881df132428888b500ba2682063c03511ce00d400380550992238c0518d29005a02fe0e0817902c6013c167844480ab046405f8363006a00b45cd8ded018e028c28880551a520704093816702ee058c02481d30d1e1a4469f871303d214ac06983da818f22fc25e88c0817f00b401a88d30a2200b4452805d12d5021e472850f010d02e615b83de810f06fc24488cc80ab34a40518aa90382005608e819e800f001c48980150a8e14942e6865b19ad00564c880078172144402a8007018e005404380a31c62242c1238660810f031c05c8055122e13f4288846901dd0056016805511fd001e0038055002a02fc0438920817f0534694408780aa02fa00ac0551242001c02a80b9018e04ec0168df70a22021c00a80f90986240200ac91708d200b46fb8511010e242c27e852b0e2207ec15984bd002a2b1c47940c780aa246a05cc0351192015602a80c7017103be29587111a7e0ca41ea40b987aa00d405c800702f2060c0778f9711ce132414b88e280ab02e4003813500a904de26489a080ab) (q (ReplayFast.packedGroup 6 0x4d61c882771ac504b606080628003166c000412b8256318c0d58bd8825706b40da8bbe824b015426680c28237067400b41198a8e036464a40c183ee108c00880c1011e194c17240c18846196c008837d0ca60b2c02e835f00060acc16280ad023203141ef86db02520c94042800b014603042de8e6f0c7e0c0c11c825882330b14056800308460044165805d06be09f40c4808682270b2c6b0411198ca06ac5ed41038206104c20883f917d5040e21f84170802346207fc4dd09c903e622581b1034e2ee207ac9a9051622fa072c51701c903be26f8e8281db0d0c6d440e586c20dec0f5869b04ae070a070cf8f002d023e00882b90159002e05f80e108462d6c01982e700162d9c0b2865b01b2151c0478f75029e03fc0a983d117f6103468a40e38c6e36aa05fc0bf002e0394071865300aa02745ad837905723564076839f0db625e41ef891681db038c5ad80ec81cb038c5ad80e501db0c944bc40e580aa3d5445a80e30ca6015404e83790ac6015428e80e50baa268a072c47500a9038e211898a817f2d9c02a8475017d038623a8b67017d0276211809d1e4a038407180ed10a224e44a480e516b624b2072c65306fa0c942e9874f0ce20bcc09480e5113903b628e80e788ea1752072cf5511e5038e0708f2508ea38044a540e1813a005c01e8f251efe3d2c4508a470d221b74070864f05e503867928b5b1265027623a8b67013a02fe13f82fc813b11d408d80e91e4a0c6c0518af71bde3dd46b6804907ad025602e89210a2602545c2815711ee027479288c8813b144c0ab88f70ca6289407b890a812b017404e8159012902767c788451242130448f409783322392019c0e1012e0b2c05f808f0596028404b80e1013a3d7403e80550066196c0b2820a813b028402582e308e634a4148814f07ca06bc513409b813a031204bc0a10382012c16f80970136000c0a781c28137012c0c182df012e032c0c2810d01d6070c0278287080635fc04d40e181c20b341b583ab068e012c1ea8f7507ee0b7a070c42300c62bbc0628087059a0ec43278a24817f081405080cd06e602fc0ed40dd867a28ba00fc28b019d00061828603046e188c0008e508007000c00f40178006005a06dc00302d903660018b0a819f000c4d640c98006230a063c0031261031600189868187000c4d84087800626ca042c003110101a6001890880cf145c1bd832502d2042c6d18331061900fe1658066807b000c4ce84750006267428d8531000601a44cd803d133a141c01f4069800626747a580850c9e00f44c5899100d2265c06388b1099a21c45b388df0a2e021c49e87750e8e1c0c1e2891301420b2c0454085800611d44ce406980063d1c4ce403d8006267401e8477019237fa01ec99b0006267423b803d010a237a01ec003007a21c44ce84770a3a17542608996807b000c4ce8477018a14d4284864f1162030c46f8f25127a0fa44cd811b00d202cc4898353007a144c35d40c3818a030c064899a8117022c08a40c38006267423b80858a6a193c06280c30e9a3e247c380851279032600184dd133a11dc21382551c06034c074853502ce187c46f864f0119031e0018f7f1339022e0458116818b000c717899c81871a7c06184b310e1030e00180c3132e11e44ce84770e0219bc34f85130146031417d80d3021e031c4bb862109560f6439e40c78166073c45881c10386140c0c0812706a6075a062c1670381030e001899d08ee3a7a05ac6430c8a008a056c003129d025628487b6811f00440018035003e05944b889b311860d741be8513012a23b40ab808f129e2b1c36d8e2b05ba248a04ac0031366144c1ae810303ee26b458589230412253a047c00312e2014c0e48986806b00d404780950ca60aec1be8b6313550256329835f0a26025428d847505fa175427c80ad010e0aec3298245018605f44be8981027224ca056c26911a625ac0188f25017a1aec49340958ca6110c36d8d3f1a760ff47c380d30bb609aa047c8c1011e0254445408f88ea229404388a104a222ea01ac0ad006a023c490806911d5023e23a83610a2e055c4a6808781d62d7a01ac0ad006a1474173842508ea046c17e827f02ea0d2c2ea84dd09be07646944035810e2324329851306fa0d8405a847501d6023c70682b305460a7c1508034816b0d840ab88f6810f02d404388d31e8e0bf427c80c391ca194c28981c5119a239c50184790e8e1d343638691069e2c9a043c6530a2628947a380b50a3611d417e84dd09be13841b08157010e24ca05ac2c108ea023e17e80eb1ce2383410d8115011e39ea056c0ad012a01a444b409582fa3c9445286531152025445040ad9182222c45280ad1132194c19a82dd115102b645288991142194c15c82451152146c23a82fd0baa137426f84e1010f3dd405082cb0836076408b408581d609b2034c475018d018e00188ec80bb000c49140558006269a029c00315c900fe4c584bf132d00f648985cd132100d61aa83a28053000c4b84011933a000e3288002800f0cf46fd40059e0a1252001c005002201a400282c7000e00d400188790a2200a4415805d108900a61c6851104c2044a008c003006a2154001845e800b000c01a8005000e079424181bd01ea2bec0034005800e000c01f8511006a0044002884f010a216a002c003000a001c288812b0cc1) (ReplayFast.packedGroup 6 0xee0018116801705dc00581531a1100d66598145198100c6680805517b900561648f32800330b46148c33000230d2006c33b1e6100266d580b68007000c28d84750baa03f400a8009135e002400a837d059605ac00682cf05662e1410183a30dba1a4451e88c08013000c17e82cb0a8e000c23a8031001a13742838009006a332c01d811b135100d6001847502e6380c1f181010205002626e80031efe00d428c8009059e0b2c159809702a203f41bd835305620e8a018c03500061464018831500c213e40068009059e0b2c1598547007a335c5c2809702a22e9c36e8691148e075448f80bd135101867948002806b3da400140319efa000a00ac031002a128400682cb01fa373c04a8d3f0db6032a018c2b3001a005416582cf007a37dc6e7839d1a7e0c9c36d80cb11fd005600a816b0012222a00ac00d0012005407e8031024e04c4473861b001a0be4125819c80630b14165800900620b2c16783530012074c05388cc80631a4436e80cb11910056004801511ce002407e88d3001a140c159837d0475005600a8002803302fc72d805e801b003401a800301c2005c0508d51015e000c1ea81671eea049c6a482910142354471880df087a05b401885350c9e006201ac017001a03f405080031c623dfc01a405f80be054c09f8bec80bf2fdc0ac8d1e802b141c17e8002801b003400b80a100be00240e080f900f6005202fc00d002e02840018009038203e408e819f00e605b439e400d801a005a018c663001d006600482cb056603f404b8151170a0dec1d186db0dba34fc3488b0703d500360b6800c801f003c5f6814517c9003e02a81591a11003616580030a8e02840e0816701f2146425082c51c0237fc012853501fe13e422080af0cc6003412686350c6e003c66a801917e601546874019803205945ea8bcf00022fe200ccbdd02de3402007c0a100120b2c07e809701ca0542006c0f90cc60192005c1771a2500260b6800300121274007400982da000c28e85d50016109400b8b5b01d2027407e837903ee079416582b30a8e14d42988e6904d6193c27c8def079e002400688bb04760504018824d01c500261bc8019113222a41928008803302ec059808880130d7c12f85dd06f204a436d86dd1a761b0405c87030c8e1dd414e805f0b36135c03081fd1cc60ce435886b30c0a1a0c06b800901520b541108273041a172c0ef400b8032002a007c00316b603a417380a502e6043c00780198b7a01fa007c2cb001e0064068416d88ea000a0a8c8990b9a22ea097c8bf025e25b409888a4805f3bbc0178116815703ec055414182ea14b4051c17d0145042608481511962050465f415182da05446564183889a023c64e418196b6007c064805d00c603dc05682e9019d007e5ad801f045a02b200fc06306fa03241b080cf0a0a078400f8033024e02141f081a9005105fe0c283d482ef05c40a28d1e82d303040b1c06302d203120a4c0cd057d030e0428029018603140648365147a1a3c69f89fd0259042665e8caf02923322082c33b1c8500ae0158162820718d408140a382ee32c2006c17f001a000c28e84190006142428e8109020a0842006c2cf007a00340bf407f80061474005855d01450036165800d0006147415988bb00fe005c005855d015f16f4051407f8bba0e1c0e281570746135426986db0dba1b7c1f0891b1a761b0405c82010d2219b412f807f0c8e0a6c6da85fd0b7e1b442b386050b3602ba0bfc16b11ca0b3c165803d0a2e00340ab416b9efe000a0a5c5dd066d050e5e281ab18a101d668d81451a1d000e16280cf01fa0e6403a813900060b2c0a5814302d5052e07e80ad030604e4031817f08ad03f6167803c80eb04b41678139030606041c2803d00ea05fc0944075800604e41678183007a033c0628325010a028403a8f831aa6052c0ee832b01fa04241878289037101d603a80c883070b2c02e4181858a02b20bfc6db1a763e220b5c03d015a017417480c882ab036454a4143872605ac0a184db03ea35140c380fd02a905f60b8813d195d05de0888cc882eb32ec0b88cd082e738bc238842681bf39ec06f826a804f0b2c0134055881a01520b8c40b00a905be204805482db101c02a4165882601520b0c4c700a90566200805482a70ffc02a415187f601520a6c3f900a905261fa8054828b0fcc02a414187e2015209fc41700a904f620880548197194c0d2403f819600fa09dc1ad0345048e7a580c0813b0274060401b803607ca088c40500a9004e0098110824331f4644800119a5046e2668054814711dc05181c11a52040c21a8eeb00a208ac6c9863d095e118c1898350815702ac0ce40f98386046a01bc121024606ec07c4027804e00da009c1b500250196032843500a900ee2358054802706b45e0400f801e004c01d8196827305943278f20820710cc0818054817f0e9c02a40938a2e071c2ee8f8909260adc3a586c305a101560498f210cb20152049c0931315029e2698156812704ec48b813d017e145c09c83610ca604fc4bc810b002e0d8404983d5014e259209fc22d027b04e41b080bf0a2e055c4a140bf817e238a09dc653027201d44d0413980aa3dfc45a40f981f2005a09bc387072a193209ac5f90d921d1a046c2c71c3e08bc09a861f071a0b1c7b883b11c820cfc32781670792153c069808d00c5))) (q (ReplayFast.packedGroup 6 0x6cc61f401d8222327a00cc0090006045400e813d0222028400b8019049231340d98cfe8033028400b806f0012010c1248cff02122d2c5a481ad00fa006c6348053003100760048015014201bc00b8249021201f400d8053003e00740218027035a1ab40218109004a05c45bf801918dd00960218b4718ce00662568da50bb20064022401f8366009a00ecc4b02e2313a00ac009003d0036004802c800f00ac023400580120134003801b009e193c019800500aa18d425a8030800f0054201804d009e193c6e18033000a15d400380eb0081001e20180030066290457b80d30a8e001c027801b001a370c0128017009201ec0b3804b0156045c00e8b4502be00fc0c5832f0106239c0f3869b0d2200f409780f4809307dc5208048809b013c0268108809f00d472d404d9d56016a022c4f70852017421c8146803b0dbc02289f7003901062e78e5907d500c6001807100ee0452016c019005900ae31b8040804f33f40b88d04804b3dd40188051004a01940db80110c9e00b41538004804b00b4008854700723dd4271803100aa00942ba86350b9e01646fe85c502f20614013804f050200ac02f82de804f004431a805902f23dd40db8055004200b401884e1009a009c0ec803a804f004431a805902f23dd402a8021096201ec2a3814f06de009a02fc0f1072d01460288d8c800b0504002405d9d3a001202dc53700090096012800480b303b4002405581fe0012029cf7f00090136077800480930aa4002404786b20012020c30b000900e66ef8004806f1cf4002403385fa0012018ce01000900b66d480048053175400240218a32001200dc51b000900662838004802b196400240118a6a0012007c00f197a0514657400f829a0444656400d81ce0012004c4750009001e7aa80058182018c008800d011a0e340028009000e04e40018029018a281c1698323044a2d42006c0ad019e030403181391f121d1c3488005005200440048007034200c40798b550191001602380031e3234dc0078009000a084c0068a56801f3de4008400981b200240018011071a34dc004800f002203ac00a80091ac6004200ac009071a023400381a10182000c19f836d022a01040358021156606546fa400f802200241c68547000603ac0028473001e0cfc0828d85002a041c02f401580060024075810d048209bc02e400f9ac60026056805d056e000c08c40078012021400880031ee20d6c019808d071604e4060806300ba006c056851704be1774049861f026e089400340098012021400280030142096c112800f0066030403180c5010e006c0a580ac801f004400180050142096c1128f790272030403180c5010e00a41698310801302140048011000600cc00280a11eea0c1c1ea800704ba013c0588ddd095e3de41138018801300cc06c4007800a000c050825a800b003c00b8005001200a2002c12d000e001411280c506460b4c5a84009802200141218003076218dc00440078006001c78c8007000a08bc09c80030cb6060a003c011039603241c58005045e16942dd80b50492003c09c80c100063c8431a801500c600a401680ad06ca024c0b3813b00ba001c18c834d00e50056042800f802a05fc00282490b7a01f42dd8f7500661cdc06c800e802b00142d280c10006004400a86370c6a3dd41ea85bb023a01e40cf8d7f071a358c19e833f055e00dc024805b00b100de00285a507aa01e46bf8003049205ea00acf21002100160028099049e024401b803900220dac01380030292029405083b11b3a044c00a8637068e36ac21b82830186041c07d8d5708fe2bdc24a403995de004201bc0111e42001404880a10b7a00dc32d8317024a005a01bc635000600dc32d838b1a7100de00280a1010a03040318169000a028431a824f0c6e00e4026803700350136001809a807303040368d7d05f20ea406140378272000c1de89d0805b04e4060802d00c500c609c80c100c602140b1802d84e202b200dc05d056e02b2002c011000a151c00183b104a6001406080330502085457785bd0c6a045c08680d508a200e4229801701f200dc08e84b5009a014a002c00304a6000c00d83b1000a036431a8cd501f201842de8f79066636240188c95005a0c145ea805519d500b603482b7018d006e32d800502720552002c0c1000616e42de8133042a36240088aef00663aec1d88017019a18d431b80c301f200142ec801b005a01341f6805381b604ac0a28bbc803f000c08a40118182000c01e8063008e00a4008801f018a014c09c810b0cb60214019805d057633da00fc03d000604e432d8075003e019a03ac65b008e04e401480110182018c28b803d0006055c05680eb0322019e02e82bb1939011e06080630a2e00f402381390302027c07b805d08b202b2023c03d06fa03040318003018a04e432d8047010a00cc02e82bb1c560ecc67b40478272031406080630a2e00f400181630586019c4e8808f044a0ef201ac003008e00d2039c11f02b6013c02480dc80c3094c12d804f1f21013604081b50285001674580050935003e2a3800e806b013408b401186ba0042006c4030019002e0058035049e01c403980750c6e09240304075801614d409c8d2302223452039cd0702223402030c4a10c6a048466a403580ea04440a68d088017002c215844f0069002e22780a50015) (q (ReplayFast.packedGroup 3 0x3c00b800d002a00ec0558012801f002400180a1011500360888165178e04440038c210142005c08d80058012004407d80050016000c127800d050e09bc044891880170024051400781a6002400181150016001c0508017001e06cc0048ca2801f002462040078012034c0058007001e05f4686400f8012034c005800702e23322003c0070012003a005c0d30012007400f800f000f010c09380a10012000c2d18071049e0084003803900a616ec0ae815f1b4236940e682d90c4a12d401180570082187c31a86330b8e04cc005812305ea13e401e809702a20d6c3298134803f04f40888cb0803b028400b801d0222) (ReplayFast.packedGroup 2 0x400480031ada029400040038012000400d8029006a364c001841d006e016c0758dee8007002401a801b0052364c2bc8eeb00060972000c01b000200240018029005d00060048011001e005c0b0811b001a002c00386370c6a004c1278c7b000a006400040138012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22662 : (runProg 6 (evenMask 217) (s22662,get4 s22662 0) p22662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h63 h72 h80 h84 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s22662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4583 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z6062,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1827 44),Z6916,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 Z2865 56)⟩,⟨⟨Z141,(R (R Z5049 u62 62) u126 126),Z141,Z141⟩,⟨Z1140,Z6262,Z1140,Z1140⟩,⟨(R u109 Z2121 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3382⟩,⟨⟨(R u72 Z385 72),Z5444,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1362,Z6436,Z1362,Z1362⟩,⟨(R u45 Z2334 45),(R Z7692 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3719⟩,⟨⟨Z546,(R (R Z5691 u62 62) u126 126),Z546,Z546⟩,⟨(R u29 Z1565 29),Z6610,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2555 113),Z4206⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4703 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z6118,Z927,Z927⟩,⟨Z1851,(R (R Z7072 u16 16) u80 80),Z1851,Z1851⟩,(R u63 Z3018 63)⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R Z5113 u62 62) u126 126),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1181,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1181,Z1181⟩,⟨Z2189,(R (R (R Z7435 u16 16) u80 80) u92 92),Z2189,Z2189⟩,Z3467⟩,⟨⟨(R u65 Z441 65),(R (R Z5497 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z6480,Z1414,Z1414⟩,⟨(R u109 Z2421 109),Z7795,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3794⟩,⟨⟨Z565,(R (R (R Z5759 u62 62) u102 102) u126 126),Z565,Z565⟩,⟨(R Z1629 u16 16),Z6676,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2603 113),Z4332⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4959,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z6158,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1937,(R (R Z7194 u16 16) u80 80),Z1937,Z1937⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R Z270 u8 8),(R (R Z5181 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u72 Z1230 72),Z6350,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2246 44),(R (R Z7456 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3536⟩,⟨⟨Z489,Z5544,Z489,Z489⟩,⟨(R u93 Z1487 93),Z6534,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2502 49),Z3875⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5974,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6771,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2708 113),(R (R Z4414 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4989 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z6210,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2027 103),Z7342,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3319⟩,⟨⟨(R u72 Z331 72),(R Z5268 u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,Z6396,Z1307,Z1307⟩,⟨(R u109 Z2316 109),Z7511,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3618⟩,⟨⟨Z509,Z5610,Z509,Z509⟩,⟨(R u29 Z1503 29),Z6572,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2523 49),Z4079⟩,⟨⟨(R Z721 u80 80),Z6016,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1789,Z6840,Z1789,Z1789⟩,(R u103 Z2832 103),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4614 u62 62) u102 102) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6080,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1831,Z1831⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z165 u20 20),Z5066,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1145,Z6276,Z1145,Z1145⟩,⟨(R u44 Z2151 44),(R (R Z7418 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3422⟩,⟨⟨(R u72 Z395 72),Z5449,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1375,(R Z6452 u92 92),Z1375,Z1375⟩,⟨(R u109 Z2359 109),Z7736,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3735⟩,⟨⟨Z551,(R Z5708 u102 102),Z551,Z551⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6618,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2575,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4910,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R Z6128 u92 92),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1860,Z7099,Z1860,Z1860⟩,(R u124 Z3033 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z5136 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1196,(R (R Z6314 u16 16) u80 80),Z1196,Z1196⟩,⟨Z2209,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2209,Z2209⟩,Z3493⟩,⟨⟨Z460,Z5521,Z460,Z460⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6496 u92 92),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u44 Z2452 44),Z3826⟩,⟨⟨Z573,(R (R (R Z5800 u62 62) u102 102) u126 126),Z573,Z573⟩,⟨Z1641,Z6692,Z1641,Z1641⟩,(R u113 Z2613 113),(R (R Z4361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4967,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1025 84),(R (R Z6176 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1946,Z7226,Z1946,Z1946⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R u72 Z284 72),(R (R Z5220 u62 62) u126 126),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u84 Z1238 84),(R Z6360 u92 92),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2253 44),(R (R Z7462 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3575⟩,⟨⟨Z496,Z5566,Z496,Z496⟩,⟨(R u93 Z1491 93),Z6546,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2508 113),Z3883⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5984,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,(R (R Z6784 u16 16) u80 80),Z1735,Z1735⟩,Z2734,Z4426⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5003 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z6224,Z1095,Z1095⟩,⟨Z2041,Z7356,Z2041,Z2041⟩,Z3328⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5298,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1323,(R Z6408 u92 92),Z1323,Z1323⟩,⟨(R u109 Z2320 109),Z7576,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3635⟩,⟨⟨Z518,(R Z5619 u102 102),Z518,Z518⟩,⟨(R u93 Z1527 93),Z6584,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2527 49),Z4095⟩,⟨⟨(R Z746 u16 16),Z6028,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1808 103),Z6848,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u56 Z2845 56),(R (R Z4508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4665 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z907 u20 20),Z6090,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1835 44),(R (R Z6945 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z5090,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1154,Z6288,Z1154,Z1154⟩,⟨Z2179,(R (R Z7424 u16 16) u80 80),Z2179,Z2179⟩,Z3452⟩,⟨⟨(R u72 Z402 72),Z5458,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1386,Z6460,Z1386,Z1386⟩,⟨(R u45 Z2386 45),Z7747,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3758⟩,⟨⟨Z557,(R (R (R Z5723 u62 62) u102 102) u126 126),Z557,Z557⟩,⟨(R u93 Z1590 93),Z6656,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2579 49),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4925,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z968 84),Z6138,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1868 u108 108),Z7136,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z244,(R (R Z5146 u62 62) u126 126),Z244,Z244⟩,⟨Z1200,(R (R Z6328 u16 16) u80 80),Z1200,Z1200⟩,⟨(R Z2236 u108 108),(R (R Z7447 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3500⟩,⟨⟨Z472,Z5527,Z472,Z472⟩,⟨(R u29 Z1469 29),(R Z6504 u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2483 u80 80) u108 108),Z3847⟩,⟨⟨(R u44 Z580 44),(R (R Z5845 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6704,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2617 113),Z4374⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4972,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1034 84),Z6186,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z2010 103),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R Z298 u102 102),(R Z5238 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1254,Z6368,Z1254,Z1254⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7478 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3589⟩,⟨⟨Z500,Z5587,Z500,Z500⟩,⟨(R u93 Z1495 93),Z6554,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2513 113),Z4050⟩,⟨⟨(R Z693 u16 16),Z5994,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1760 u102 102),Z6805,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2782 u120 120) u126 126),Z4443⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5010 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z6238,Z1114,Z1114⟩,⟨(R u103 Z2061 103),Z7376,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3339⟩,⟨⟨(R u103 Z342 103),(R Z5422 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1353,Z6416,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z7611,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3645⟩,⟨⟨Z531,(R (R Z5645 u62 62) u126 126),Z531,Z531⟩,⟨(R u93 Z1532 93),Z6592,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2531 49),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),Z6038,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1819,Z6857,Z1819,Z1819⟩,(R u56 Z2852 56),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4686 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z923 84),Z6108,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1845,(R Z6987 u92 92),Z1845,Z1845⟩,(R u124 Z2987 124)⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z5100 u62 62) u126 126),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1167,(R (R Z6298 u16 16) u80 80),Z1167,Z1167⟩,⟨(R Z2185 u108 108),(R (R Z7431 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3460⟩,⟨⟨(R u1 Z408 1),(R Z5474 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1409 u92 92),Z6472,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2409 109),Z7770,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3764⟩,⟨⟨Z561,Z5738,Z561,Z561⟩,⟨Z1606,Z6664,Z1606,Z1606⟩,(R u49 Z2589 49),Z4322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4954,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z6150,Z979,Z979⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z264,(R Z5159 u102 102),Z264,Z264⟩,⟨(R u56 Z1210 56),(R (R Z6336 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2240 u108 108),(R (R Z7451 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3506⟩,⟨⟨Z478,Z5535,Z478,Z478⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6520 u92 92),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2490 49),Z3857⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5962,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 (R u84 Z2663 84) 124),Z4383⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4981,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z6198,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u103 Z2022 103),Z7323,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5259 u102 102),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z6388,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7484 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3613⟩,⟨⟨Z504,(R Z5599 u102 102),Z504,Z504⟩,⟨(R u93 Z1499 93),Z6564,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2517 113),Z4070⟩,⟨⟨Z715,Z6008,Z715,Z715⟩,⟨Z1765,(R Z6830 u92 92),Z1765,Z1765⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4470⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5027 u62 62) u102 102) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z6248,Z1128,Z1128⟩,⟨(R u45 Z2084 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3357⟩,⟨⟨(R u103 Z346 103),Z5432,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1357 u92 92),Z6428,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,Z7681,Z2329,Z2329⟩,Z3671⟩,⟨⟨Z542,(R (R Z5670 u62 62) u126 126),Z542,Z542⟩,⟨(R u29 Z1555 29),Z6598,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2551 113),Z4162⟩,⟨⟨Z776,Z6052,Z776,Z776⟩,⟨(R u44 Z1823 44),Z6875,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 Z2858 56),(R Z4556 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4584 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6066,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z6931,Z1828,Z1828⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z5058,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1142,Z6264,Z1142,Z1142⟩,⟨(R u109 Z2122 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3385⟩,⟨⟨(R u72 Z386 72),(R Z5445 u102 102),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1368,Z6440,Z1368,Z1368⟩,⟨(R u45 Z2336 45),(R Z7696 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3722⟩,⟨⟨Z547,Z5693,Z547,Z547⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6612,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2556 113),Z4211⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4704 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z6120,Z934,Z934⟩,⟨Z1854,(R (R Z7074 u16 16) u80 80),Z1854,Z1854⟩,(R Z3023 u60 60)⟩,⟨⟨(R u72 Z185 72),(R Z5118 u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1183,(R (R Z6310 u16 16) u80 80),Z1183,Z1183⟩,⟨(R u44 Z2197 44),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3488⟩,⟨⟨(R u65 Z447 65),(R (R Z5501 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1416,Z6484,Z1416,Z1416⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7811,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3799⟩,⟨⟨Z567,(R (R Z5772 u62 62) u126 126),Z567,Z567⟩,⟨(R Z1630 u16 16),Z6680,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2604 113),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4960,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),Z6160,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1940,(R (R Z7196 u16 16) u80 80),Z1940,Z1940⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z275 72),(R (R Z5185 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u84 Z1232 84),Z6352,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u44 Z2247 44),(R (R Z7458 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3540⟩,⟨⟨Z491,(R (R Z5549 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1488 93),Z6536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2505 49),Z3880⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5976,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6778,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2713 113),(R (R Z4415 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4997,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z6216,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2028 103),(R Z7344 u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3320⟩,⟨⟨(R u72 Z332 72),(R (R Z5275 u62 62) u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,Z6398,Z1309,Z1309⟩,⟨(R u109 Z2317 109),Z7530,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3619⟩,⟨⟨Z510,Z5611,Z510,Z510⟩,⟨(R u29 Z1505 29),Z6578,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z4083⟩,⟨⟨Z722,Z6018,Z722,Z722⟩,⟨(R u103 Z1796 103),Z6842,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2835 u120 120) u127 127),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4615 u62 62) u102 102) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,Z6082,Z883,Z883⟩,⟨(R u44 Z1832 44),(R (R Z6936 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5071 u62 62) u126 126),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1146,Z6278,Z1146,Z1146⟩,⟨(R u44 Z2152 44),(R (R Z7419 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3427⟩,⟨⟨(R u72 Z398 72),(R (R Z5452 u62 62) u126 126),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1380,Z6454,Z1380,Z1380⟩,⟨(R u109 Z2362 109),Z7740,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3739⟩,⟨⟨Z554,(R (R Z5715 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1580 93),Z6620,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2576 49),Z4227⟩⟩,⟨⟨⟨Z35,(R (R Z4919 u62 62) u126 126),Z35,Z35⟩,⟨(R Z959 u20 20),Z6130,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1863,Z7106,Z1863,Z1863⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z221 65),(R Z5139 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1197,(R (R Z6316 u16 16) u80 80),Z1197,Z1197⟩,⟨Z2215,(R (R (R Z7443 u16 16) u80 80) u92 92),Z2215,Z2215⟩,Z3495⟩,⟨⟨Z465,Z5522,Z465,Z465⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6498 u92 92),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R Z2459 u16 16),Z3829⟩,⟨⟨(R u44 Z574 44),(R (R (R Z5805 u62 62) u102 102) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6694,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2614 113),(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4968,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),Z6178,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1948,Z7249,Z1948,Z1948⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R u72 Z285 72),Z5225,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z6362,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u44 Z2255 44),(R (R Z7463 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3581⟩,⟨⟨Z497,(R (R Z5570 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1492 93),Z6548,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2509 113),Z3884⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5988 u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,(R (R Z6787 u16 16) u80 80),Z1736,Z1736⟩,(R u56 Z2738 56),Z4430⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5005,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z6228,Z1107,Z1107⟩,⟨(R u56 Z2042 56),Z7361,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3333⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5301 u62 62) u126 126),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1327,Z6410,Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z7592,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3639⟩,⟨⟨Z519,(R (R (R Z5623 u62 62) u102 102) u126 126),Z519,Z519⟩,⟨(R u93 Z1528 93),Z6586,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2528 49),Z4099⟩,⟨⟨(R Z747 u16 16),Z6030,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1809 103),Z6850,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u56 Z2846 56),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4666 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z920 84),Z6092,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1836 44),(R Z6948 u92 92),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u84 Z175 84),Z5091,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1155,Z6292,Z1155,Z1155⟩,⟨Z2182,(R (R Z7425 u16 16) u80 80),Z2182,Z2182⟩,Z3455⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z5462 u62 62) u126 126),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1406,Z6462,Z1406,Z1406⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7754,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3759⟩,⟨⟨Z558,Z5732,Z558,Z558⟩,⟨(R u93 Z1591 93),Z6658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2586 49),Z4314⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4926,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z970 84),Z6140,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1869 u108 108),Z7149,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z247,(R Z5148 u102 102),Z247,Z247⟩,⟨Z1201,(R (R Z6330 u16 16) u80 80),Z1201,Z1201⟩,⟨(R Z2237 u108 108),(R (R Z7448 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3501⟩,⟨⟨Z475,(R (R Z5530 u62 62) u126 126),Z475,Z475⟩,⟨(R u29 Z1473 29),(R Z6512 u92 92),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2484 u80 80) u108 108),Z3850⟩,⟨⟨(R u44 Z581 44),(R (R Z5855 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6730,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,Z2626,Z4378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4973,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z6188,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u103 Z2012 103),(R (R Z7303 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z300,(R (R Z5245 u62 62) u126 126),Z300,Z300⟩,⟨(R u29 Z1255 29),Z6378,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3591⟩,⟨⟨Z501,Z5588,Z501,Z501⟩,⟨(R u93 Z1496 93),Z6556,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2514 113),Z4055⟩,⟨⟨(R Z694 u16 16),Z5996,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1761 u102 102),Z6809,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2783 u102 102) u120 120),(R (R Z4462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5014,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,Z6240,Z1116,Z1116⟩,⟨(R u103 (R u72 Z2063 72) 103),Z7396,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,Z3351⟩,⟨⟨Z343,Z5424,Z343,Z343⟩,⟨(R Z1354 u92 92),Z6418,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),Z7631,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3647⟩,⟨⟨Z536,Z5656,Z536,Z536⟩,⟨(R u93 Z1534 93),Z6594,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2532 49),Z4130⟩,⟨⟨(R Z772 u80 80),(R (R Z6042 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u44 Z1820 44),Z6858,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2853 56),(R (R Z4546 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4687 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z924 84),(R (R Z6110 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1847,Z7035,Z1847,Z1847⟩,(R u124 Z2988 124)⟩,⟨⟨(R u84 Z181 84),(R Z5106 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1170,(R (R Z6300 u16 16) u80 80),Z1170,Z1170⟩,⟨(R Z2186 u108 108),(R (R Z7432 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3462⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5479 u62 62) u102 102) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1410 u92 92),Z6474,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7771,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3767⟩,⟨⟨Z562,(R (R Z5741 u62 62) u126 126),Z562,Z562⟩,⟨Z1624,Z6666,Z1624,Z1624⟩,(R u49 Z2590 49),Z4326⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z6152,Z980,Z980⟩,⟨Z1928,(R (R Z7190 u16 16) u80 80),Z1928,Z1928⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z265,(R (R (R Z5163 u62 62) u102 102) u126 126),Z265,Z265⟩,⟨(R u56 Z1216 56),(R (R Z6340 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2241,(R (R Z7452 u16 16) u80 80),Z2241,Z2241⟩,Z3528⟩,⟨⟨Z483,Z5536,Z483,Z483⟩,⟨(R u93 Z1484 93),(R Z6524 u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2494 49),Z3861⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5968,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6766,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 (R u84 Z2669 84) 124),Z4384⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4982 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z6200,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u103 Z2024 103),Z7331,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨(R u72 Z328 72),Z5261,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1287 93),Z6390,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R (R Z7485 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3614⟩,⟨⟨Z506,Z5602,Z506,Z506⟩,⟨Z1500,Z6566,Z1500,Z1500⟩,(R u113 Z2519 113),Z4071⟩,⟨⟨(R Z718 u80 80),Z6010,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1786 u39 39),(R Z6831 u92 92),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2787,Z4471⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5040 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R Z6252 u92 92),Z1133,Z1133⟩,⟨(R u109 Z2110 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3359⟩,⟨⟨(R u72 Z380 72),(R Z5434 u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1358,Z6430,Z1358,Z1358⟩,⟨(R u45 Z2330 45),Z7686,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3675⟩,⟨⟨Z543,(R Z5673 u102 102),Z543,Z543⟩,⟨(R u29 Z1556 29),Z6600,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2552 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6054,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z6877,Z1824,Z1824⟩,(R u56 Z2859 56),Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4596 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6070,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1829 44),(R (R Z6932 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z163 u8 8),Z5060,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1143,Z6270,Z1143,Z1143⟩,⟨Z2136,(R (R Z7413 u16 16) u80 80),Z2136,Z2136⟩,Z3412⟩,⟨⟨(R u72 Z389 72),Z5447,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1369,Z6444,Z1369,Z1369⟩,⟨(R u45 Z2338 45),(R Z7706 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3729⟩,⟨⟨Z548,(R (R Z5696 u62 62) u126 126),Z548,Z548⟩,⟨(R u29 Z1567 29),Z6614,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2557 113),Z4215⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z6122,Z936,Z936⟩,⟨Z1856,(R (R Z7081 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z3028 124)⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z5125 u62 62) u126 126),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1193,(R (R Z6312 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u44 Z2198 44),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3489⟩,⟨⟨Z455,Z5515,Z455,Z455⟩,⟨Z1419,Z6488,Z1419,Z1419⟩,⟨Z2435,Z7816,Z2435,Z2435⟩,Z3803⟩,⟨⟨Z568,(R (R Z5777 u62 62) u126 126),Z568,Z568⟩,⟨(R Z1631 u16 16),Z6685,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2605 113),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4964 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1021 84),Z6164,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1943,(R (R Z7199 u16 16) u80 80),Z1943,Z1943⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z276 72),Z5211,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z6354,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u44 Z2249 44),(R (R Z7459 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3555⟩,⟨⟨Z492,(R Z5552 u102 102),Z492,Z492⟩,⟨(R u93 Z1489 93),Z6538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),Z3881⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5980,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1712,Z1712⟩,(R u113 Z2714 113),(R (R Z4416 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5000 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z6218,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2029 103),(R Z7345 u92 92),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3321⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1321,Z6402,Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z7538,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3620⟩,⟨⟨Z511,(R (R Z5615 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1506 29),Z6580,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49),(R Z4088 u102 102)⟩,⟨⟨Z724,Z6020,Z724,Z724⟩,⟨(R u103 Z1798 103),Z6843,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u56 Z2841 56),(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4616 u62 62) u102 102) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z6084,Z901,Z901⟩,⟨(R u44 Z1833 44),(R (R Z6938 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2942⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z5088,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1147,Z6280,Z1147,Z1147⟩,⟨Z2156,(R (R Z7422 u16 16) u80 80),Z2156,Z2156⟩,Z3430⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5454,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1381,Z6456,Z1381,Z1381⟩,⟨(R u45 Z2383 45),Z7742,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3741⟩,⟨⟨Z555,(R Z5718 u102 102),Z555,Z555⟩,⟨(R u93 Z1581 93),Z6624,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2577 49),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4923,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z6132,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1865 u108 108),(R Z7120 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z227 65),Z5141,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R (R Z6318 u16 16) u80 80),Z1198,Z1198⟩,⟨Z2230,(R (R Z7444 u16 16) u80 80),Z2230,Z2230⟩,Z3496⟩,⟨⟨Z466,Z5525,Z466,Z466⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6500 u92 92),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,Z2475,Z3830⟩,⟨⟨(R u44 Z575 44),(R (R (R Z5809 u62 62) u102 102) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1654 u92 92),Z6696,(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2615 113),(R (R Z4363 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4969,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),Z6180,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z2008 103),Z7251,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u72 Z287 72),(R (R Z5233 u62 62) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1241 72),Z6364,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2257 44),(R (R Z7467 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3582⟩,⟨⟨Z498,(R (R Z5575 u62 62) u126 126),Z498,Z498⟩,⟨(R u93 Z1493 93),Z6550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2510 113),Z3885⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5990,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1753,(R (R Z6792 u16 16) u80 80),Z1753,Z1753⟩,(R u56 Z2750 56),Z4431⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z6230,Z1108,Z1108⟩,⟨(R u56 Z2044 56),Z7369,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3335⟩,⟨⟨Z340,(R (R Z5305 u62 62) u126 126),Z340,Z340⟩,⟨Z1341,Z6412,Z1341,Z1341⟩,⟨(R u109 Z2322 109),Z7596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3641⟩,⟨⟨Z522,(R (R Z5636 u62 62) u126 126),Z522,Z522⟩,⟨(R u93 Z1529 93),Z6588,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2529 49),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R Z748 u16 16),Z6034,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1815,Z6851,Z1815,Z1815⟩,(R u56 Z2847 56),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4667 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z921 84),Z6094,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1837,Z6958,Z1837,Z1837⟩,(R u124 Z2976 124)⟩,⟨⟨Z176,(R Z5093 u102 102),Z176,Z176⟩,⟨Z1158,(R (R Z6294 u16 16) u80 80),Z1158,Z1158⟩,⟨(R Z2183 u108 108),(R (R Z7429 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3456⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z5464 u102 102),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1407 u92 92),Z6464,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2395 45),Z7762,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3762⟩,⟨⟨Z559,Z5733,Z559,Z559⟩,⟨(R u93 Z1593 93),Z6660,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2587 49),Z4316⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4932,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z971 84),Z6146,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1870 u108 108),Z7150,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨Z255,(R (R Z5155 u62 62) u126 126),Z255,Z255⟩,⟨Z1203,(R (R Z6332 u16 16) u80 80),Z1203,Z1203⟩,⟨(R Z2238 u108 108),(R (R Z7449 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3503⟩,⟨⟨Z476,Z5532,Z476,Z476⟩,⟨(R u29 Z1474 29),(R Z6516 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2486 u80 80) u108 108),Z3854⟩,⟨⟨(R u44 Z585 44),Z5954,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628,Z4381⟩⟩,⟨⟨⟨Z88,(R (R Z4977 u62 62) u126 126),Z88,Z88⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z6192 u92 92),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u103 Z2013 103),Z7319,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z321 u8 8),Z5253,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1278,Z6382,Z1278,Z1278⟩,⟨(R u45 Z2303 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3595⟩,⟨⟨Z502,(R (R Z5596 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1497 93),Z6558,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2515 113),Z4062⟩,⟨⟨(R Z695 u16 16),Z5998,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1762,Z6813,Z1762,Z1762⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z4463 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5019 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,Z6242,Z1117,Z1117⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R Z7399 u16 16) u80 80),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,Z3352⟩,⟨⟨(R u103 Z344 103),Z5425,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1355 u92 92),Z6420,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7641 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3649⟩,⟨⟨Z539,Z5657,Z539,Z539⟩,⟨Z1553,Z6596,Z1553,Z1553⟩,(R u113 Z2549 113),Z4136⟩,⟨⟨(R Z773 u80 80),Z6046,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1821,Z6862,Z1821,Z1821⟩,(R u56 Z2855 56),(R (R Z4547 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4688 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z925 84),Z6114,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1848,Z7067,Z1848,Z1848⟩,(R Z2997 u126 126)⟩,⟨⟨Z182,Z5108,Z182,Z182⟩,⟨Z1172,(R (R Z6302 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2187,(R (R Z7433 u16 16) u80 80),Z2187,Z2187⟩,Z3463⟩,⟨⟨(R u65 Z434 65),Z5488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z6476,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2412 109),Z7775,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3771⟩,⟨⟨Z563,(R (R Z5745 u62 62) u126 126),Z563,Z563⟩,⟨(R Z1627 u16 16),Z6668,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2591 49),Z4327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4956,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,Z6154,Z988,Z988⟩,⟨Z1934,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1934,Z1934⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z267,Z5172,Z267,Z267⟩,⟨(R u84 Z1228 84),(R (R Z6344 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u44 Z2243 44),(R (R Z7453 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3531⟩,⟨⟨Z486,(R (R Z5540 u62 62) u126 126),Z486,Z486⟩,⟨(R u93 Z1485 93),(R Z6528 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2496 49),Z3866⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5970 u16 16) u80 80),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6769,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 (R u84 Z2674 84) 124),(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4984,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z6202,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u103 Z2025 103),(R Z7332 u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3317⟩,⟨⟨(R u72 Z329 72),Z5262,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1292 93),Z6392,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩,⟨⟨Z507,(R (R Z5606 u62 62) u126 126),Z507,Z507⟩,⟨(R u29 Z1501 29),Z6568,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2521 113),Z4074⟩,⟨⟨(R Z719 u80 80),Z6012,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1787 u39 39),(R Z6834 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u63 (R u56 Z2796 56) 63),Z4474⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5042,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z6256,Z1134,Z1134⟩,⟨(R u109 Z2115 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3373⟩,⟨⟨(R u72 Z382 72),Z5436,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1359 u92 92),Z6432,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),(R Z7689 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3679⟩,⟨⟨Z544,(R (R (R Z5678 u62 62) u102 102) u126 126),Z544,Z544⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6606,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2553 113),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6058 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z6882,Z1825,Z1825⟩,(R u56 Z2862 56),(R (R Z4581 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4600 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6078,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R (R Z6934 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z5064 u102 102),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1144,Z6272,Z1144,Z1144⟩,⟨(R u44 Z2150 44),(R (R Z7415 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3417⟩,⟨⟨(R u72 Z392 72),Z5448,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1370,Z6446,Z1370,Z1370⟩,⟨(R u109 Z2356 109),(R Z7707 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3733⟩,⟨⟨Z550,(R (R Z5700 u62 62) u126 126),Z550,Z550⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6616,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2558 113),Z4216⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R Z6126 u92 92),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1857,Z7094,Z1857,Z1857⟩,(R u124 Z3029 124)⟩,⟨⟨(R u84 Z187 84),Z5131,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1195,(R (R Z6313 u16 16) u80 80),Z1195,Z1195⟩,⟨(R u44 Z2199 44),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3491⟩,⟨⟨Z459,(R (R Z5519 u62 62) u126 126),Z459,Z459⟩,⟨Z1425,(R Z6494 u92 92),Z1425,Z1425⟩,(R u44 Z2440 44),Z3823⟩,⟨⟨(R u44 Z569 44),(R (R Z5781 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1632 u16 16),Z6690,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2612 113),Z4341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4966,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1022 84),(R (R Z6174 u16 16) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1945,(R (R Z7201 u16 16) u80 80),Z1945,Z1945⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨Z281,Z5216,Z281,Z281⟩,⟨(R u72 Z1235 72),(R Z6358 u92 92),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2251 44),(R (R Z7460 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3559⟩,⟨⟨Z495,(R (R (R Z5557 u62 62) u102 102) u126 126),Z495,Z495⟩,⟨(R u93 Z1490 93),Z6540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2507 113),Z3882⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5982,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1733,(R (R Z6783 u16 16) u80 80),Z1733,Z1733⟩,(R u113 Z2719 113),Z4422⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5002,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z6220,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2030,Z7354,Z2030,Z2030⟩,Z3323⟩,⟨⟨(R u72 Z334 72),(R (R Z5296 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1322,Z6404,Z1322,Z1322⟩,⟨(R u109 Z2319 109),(R Z7567 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3633⟩,⟨⟨Z512,(R Z5618 u102 102),Z512,Z512⟩,⟨(R u29 Z1508 29),Z6582,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2526 49),Z4094⟩,⟨⟨(R Z745 u16 16),Z6024,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1800,Z6847,Z1800,Z1800⟩,(R u56 Z2844 56),(R (R Z4507 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u20 20),Z6086,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,(R (R Z6941 u16 16) u80 80),Z1834,Z1834⟩,Z2946⟩,⟨⟨(R u72 Z172 72),Z5089,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1148,Z6284,Z1148,Z1148⟩,⟨Z2170,(R (R (R Z7423 u16 16) u80 80) u92 92),Z2170,Z2170⟩,Z3451⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5457,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1383,Z6458,Z1383,Z1383⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7743,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3756⟩,⟨⟨Z556,(R Z5719 u102 102),Z556,Z556⟩,⟨(R u93 Z1582 93),Z6654,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2578 49),(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4924,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z967 84),Z6134,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1866 u108 108),(R Z7127 u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z233 65),Z5142,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,(R (R Z6326 u16 16) u80 80),Z1199,Z1199⟩,⟨Z2235,(R (R Z7445 u16 16) u80 80),Z2235,Z2235⟩,Z3498⟩,⟨⟨Z471,Z5526,Z471,Z471⟩,⟨(R u29 Z1468 29),(R Z6502 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2482 u108 108),Z3843⟩,⟨⟨Z579,(R (R Z5841 u62 62) u126 126),Z579,Z579⟩,⟨(R (R Z1655 u80 80) u92 92),Z6698,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2616 113),(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4970 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),Z6184,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z2009 103),Z7266,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3264⟩,⟨⟨Z290,Z5235,Z290,Z290⟩,⟨(R u84 (R u72 Z1244 72) 84),Z6366,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u44 Z2260 44),(R (R Z7475 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3585⟩,⟨⟨Z499,(R (R Z5579 u62 62) u126 126),Z499,Z499⟩,⟨(R u93 Z1494 93),Z6552,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2511 113),Z3886⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5992,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1759 u102 102),Z6801,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4442⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5007,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z6236 u16 16) u80 80),Z1111,Z1111⟩,⟨(R u56 Z2047 56),Z7371,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3337⟩,⟨⟨(R u103 Z341 103),Z5419,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1350,Z6414,Z1350,Z1350⟩,⟨(R u109 Z2323 109),Z7604,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3642⟩,⟨⟨Z524,(R (R Z5641 u62 62) u126 126),Z524,Z524⟩,⟨(R u93 Z1531 93),Z6590,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z750,Z6036,Z750,Z750⟩,⟨Z1818,Z6855,Z1818,Z1818⟩,(R u56 Z2850 56),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4668 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z922 84),Z6098,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1838 44),Z6970,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u72 Z178 72),Z5096,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1160,(R (R Z6296 u16 16) u80 80),Z1160,Z1160⟩,⟨(R Z2184 u108 108),(R (R Z7430 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3458⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z5471 u62 62) u126 126),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R Z1408 u92 92),Z6470,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7767,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3763⟩,⟨⟨Z560,(R (R Z5736 u62 62) u126 126),Z560,Z560⟩,⟨(R Z1604 u127 127),Z6662,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2588 49),Z4318⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4935 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z972 84),Z6148,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7171,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3089 124)⟩,⟨⟨Z256,(R Z5158 u102 102),Z256,Z256⟩,⟨(R u56 Z1205 56),(R (R Z6334 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2239 u108 108),(R (R Z7450 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3505⟩,⟨⟨Z477,(R Z5533 u102 102),Z477,Z477⟩,⟨(R u29 Z1477 29),(R Z6518 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2487 u80 80) u108 108),Z3855⟩,⟨⟨Z593,Z5960,Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6763,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2652 u20 20) u60 60),Z4382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4979,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1038 84),Z6194,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z2015 103),Z7320,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u56 Z3284 56)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5256 u62 62) u126 126),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z6386,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2305 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3596⟩,⟨⟨Z503,Z5598,Z503,Z503⟩,⟨(R u93 Z1498 93),Z6562,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2516 113),Z4065⟩,⟨⟨Z696,Z6000,Z696,Z696⟩,⟨(R Z1763 u102 102),Z6817,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2785 u102 102) u126 126),(R (R Z4464 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5023 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1119,Z6244,Z1119,Z1119⟩,⟨(R u72 Z2074 72),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3355⟩,⟨⟨(R u103 Z345 103),(R (R Z5429 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1356 u92 92),Z6426,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),(R Z7642 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3651⟩,⟨⟨Z541,(R (R Z5661 u62 62) u126 126),Z541,Z541⟩,⟨(R u29 Z1554 29),Z6597,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2550 113),Z4138⟩,⟨⟨(R Z774 u80 80),Z6050,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1822,Z6869,Z1822,Z1822⟩,(R u56 Z2856 56),(R (R Z4548 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4702 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z6116,Z926,Z926⟩,⟨Z1850,(R (R Z7070 u16 16) u80 80),Z1850,Z1850⟩,Z2999⟩,⟨⟨(R u84 Z183 84),Z5109,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1178,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1178,Z1178⟩,⟨(R Z2188 u108 108),(R (R (R Z7434 u16 16) u80 80) u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3465⟩,⟨⟨(R u65 Z440 65),(R (R Z5492 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z6478,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7782,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3793⟩,⟨⟨Z564,(R Z5754 u102 102),Z564,Z564⟩,⟨Z1628,Z6674,Z1628,Z1628⟩,(R u113 Z2602 113),Z4330⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4957 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),Z6156,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1936,(R (R Z7192 u16 16) u80 80),Z1936,Z1936⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R Z268 u8 8),(R (R Z5176 u62 62) u126 126),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1229,(R (R Z6348 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u44 Z2244 44),(R (R Z7455 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3534⟩,⟨⟨Z488,(R Z5542 u102 102),Z488,Z488⟩,⟨(R u93 Z1486 93),(R Z6530 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2497 49),Z3868⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5972 u16 16) u80 80),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6770,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2705 u61 61),(R (R Z4413 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4986,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z6204,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2026 103),Z7341,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3318⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5266 u62 62) u126 126),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1293 93),Z6394,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),Z7500,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨Z508,(R Z5608 u102 102),Z508,Z508⟩,⟨(R u29 Z1502 29),Z6570,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2522,Z4078⟩,⟨⟨(R Z720 u80 80),Z6014,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1788 u39 39),(R Z6838 u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u103 Z2829 103),Z4475⟩⟩,⟨⟨⟨Z139,(R (R Z5045 u62 62) u126 126),Z139,Z139⟩,⟨Z1139,Z6260,Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3375⟩,⟨⟨(R u72 Z383 72),(R (R Z5441 u62 62) u126 126),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1360,Z6434,Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R Z7691 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3718⟩,⟨⟨Z545,Z5687,Z545,Z545⟩,⟨(R u29 Z1564 29),Z6608,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2554 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6060 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1826 44),Z6900,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 Z2864 56),(R (R Z4582 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22662 ok22662)
