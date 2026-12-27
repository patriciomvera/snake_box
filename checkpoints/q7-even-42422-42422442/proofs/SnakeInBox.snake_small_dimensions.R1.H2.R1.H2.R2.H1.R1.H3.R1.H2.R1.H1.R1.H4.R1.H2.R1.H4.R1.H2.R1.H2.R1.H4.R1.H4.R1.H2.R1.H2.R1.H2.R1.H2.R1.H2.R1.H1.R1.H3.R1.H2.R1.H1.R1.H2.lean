import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s15938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9127460872) (lf 57349) (lf 57349)) (lf 11953832472922519257092) (lf 7986683961) (lf 11543347244)) (node (node (lf 10478164998020038606868) (lf 11140726822) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16443449493) (lf 3473729) (lf 1080949679992700956)) (node (node (lf 1044936279962468488) (lf 8560262117887677497380) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1925351) (lf 1597486) (lf 1130511268005314572)) (node (lf 4362543145) (lf 15906726091) (lf 131952334995502) (lf 138004682096688))) (node (node (node (lf 10000343173) (lf 828737103596027912) (lf 10000343173) (lf 10000343173)) (lf 57729796874311) (lf 9445872513899808129212) (lf 138550545711156)) (node (node (lf 88253503491431971867082756) (lf 129754720993336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 53332287348761) (lf 3277139) (lf 7379508371979579588652)) (node (node (lf 1062944631225090188) (lf 1099008059235991600) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7852564549) (lf 10939121688) (lf 1130531059751780372)) (node (lf 2056363) (lf 9298240007368016167084) (lf 1080969474624847936) (lf 1130522266879852612))) (node (node (node (lf 79791760605869319544422404) (lf 107761535320076) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 128106595147973) (lf 3547567) (lf 131956428636256)) (node (node (lf 22542605918217) (lf 17181491270) (lf 22542605918217) (lf 22542605918217)) (lf 1810525) (lf 3178857) (lf 1080962874132234292)) (node (node (lf 31339638579237) (lf 140750776565830) (lf 31339638579237) (lf 31339638579237)) (lf 7047274567) (lf 864776894858919964) (lf 16846340214)) (node (lf 16980123837) (lf 62129856913489) (lf 1135030262339436640) (lf 138004279394384))) (node (node (node (lf 11544002701) (lf 9076626827968315326484) (lf 11544002701) (lf 11544002701)) (lf 59928820162573) (lf 3227941) (lf 105558217064472)) (node (node (lf 57727649128457) (lf 135256305746036) (lf 57727649128457) (lf 57727649128457)) (lf 1843297) (lf 3375485) (lf 1130511267736879112)) (node (lf 9002857885867424759956) (lf 15503777959) (lf 92369916182568) (lf 1130512369261789222)) (node (lf 1441187618913452080) (lf 2007157) (lf 10469359644) (lf 1130534364192292972)))) (node (node (node (node (lf 13020446852) (lf 738665108900970504) (lf 13020446852) (lf 13020446852)) (lf 1630279) (lf 7047159865) (lf 12080021550)) (node (node (lf 120956816359564) (lf 12348489776) (lf 120956816359564) (lf 120956816359564)) (lf 1098999269854691476) (lf 3178821) (lf 774711499985092648)) (node (node (lf 1417261) (lf 1044926379994775590) (lf 1417261) (lf 1417261)) (lf 1925315) (lf 13423370312) (lf 1130533258238197772)) (node (lf 12953526441) (lf 68726792478797) (lf 900818892459933748) (lf 1130511270958104632))) (node (node (node (lf 11074117765) (lf 891787498379329544) (lf 11074117765) (lf 11074117765)) (lf 57729259986953) (lf 210014103650366) (lf 123158187999296)) (node (node (lf 99517413531813) (lf 118760409858116) (lf 99517413531813) (lf 99517413531813)) (lf 6510288921) (lf 3490135) (lf 94563771973676)) (node (node (lf 61026184060971) (lf 882806687403638840) (lf 61026184060971) (lf 61026184060971)) (lf 16443580645) (lf 10939367448) (lf 16845668388)) (node (lf 4362575917) (lf 1135039063399366828) (lf 10939449420) (lf 1130537660042870852))) (node (node (node (lf 11275411588) (lf 17181016076) (lf 11275411588) (lf 11275411588)) (lf 128106595147913) (lf 3326217) (lf 85764994203672)) (node (node (lf 57727649128487) (lf 15972810832) (lf 57727649128487) (lf 57727649128487)) (lf 8389369933) (lf 3244397) (lf 1135012667535753280)) (node (node (lf 64325255864357) (lf 8707908156658962727000) (lf 64325255864357) (lf 64325255864357)) (lf 7986798663) (lf 107212853313564) (lf 1130504672546062372)) (node (lf 12684992669) (lf 62129722695729) (lf 11543085080) (lf 138005219033168))) (node (node (node (lf 29139004497941) (lf 101166076067876) (lf 29139004497941) (lf 29139004497941)) (lf 15973564614) (lf 3309863) (lf 5771984920)) (node (node (lf 128104447402149) (lf 6789149506826970382372) (lf 128104447402149) (lf 128104447402149)) (lf 1585320401457348688) (lf 3506557) (lf 1130531058946473992)) (node (lf 12416606375) (lf 108807456308923179341512744) (lf 810742501865848876) (lf 1130533259983028262)) (node (lf 17181450428) (lf 16980549813) (lf 10469605404) (lf 1130538762775740532)))) (node (node (node (node (lf 2483101701) (lf 747672308155727880) (lf 2483101701) (lf 2483101701)) (lf 15503794375) (lf 2056435) (lf 15033172014)) (node (node (lf 303139) (lf 15570108464) (lf 303139) (lf 303139)) (lf 65426915254343) (lf 3342661) (lf 7379562412976084877352)) (node (node (lf 59926403915789) (lf 882796791798988838) (lf 59926403915789) (lf 59926403915789)) (lf 1876069) (lf 15033720928) (lf 16845537300)) (node (lf 516139) (lf 68726792233005) (lf 1080962877555081268) (lf 1130531062167699512))) (node (node (node (lf 13221798021) (lf 1071931485487497224) (lf 13221798021) (lf 13221798021)) (lf 57730333745221) (lf 141303419248833) (lf 123158724870216)) (node (node (lf 8412526037914533249156) (lf 135253084520516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 761939) (lf 3375457) (lf 105558217064494)) (node (node (lf 35737416622125) (lf 1044942872669454404) (lf 35737416622125) (lf 35737416622125)) (lf 15906676933) (lf 123151745310744) (lf 16845930564)) (node (lf 4094074909) (lf 13503521126143666995246) (lf 123158389325900) (lf 1130522267014070342))) (node (node (node (lf 13423149193) (lf 1062926485121794060) (lf 13423149193) (lf 13423149193)) (lf 128107668906121) (lf 3375389) (lf 864785690750451736)) (node (node (lf 31339370061861) (lf 127557845188696) (lf 31339370061861) (lf 31339370061861)) (lf 16980386013) (lf 3482023) (lf 1135039055815114828)) (node (lf 93091568025198314593337364) (lf 16577798375) (lf 1080953531236483100) (lf 1130531060825522212)) (node (lf 532543) (lf 141303419363565) (lf 13422362648) (lf 1130534362850115672))) (node (node (node (lf 12147925125) (lf 127554355527716) (lf 12147925125) (lf 12147925125)) (lf 12396716473473078755400) (lf 3178801) (lf 1080987063388209176)) (node (node (lf 101716168319113) (lf 9002758795676143108132) (lf 101716168319113) (lf 101716168319113)) (lf 17181712604) (lf 3408255) (lf 1130538755527983112)) (node (lf 2023591) (lf 132506789159081) (lf 94568939438124) (lf 140754334040102)) (node (lf 614467) (lf 974951) (lf 105564391079976) (lf 6051162634893771505672)))) (node (node (node (node (lf 2483200005) (lf 74772159791112) (lf 2483200005) (lf 2483200005)) (lf 48933166964805) (lf 14020088509751603462204) (lf 12080218164)) (node (node (lf 1400995) (lf 16509747248) (lf 1400995) (lf 1400995)) (lf 12618104422856315822150) (lf 3342663) (lf 1080956277062467624)) (node (node (lf 130304812884133) (lf 107757508788272) (lf 130304812884133) (lf 130304812884133)) (lf 7047258149) (lf 16912769148) (lf 1130504671472320532)) (node (lf 1548459) (lf 132507057873069) (lf 105558217089088) (lf 1130538758749208632))) (node (node (node (lf 1122313) (lf 8707836055084459556872) (lf 1122313) (lf 1122313)) (lf 48933703852041) (lf 141303352131776) (lf 16912449612)) (node (node (lf 126455112851618) (lf 127556637229126) (lf 126455112851618) (lf 126455112851618)) (lf 2056413) (lf 3514795) (lf 131948912148526)) (node (node (lf 35737416605737) (lf 140750642348100) (lf 35737416605737) (lf 35737416605737)) (lf 15369543845) (lf 774708756574732316) (lf 16846225512)) (node (lf 8389107741) (lf 1974385) (lf 138551552344140) (lf 1130537660177088582))) (node (node (node (lf 95118293049477) (lf 135249863294996) (lf 95118293049477) (lf 95118293049477)) (lf 1044953874296258696) (lf 3490077) (lf 105557411610648)) (node (node (lf 57728185999397) (lf 134156257230956) (lf 57728185999397) (lf 57728185999397)) (lf 16980353181) (lf 3424633) (lf 1130493675550572552)) (node (lf 134702591025317) (lf 16040911047) (lf 900827139132686376) (lf 1130538757407031332)) (node (lf 11806208975238779568176) (lf 140753663541484) (lf 16107044888) (lf 1130534363923857512))) (node (node (node (lf 48932092846089) (lf 17181212708) (lf 48932092846089) (lf 48932092846089)) (lf 14564352149) (lf 3473723) (lf 85767007617052)) (node (node (lf 828755251310133384) (lf 1098968476816900132) (lf 828755251310133384) (lf 828755251310133384)) (lf 1925349) (lf 13087506460) (lf 1130493675819008012)) (node (lf 4362543157) (lf 1080992019110232232) (lf 98966985670702) (lf 16844980272)) (node (lf 1663171) (lf 7986913369) (lf 11543101484) (lf 9127198728))))) (node (node (node (node (node (lf 90119) (lf 127552476479496) (lf 90119) (lf 90119)) (lf 97926681079912863791333380) (lf 7852597337) (lf 11543429164)) (node (node (lf 10478164998020038606860) (lf 127554489745446) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16443285653) (lf 3506497) (lf 1134992876326453276)) (node (node (lf 1044936279962452104) (lf 8707908128071660404772) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1892547) (lf 12080930868) (lf 1130512367516958732)) (node (lf 4362543129) (lf 15906726059) (lf 138549404860462) (lf 138005084799024))) (node (node (node (lf 11074084997) (lf 882780299124572168) (lf 11074084997) (lf 11074084997)) (lf 44535120453641) (lf 9335178535360133824700) (lf 109964048269376)) (node (node (lf 88255274414894044227608610) (lf 135252279214136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 5973401673) (lf 3359063) (lf 864785691555921964)) (node (node (lf 1062952877763674252) (lf 140753326932016) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7852564517) (lf 98966985670680) (lf 1130533258775068692)) (node (lf 137451571396778) (lf 1080994218402152620) (lf 1135012670153392192) (lf 1130531062973005892))) (node (node (node (lf 9740205152083657170950) (lf 9395896332) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 110514274869385) (lf 3178761) (lf 138553498501216)) (node (node (lf 57727112241189) (lf 14496235600) (lf 57727112241189) (lf 57727112241189)) (lf 6510321741) (lf 3211625) (lf 1135006070465986612)) (node (node (lf 31339638579221) (lf 1062968266563715152) (lf 31339638579221) (lf 31339638579221)) (lf 7047274535) (lf 900827138327379996) (lf 2097403)) (node (lf 12685058221) (lf 62129856913457) (lf 1135039058432458864) (lf 138004547862608))) (node (node (node (lf 94568470126724) (lf 1153055654958497812) (lf 94568470126724) (lf 94568470126724)) (lf 59928551661581) (lf 3309861) (lf 1080969471201902616)) (node (node (lf 57728185999369) (lf 17181868148) (lf 57728185999369) (lf 57728185999369)) (lf 12986944728738600517712) (lf 3391869) (lf 1130512367248523272)) (node (lf 9002839869819446395028) (lf 1908841) (lf 107213658701864) (lf 137999850012710)) (node (lf 141300197728441) (lf 8389566579) (lf 98966515908636) (lf 1130537662727225452)))) (node (node (node (node (lf 1089541) (lf 7969732104954111623176) (lf 1089541) (lf 1089541)) (lf 12027736550504451858498) (lf 1693418338862694456) (lf 12885426222)) (node (node (lf 120958896808084) (lf 13153894448) (lf 120958896808084) (lf 120958896808084)) (lf 1098997070428668052) (lf 3195205) (lf 92364077383720)) (node (node (lf 26941055082509) (lf 1098969576328527910) (lf 26941055082509) (lf 26941055082509)) (lf 1925283) (lf 1597516) (lf 1130534357749841932)) (node (lf 106115288703145) (lf 68727060930637) (lf 98966985867316) (lf 1130512370469748792))) (node (node (node (lf 13221601413) (lf 9002902895471056437256) (lf 13221601413) (lf 13221601413)) (lf 48933703852101) (lf 141304224686305) (lf 131954281152576)) (node (node (lf 95119098552453) (lf 127556503011396) (lf 95119098552453) (lf 95119098552453)) (lf 15101272265) (lf 3391835) (lf 1080958476085723180)) (node (node (lf 61026184060967) (lf 891813886658396216) (lf 61026184060967) (lf 61026184060967)) (lf 15638241477) (lf 5771911192) (lf 16845684774)) (node (lf 4362575901) (lf 1957999) (lf 5771984963) (lf 1130538759554515012))) (node (node (node (lf 13422895236) (lf 9002749775282748817420) (lf 13422895236) (lf 13422895236)) (lf 128107668906181) (lf 3195149) (lf 864776894657298456)) (node (node (lf 31338833174537) (lf 16375513168) (lf 31338833174537) (lf 31338833174537)) (lf 6241755165) (lf 3162479) (lf 1080973869248512072)) (node (lf 64325255864341) (lf 7986798631) (lf 89620667351068) (lf 1130511269615927332)) (node (lf 16980091053) (lf 62129722499121) (lf 376856) (lf 17181925456))) (node (node (node (lf 99516339626117) (lf 107763145932836) (lf 99516339626117) (lf 99516339626117)) (lf 53331750395977) (lf 3326247) (lf 123151745384472)) (node (node (lf 101716168335497) (lf 7969741127546529169444) (lf 101716168335497) (lf 101716168335497)) (lf 141302345474265) (lf 3539325) (lf 1130533257969762312)) (node (lf 1515687) (lf 132506789404873) (lf 864785697394393132) (lf 1130534359494672422)) (node (lf 17181450424) (lf 1135041812513980596) (lf 10469687324) (lf 140754334679156)))) (node (node (node (node (lf 4630585349) (lf 747672310303211528) (lf 4630585349) (lf 4630585349)) (lf 126457260597442) (lf 2056427) (lf 16107044910)) (node (node (lf 319523) (lf 15838576688) (lf 319523) (lf 319523)) (lf 103367511432038939215151174) (lf 3162439) (lf 900812289551695912)) (node (node (lf 90671650296583557193433100) (lf 891803991053746214) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 7315726437) (lf 15033172035) (lf 1130493676355878932)) (node (lf 417835) (lf 110016824881924623630630988) (lf 1135006073083625524) (lf 1130533261190987832))) (node (node (node (lf 2617319431) (lf 1098953083654373384) (lf 2617319431) (lf 2617319431)) (lf 48933166948361) (lf 141304157569248) (lf 138551887888456)) (node (node (lf 10847144907794660253730) (lf 17181474884) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 12765570287955020955674) (lf 3408225) (lf 109956263641134)) (node (node (lf 62125695688749) (lf 1062957271447371844) (lf 62125695688749) (lf 62125695688749)) (lf 15906676901) (lf 131952334995480) (lf 16845946950)) (node (lf 8389107765) (lf 16175194347) (lf 131952334995532) (lf 1130531063107223622))) (node (node (node (lf 1155085) (lf 90169885884436) (lf 1155085) (lf 1155085)) (lf 1044953874296258756) (lf 3391773) (lf 94563100622872)) (node (node (lf 26940786647049) (lf 135254426697816) (lf 26940786647049) (lf 26940786647049)) (lf 15101304989) (lf 3252619) (lf 1130480481410842632)) (node (lf 101716973740197) (lf 15638257863) (lf 1134996726765027356) (lf 1130533259848810532)) (node (lf 516143) (lf 141303419363561) (lf 622616) (lf 1130537661385048152))) (node (node (node (lf 98966516703364) (lf 129753378816036) (lf 98966516703364) (lf 98966516703364)) (lf 1513271052884082760) (lf 3244337) (lf 1135030259721961496)) (node (node (lf 128105521160357) (lf 1153012775078117412) (lf 128105521160357) (lf 128105521160357)) (lf 843877) (lf 3441023) (lf 140754333794312)) (node (lf 135252279705766) (lf 1080992019110461640) (lf 1008900885470511148) (lf 138001057775664)) (node (lf 680003) (lf 974935) (lf 11274993704) (lf 630578717843881992)))) (node (node (node (node (lf 4630683653) (lf 1044909887320358920) (lf 4630683653) (lf 4630683653)) (lf 57729259987013) (lf 141304224719085) (lf 12080300084)) (node (node (lf 1466531) (lf 2097200) (lf 1466531) (lf 1466531)) (lf 12618104422856248672326) (lf 3178833) (lf 1134999473396219944)) (node (node (lf 130303739076749) (lf 108857020432432) (lf 130303739076749) (lf 130303739076749)) (lf 7852630117) (lf 16912449603) (lf 1130511268542185492)) (node (lf 2056381) (lf 132507057823917) (lf 105564055715904) (lf 140754334187576))) (node (node (node (lf 40134926082057) (lf 8707908112678497615880) (lf 40134926082057) (lf 40134926082057)) (lf 57729796874249) (lf 3187075) (lf 15033172054)) (node (node (lf 1384489) (lf 129755660517446) (lf 1384489) (lf 1384489)) (lf 2056403) (lf 3539297) (lf 138546787221550)) (node (node (lf 62126769446957) (lf 1044943972181082182) (lf 62126769446957) (lf 62126769446957)) (lf 1892455) (lf 85766403637276) (lf 16846258284)) (node (lf 12953559221) (lf 62129856946281) (lf 123151745466435) (lf 1130538759688732742))) (node (node (node (lf 94568470126724) (lf 17181081620) (lf 94568470126724) (lf 94568470126724)) (lf 59928551710733) (lf 3522845) (lf 5100650520)) (node (node (lf 57727112224777) (lf 135255768875116) (lf 57727112224777) (lf 57727112224777)) (lf 6510338135) (lf 3449251) (lf 1130494775062216712)) (node (lf 134702322458773) (lf 16040911015) (lf 92364077334563) (lf 137999849750566)) (node (lf 1441187619047702584) (lf 140753663525096) (lf 16912449560) (lf 1130537662458789992))) (node (node (node (lf 1261056277933662228) (lf 11140464678) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 14832836805) (lf 3350935) (lf 810733699934355484)) (node (node (lf 1044936279962468516) (lf 140748494602276) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1990885) (lf 11275624488) (lf 1130494775330652172)) (node (lf 3825639465) (lf 1080992018976014504) (lf 105564055535662) (lf 138003205521456)) (node (lf 1728707) (lf 7986913337) (lf 98967589650476) (lf 101164197019656))))) (node (node (node (node (node (lf 1335429) (lf 129751499767816) (lf 1335429) (lf 1335429)) (lf 11953940559313576148996) (lf 7852597305) (lf 123156845821996)) (node (node (lf 85837127663780156267462668) (lf 134151559610406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1098999269854691524) (lf 3522881) (lf 6641602578033813061672)) (node (node (lf 3154485291) (lf 1153055656032239652) (lf 3154485291) (lf 3154485291)) (lf 1892515) (lf 12886237248) (lf 137998105182220)) (node (lf 12953526453) (lf 1941613) (lf 864790095440904244) (lf 138005219033136))) (node (node (node (lf 13221568645) (lf 8707745983091911983112) (lf 13221568645) (lf 13221568645)) (lf 57730333745223) (lf 210014640652382) (lf 12885524544)) (node (node (lf 88255274378863047984037892) (lf 108864805060676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5973401625) (lf 3408215) (lf 900814488574951468)) (node (node (lf 1062952877763625100) (lf 1108016358136594480) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6778560549) (lf 105564055535640) (lf 1130537656821645332)) (node (lf 1548349) (lf 1135039063399415980) (lf 1135012667535679552) (lf 1130533261996294212))) (node (node (node (lf 9740205152083657170948) (lf 129751768203276) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 128107668906183) (lf 3211529) (lf 138554572243056)) (node (node (lf 31339370061863) (lf 15570108496) (lf 31339370061863) (lf 31339370061863)) (lf 8389402717) (lf 3309929) (lf 105558888251456)) (node (node (lf 64324987412501) (lf 1062977062656868432) (lf 64324987412501) (lf 64324987412501)) (lf 7449927751) (lf 89620667269148) (lf 1130494776941264932)) (node (lf 12685058205) (lf 62129856716849) (lf 10469212184) (lf 138004682096720))) (node (node (node (lf 1220629) (lf 91270471270436) (lf 1220629) (lf 1220629)) (lf 1663175) (lf 3162407) (lf 109956934729752)) (node (node (lf 101716168335525) (lf 17181884534) (lf 101716168335525) (lf 101716168335525)) (lf 12986944728738600517712) (lf 3416479) (lf 137997836746760)) (node (lf 9002857884217955877012) (lf 7584161865) (lf 1134999476013858856) (lf 1130522264866586662)) (node (lf 12953551032) (lf 8389566565) (lf 105563585773596) (lf 1130537662861443182)))) (node (node (node (node (lf 872488965) (lf 9002749773083725561864) (lf 872488965) (lf 872488965)) (lf 12027736542807803314182) (lf 1693418338057388088) (lf 13422362670)) (node (node (lf 120958896808076) (lf 13288128560) (lf 120958896808076) (lf 120958896808076)) (lf 1098999269451923604) (lf 3227973) (lf 1080956277062221864)) (node (node (lf 59926672416805) (lf 140748628820006) (lf 59926672416805) (lf 59926672416805)) (lf 1990819) (lf 704547) (lf 1130537656284774412)) (node (lf 516157) (lf 68727060930605) (lf 98966985949236) (lf 138001057972280))) (node (node (node (lf 11074183301) (lf 1044909887320621064) (lf 11074183301) (lf 11074183301)) (lf 57729796874309) (lf 141304224686273) (lf 138551351017536)) (node (node (lf 99517413499013) (lf 129755526299716) (lf 99517413499013) (lf 99517413499013)) (lf 15034163400) (lf 3440987) (lf 900818886352863278)) (node (node (lf 11142328850567662002218) (lf 891820483728162884) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 15638241445) (lf 13086933016) (lf 2056240)) (node (lf 8389140541) (lf 7584210991) (lf 13086933068) (lf 140754334285892))) (node (node (node (lf 109962438189188) (lf 76971183046668) (lf 109962438189188) (lf 109962438189188)) (lf 119310502109321) (lf 3408153) (lf 900812289282998296)) (node (node (lf 57728185999399) (lf 16509747280) (lf 57728185999399) (lf 57728185999399)) (lf 8389369885) (lf 3285391) (lf 1135017065582346312)) (node (lf 64324987297813) (lf 6912794663) (lf 85767678877724) (lf 1130512369127571492)) (node (lf 16980091037) (lf 62129454063665) (lf 12080021528) (lf 1130531064315183192))) (node (node (node (lf 10537312389) (lf 108862657576996) (lf 10537312389) (lf 10537312389)) (lf 62127843418185) (lf 3457325) (lf 138546787221528)) (node (node (lf 128105521160359) (lf 8560036937906308562980) (lf 128105521160359) (lf 128105521160359)) (lf 140752589652184) (lf 3359103) (lf 1130534357481406472)) (node (lf 16577405095) (lf 132506789404841) (lf 900814494413422636) (lf 1130537658029604902)) (node (lf 565315) (lf 2023543) (lf 123155772080156) (lf 140754334695542)))) (node (node (node (node (lf 2483134469) (lf 7969741112153366380552) (lf 2483134469) (lf 2483134469)) (lf 1646665) (lf 1711436585662906428) (lf 16912449582)) (node (node (lf 1351843) (lf 15972810800) (lf 1351843) (lf 1351843)) (lf 12617996333166656897094) (lf 3211591) (lf 9298059825442386935848)) (node (node (lf 90673421238059478307651596) (lf 8560262118987189125158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7852597349) (lf 15033983072) (lf 1130494775867523092)) (node (lf 11584834534455200006170) (lf 110016382146554406048989228) (lf 900825483422752832) (lf 1130534360702631992))) (node (node (node (lf 4764803079) (lf 140746615816200) (lf 4764803079) (lf 4764803079)) (lf 57729259970569) (lf 141304157569216) (lf 704588)) (node (node (lf 88859811084653856798556166) (lf 13288210502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1810643) (lf 3440993) (lf 1080973869248479278)) (node (node (lf 35737416622121) (lf 1071964470836330564) (lf 35737416622121) (lf 35737416622121)) (lf 16443547845) (lf 138549404860440) (lf 2056272)) (node (lf 4094009373) (lf 16175194343) (lf 131954482479180) (lf 1130533262130511942))) (node (node (node (lf 42334217805837) (lf 9932505108) (lf 42334217805837) (lf 42334217805837)) (lf 972888033719779464) (lf 3440925) (lf 94563771711512)) (node (node (lf 57727649128485) (lf 17181638744) (lf 57727649128485) (lf 57727649128485)) (lf 2072797) (lf 3375481) (lf 1130484879457419272)) (node (lf 103916265447589) (lf 15638257831) (lf 774711505823563816) (lf 1130534359360454692)) (node (lf 1581121) (lf 141303419347177) (lf 704536) (lf 1130538760896692312))) (node (node (node (lf 31337759285257) (lf 134151425392676) (lf 31337759285257) (lf 31337759285257)) (lf 12470512451469747699730) (lf 3391797) (lf 756690504405811228)) (node (node (lf 128104447385737) (lf 828752495148138532) (lf 128104447385737) (lf 128104447385737)) (lf 106994141370981130044981282) (lf 3506559) (lf 1130484879725854732)) (node (lf 1515577) (lf 1080992019110461608) (lf 1080958479508570156) (lf 138001863180336)) (node (lf 1614019) (lf 16577872102) (lf 123156577386536) (lf 90169080578056)))) (node (node (node (node (lf 4630814725) (lf 1098953083654111240) (lf 4630814725) (lf 4630814725)) (lf 40136939708425) (lf 141304224653501) (lf 123157382692916)) (node (node (lf 1351717) (lf 108863999754296) (lf 1351717) (lf 1351717)) (lf 1777753) (lf 3211601) (lf 94563100639276)) (node (node (lf 846771849111306380) (lf 129749620490288) (lf 846771849111306380) (lf 846771849111306380)) (lf 7315693637) (lf 89620666875928) (lf 1130512368053829652)) (node (lf 1466539) (lf 139104396091565) (lf 105558888177728) (lf 1130512371275055172))) (node (node (node (lf 9740205143286557491204) (lf 90169349013516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 57730333745161) (lf 3449251) (lf 16107044950)) (node (node (lf 26940786663461) (lf 130855172161606) (lf 26940786663461) (lf 26940786663461)) (lf 2056395) (lf 3162467) (lf 864790089602433076)) (node (node (lf 11216124826914795126824) (lf 1071965570347958342) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7449944167) (lf 810737553593761820) (lf 16846274670)) (node (lf 12953559213) (lf 62129856946257) (lf 123158389325910) (lf 140754334302278))) (node (node (node (lf 10470137988) (lf 8781478922788425629716) (lf 10470137988) (lf 10470137988)) (lf 59928820162629) (lf 3178789) (lf 5771739160)) (node (node (lf 31339370061833) (lf 17181802604) (lf 31339370061833) (lf 31339370061833)) (lf 794719) (lf 3187075) (lf 137997836484616)) (node (lf 6936804533563976614036) (lf 16577781959) (lf 92369916100648) (lf 1130504672680280102)) (node (lf 1441187619047702576) (lf 16577896691) (lf 92369446043676) (lf 1130538761970434152))) (node (node (node (lf 1261056277933662216) (lf 101166210285606) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 16443449541) (lf 3375425) (lf 864776895462899740)) (node (node (lf 1044928033423917192) (lf 8560118002699601379364) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1876163) (lf 11544059948) (lf 137998104920076)) (node (lf 3825639449) (lf 7449976939) (lf 109962102112302) (lf 138004279394352)) (node (lf 1613893) (lf 7986815065) (lf 105564659515436) (lf 107761266884616))))) (node (node (node (node (node (lf 1597573) (lf 135249057988616) (lf 1597573) (lf 1597573)) (lf 1026930679425286276) (lf 7852466233) (lf 138550008840236)) (node (node (lf 103914386137229) (lf 135251071254566) (lf 103914386137229) (lf 103914386137229)) (lf 990910679371776148) (lf 3547567) (lf 7379472340983537303592)) (node (node (lf 128654404575394) (lf 828753594659766310) (lf 128654404575394) (lf 128654404575394)) (lf 1990891) (lf 13087801408) (lf 1130531059214909452)) (node (lf 12416622761) (lf 68727060930667) (lf 864790088998453300) (lf 17181925424))) (node (node (node (lf 10000375941) (lf 9002893888271801679880) (lf 10000375941) (lf 10000375941)) (lf 48933166964745) (lf 210014640521278) (lf 12885606464)) (node (node (lf 88255274414891845003001860) (lf 13153992772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6510288969) (lf 3424599) (lf 8855337969871575646252)) (node (node (lf 26941189349415) (lf 140753863868464) (lf 26941189349415) (lf 26941189349415)) (lf 15906709733) (lf 105557613084696) (lf 1130538756333289492)) (node (lf 4362575925) (lf 1135037413930598572) (lf 1135017070347386952) (lf 1130534361507938372))) (node (node (node (lf 110512261111941) (lf 135249326424076) (lf 110512261111941) (lf 110512261111941)) (lf 119310502125705) (lf 3293449) (lf 774704900767711256)) (node (node (lf 26940786663433) (lf 15838576720) (lf 26940786663433) (lf 26940786663433)) (lf 6510321693) (lf 3342697) (lf 1080969471202000960)) (node (node (lf 31339638464533) (lf 1108016358136594512) (lf 31339638464533) (lf 31339638464533)) (lf 7449927719) (lf 85767007789084) (lf 137999715532836)) (node (lf 16980091061) (lf 62129722695761) (lf 11274616856) (lf 138005084799056))) (node (node (node (lf 15944596496403) (lf 11006246948) (lf 15944596496403) (lf 15944596496403)) (lf 1958087) (lf 3211559) (lf 1135017065582231576)) (node (node (lf 92919941079177) (lf 747687701318516772) (lf 92919941079177) (lf 92919941079177)) (lf 1585320401457348696) (lf 3441021) (lf 1130522262853320712)) (node (lf 9002857885867424645268) (lf 7584161833) (lf 94568939110444) (lf 1130531060959739942)) (node (lf 140750441906360) (lf 8389566517) (lf 109961632350236) (lf 1130538762373087342)))) (node (node (node (node (lf 1409359877) (lf 1153011673687425032) (lf 1409359877) (lf 1409359877)) (lf 98531217821732469624815622) (lf 2072827) (lf 704558)) (node (node (lf 990895282651824268) (lf 655408) (lf 990895282651824268) (lf 990895282651824268)) (lf 1098999269854576788) (lf 3293509) (lf 7379508369780556333096)) (node (node (lf 59926672416781) (lf 8560118003799113007142) (lf 59926672416781) (lf 59926672416781)) (lf 8929278100447367282850) (lf 704579) (lf 1130538755796418572)) (node (lf 516147) (lf 62129722466349) (lf 1008905283517022260) (lf 1130522266074546232))) (node (node (node (lf 13221666949) (lf 1062924286098538504) (lf 13221666949) (lf 13221666949)) (lf 44535120437257) (lf 141304224555201) (lf 13422395464)) (node (node (lf 8412490009117514285188) (lf 130855037943876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 778333) (lf 3318163) (lf 98961147199534)) (node (node (lf 26941189365801) (lf 9002902928456405270596) (lf 26941189365801) (lf 26941189365801)) (lf 16443613413) (lf 123156241842200) (lf 16845832248)) (node (lf 4094074925) (lf 7449927727) (lf 123156241842252) (lf 138001997496390))) (node (node (node (lf 109962438189188) (lf 1098955282677366796) (lf 109962438189188) (lf 109962438189188)) (lf 128106595131529) (lf 3424537) (lf 94561087356952)) (node (node (lf 57727112241161) (lf 2097232) (lf 57727112241161) (lf 57727112241161)) (lf 1843421) (lf 3342703) (lf 138546787303500)) (node (lf 93091568025198314593337380) (lf 16040927463) (lf 1008895937198424092) (lf 1130522264732368932)) (node (lf 4362592303) (lf 132507192107241) (lf 12885426200) (lf 1130533263338471512))) (node (node (node (lf 12147990677) (lf 11006509092) (lf 12147990677) (lf 12147990677)) (lf 62128917192781) (lf 3359023) (lf 131948912230424)) (node (node (lf 128104447402121) (lf 8781397866791225835556) (lf 128104447402121) (lf 128104447402121)) (lf 15101296856) (lf 3383707) (lf 1130537656016338952)) (node (lf 2023609) (lf 132506789388457) (lf 94568939356204) (lf 1130538757541249062)) (node (lf 581699) (lf 974963) (lf 131951865233436) (lf 76974940848136)))) (node (node (node (node (lf 4630618117) (lf 9002758780282980319240) (lf 4630618117) (lf 4630618117)) (lf 44535120453701) (lf 1711436585126035516) (lf 105565196386356)) (node (node (lf 1368227) (lf 16375513136) (lf 1368227) (lf 1368227)) (lf 12618104422856315822162) (lf 3293511) (lf 92364748718120)) (node (node (lf 130303739125925) (lf 1044936275599491120) (lf 130303739125925) (lf 130303739125925)) (lf 7047258181) (lf 16107462768) (lf 137998641790996)) (node (lf 1548467) (lf 139104396091627) (lf 105564055633984) (lf 1130537659237564472))) (node (node (node (lf 4765048839) (lf 8560262102494514708488) (lf 4765048839) (lf 4765048839)) (lf 57730333810761) (lf 141304157438144) (lf 15033172044)) (node (node (lf 10847144904496058220550) (lf 118760544075846) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1810635) (lf 3490145) (lf 1135017065582231598)) (node (node (lf 62126769446959) (lf 1098986069003206724) (lf 62126769446959) (lf 62126769446959)) (lf 16443547813) (lf 756694358065217564) (lf 16846094424)) (node (lf 8389107757) (lf 131957436268774) (lf 138549404860492) (lf 1130534361642156102))) (node (node (node (lf 9887797121270128132100) (lf 134150351650836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1044945627757707400) (lf 3473693) (lf 1080958476085461016)) (node (node (lf 31338833158153) (lf 135255500439656) (lf 31338833158153) (lf 31338833158153)) (lf 1810589) (lf 3408249) (lf 16845438984)) (node (lf 101716973625493) (lf 16577847527) (lf 810740302842593320) (lf 1130537657895387172)) (node (lf 11806208975238779568176) (lf 132507124990184) (lf 15033171992) (lf 1130533264412213352))) (node (node (node (lf 48929945329673) (lf 135250937036836) (lf 48929945329673) (lf 48929945329673)) (lf 14564352197) (lf 3359035) (lf 774704902915325980)) (node (node (lf 128105521160329) (lf 1044925280483147812) (lf 128105521160329) (lf 128105521160329)) (lf 1892581) (lf 3539327) (lf 16845471756)) (node (lf 35737953542169) (lf 1049465172316979368) (lf 1135001675037114412) (lf 138001997414448)) (node (lf 1630403) (lf 7986913385) (lf 131952670539816) (lf 91268592222216)))) (node (node (node (node (lf 9463472261) (lf 140746615554056) (lf 9463472261) (lf 9463472261)) (lf 48933703852103) (lf 9445872513900345000124) (lf 131953475846196)) (node (node (lf 29140078370853) (lf 12348686392) (lf 29140078370853) (lf 29140078370853)) (lf 6510288983) (lf 3244369) (lf 1080958476085477420)) (node (node (lf 1062952877763674276) (lf 135247849717808) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 7315693605) (lf 94568939094040) (lf 137998642053140)) (node (lf 2056371) (lf 1135039063399416036) (lf 1008911880586788928) (lf 138001863278660))) (node (node (node (lf 9740205152082650513412) (lf 9395634188) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 119310502125765) (lf 3514795) (lf 16912449622)) (node (node (lf 31338833174565) (lf 135253218738246) (lf 31338833174565) (lf 31338833174565)) (lf 137453719142602) (lf 3260771) (lf 98961818484788)) (node (node (lf 1482931) (lf 1098987168514834502) (lf 1482931) (lf 1482931)) (lf 7986815079) (lf 864780749122306076) (lf 16846323828)) (node (lf 12953559197) (lf 62129856946225) (lf 138549404860502) (lf 138003205521488))) (node (node (node (lf 11543879812) (lf 9002839851673342902292) (lf 11543879812) (lf 11543879812)) (lf 44535388872717) (lf 3195173) (lf 131948911902744)) (node (node (lf 57728186064937) (lf 135255903092846) (lf 57728186064937) (lf 57728186064937)) (lf 778327) (lf 3219847) (lf 1130504670667014152)) (node (lf 9002857885867424759972) (lf 16577781927) (lf 107213658619944) (lf 1130511269750145062)) (node (lf 1441187619047669808) (lf 16577880275) (lf 94568469331996) (lf 140754334580840))) (node (node (node (lf 237595) (lf 107763280150566) (lf 237595) (lf 237595)) (lf 14564237461) (lf 3408193) (lf 85767678951452)) (node (node (lf 8560118005452542083208) (lf 9002839860469435924516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1876131) (lf 1335342) (lf 1130504670935449612)) (node (lf 35737953443865) (lf 16040960235) (lf 123158389325870) (lf 138004547862576)) (node (lf 11953940561512800755778) (lf 7986815033) (lf 109962706092076) (lf 108860778528776))))))
set_option maxRecDepth 524288 in
private def p15938 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x285619680ae9427260c26183689423007419288ec869b00dc1a684da941f27b422e4a0d93de0da2118c0d504622832436c34f10d9283619280a512e60812505c3550171282619c80b0940f0ce40574a05804a093c02649039206137a501c01d06320da42618983014a2806084899c93ff007410249fd8686033c049446b869a00dc095846a93f7006c05a43118682088410689a109820c424cdc99b09b90a4600b825f05210656236819489370b9c15984b2852309cc24e849b12f6268414849f9827e05724fbc301073d27d61a78327079e0dd24f9c25d133d26964d2827293e30aa414f85d493df13044f6c9a1137d137600b84dc87bb0f744f249a792e207b2188c31106d123f61a8837691d306fc04543118622081a436c3d306e50ad61a882b4896f12dc47e88e9019223d2435c86d042e21aa4d2c47909191996012866485230a44101499b92e2137a4c5c4df062e006c481c4c311db25ec10246658656081a272c29f0552199226fc31706d1137612f899e88d711ac4df44d38662081a266c3cd0796240a25fc43103d50226169808888d71264235809289730f4c1bc44b7896e23dc06288ec896f033406f88e6895f0d6c05c44ab859e0bc2250c3610425127e1a9821286970d2c4d344878686137223bc31308ed0c1e1ab8306884b0dfc4d240918122262a100c40f133507fe16f8424810301fc04040a38122028a050c0910141029e04880a6810701fc041408580fe02120f6c1ed03fd02d60f682008127024c05a40b3812602ca22dc48708b511ee25c84b6889311ec2244497895e125a159c4e5056509d6266827488f3134c24f444b89be112a17ac4bf05e90ace25582b284eb128413a419588f206524f5c2d305dd274e01b89d293b7089c4ed49bf806e26fa0b3c0d902cd041e04c81068173025c05c40b1812a02c2057c095015d107e207841e8847103c211495583722552103c1f5040d26160fa8984833306740b9412580120c0c05c41218242066409244dd819213724f4c247139307dc4e449e7866227424dcc097137111ae23d846a88ef037c23b416982d2068a4f2c35707e91376049812b078613724f1c025049a013a4e5c3411395264616e899083af25740eb4307860e0fd2102c1ed040902de04980b689270d0424949e1868208324e7c00f00ee010226dc093139d12b60f683170409129e15984a709b612b2277c317067a0f0c1b444c78892131c1b444cf898e112223bc3c906d1084e0fb821288cb119409e40218042013a238c3b108d611ec26742f389de11dc0ca42b587ba0fd2148c2f304190a3e01b829113a50a2e14582b5051d083e01b820e85230a44235446588e211924efc34d006e272a4eac35501de0116127804493a307d40158206841f083c4e889d486930d24020439586fa0e524eec35303ee091410949d193a2125a4edc035041d27661a98241008b0cac1bb40438086000402249d7869a26d24d7c1ed13ad122e4d7848a93af004c10249d581260d2c05b49d381260d3405b434988920a4623d8499137d083e0f783490522083a4e5c9cb08d527462578468860f0c1c1db49cf825602d24e6c1ed064208124e5c47b09320832223c4af088d27261ae8212933b007c02f48e386520dda0b3c0911339058e0b3819702c5216e4718879029a216a268c2cf07530aac17743a587520be41d2446d89a211b24e3c2d70111131e23d84c6887710ec26049c585ae02324e1c40f086d0ade15b826893830b3c17749b5806a26d20c5c18b00e5124e221843b8876124c10649bf869a08360f7820c937b025c1ad830e9377254422149a78446269a4dcc0eb06b602e24dbc03f08bf117c4d7c4df088911ce269847289bb0da405a8951098111c626e8470934f269c4d7803e936b07bc10689b3807e26c624989af89ba110a4d6c7c713570fdc3e449a98476088437147258f2e051c39243df861e10441ef82be934f024c23280b6934b0cbc1e8841b073d268e1a7837483b3073c0ec44d989ce102c21ec43d09b1080e0f68202841707bc10549a189ba124a438c9a11346220c05e88709347035406488649343219c44880c310f5029604880a4933f07b418b822d040526760a383190032029a4cdc3e9083d26260e78988884b0fcc2124999836e0e4420b499785d207744cac4b70972120a4c9c09500460cdc0ac80f101612646174898f8852263627684b0889f136c227498b863202924c4c1ad03b9132e26e84ca930f260c2614985867200c4103448f895e123a4c1c4df08bd260619983a292ff0b4c21f406d80da00224bec1c103d1132626984c88843103c210497b89be122a251c4ef094525e622984b292ef138c25944a9897212a24bac43d094d25ce24784af08c525b616c896c92e3122c26f84c292df04dc306496d839a02324b5c3e7036610521bdc35106e50de61bc82f706f525a60f084e892cf13b4270496589c625860d8896092c7026404d81a292c30b341f3841492bf255c0ed495d88fe114e272845288eb139423a495b83f207ec15f495980fe0b34040495789c611fa4aac2cd0829254e22e895189ba1192242c4f703b211062208484897b10ec25e82f488df13bc23744e389ca138a276c4ef09d9062e0c5894f837607924a6c1c3023d252e0ee845989da13bc23e443f839202320f0c43f08b1077e0f0818d03bd) (q (ReplayFast.packedGroup 6 0x292527c0230091050613382528227293c206408580fe0504089808495eb0e0c0834af3835a105a365c25d0d952bc619180a487bf0d741ef4aef839a07a2576c1cb0345115e0d88456959b0dbc5664aeb86660e7a574c38502412b6e0e88ada95cf0b345714ae5815603f216ac2d5084125961ce842d12c92b8e0bb881b14a92b8604a809701f52a2617b83b694cf06f45334a77837a07a220cc2cd0831064e0e8819294df11f42768a5a832b0d4c1874113828e050c0ca8112828306bc0a04a2994de2adc54441e78312079a4b2c2d514ed11b6514845488af259423f819382f2076a0a0c45108ae0bcc23681930282044a56fc3ab03fd2b7622d84eb12d5106620c8960941300c450448dd86520faa20cc4e903c229521d2c2cd03721064552411583520452158c3a511b90a5e158829695b713dc214448189022972569c4a905252b164ad800894bb06a40ee4a29889e01ea2d8c5af0b6200224abc13f034524360e881dc9213255c4aa48fb84ba28a2096c1d3075a04b247bc4ed1589239e06c89088833116c20c481f85760ae4143481b92ba076a404c80911ee297440d48099012033c06d88e69023207c48680c111f5054e0e1815315a5202640480c310212b661ad83b695af10b410049598372256256ac21b10511066275841895a7045c0d14ad1803e0122567c0e30dbe037c37440e38dba1dcc071877c959b0db41874acb8ee61d6c06586dc90cb007c02547f58fea035c06588648feb1fdc05f87f49593074c52d4ac7803e0472562c2df14c52b0e1648261082d2a060d68414890312045404ac185aa071c1f48422956710dc44d44f7956613da55fc96915492af6166841695770b340dc808112d2255255cca81156f11b422b408d81160234013805e956b132423049d783f2275a16bc153034501b616b806c956711040ed4a7580ca0f84145406f838a01ba0cbc1c30152065c0b243b5871629d21d9c3b3076a0c3a558c1c501152a661a18a98952b00cc54a4a93844e2a4a4d9c227136508c600e8230943f0d0450f499b845a266a531c1d314c529560d88a54814300640504a3781aa28da01ec223007928ee06d8a3a89cb0a9c272427583e609d2557c1b515112a960dc8aa4945300745144a9f86ae2a7a037c2d700dd281e0188a0695070b645414665849e1992556c2c304de0ba2544c2cb1511075e16581d715112aae16581db12ba2a22554c2c703620aa41738979150d29ee0468a8500bd01b6036808a94b306e4166845309c6020452c895483bf0b7c0e883f314f6077a553c2dd05cd263616d82c705cd077e0c181de92fb10b44be419d85ce26342134197833a065c054811e954b0b3404149fd806627f2551c333023202ba476c01d11d925ce192801d040625cc0524a1b864a286a550c033090d12b64bd84ac953f0dfc1e883b6805300a454f449d864e127254fc333023602ba54ec48b139d0916079824492a7254c05249b7936e029254dc0c1007d2a6618980cf06d1290e16681b9082d12062368480944f133c23b4a1d8446289a232c12b08ca136a4f7c01d064a28744b9820293af07dc134400384be000a24ec3d506e9112e31785e700aa17fa148c9ef148509ce0a4868480af031c4eb4003842e005c1398291093a000c225805687470d144da4301864e0e8c180837293b7254c26d49b3806a26cc4ed4a3b806a28ea481c31712052a5e01b8486947b035451e4a93806a035c5494a9581962a4e03c804095230c041d34a238656092c5114a8f866e0a32263c03507920c4c07082290682131a546c203091600fa545c4cf007d284e06a8a130121080616a81c704012a2602a8082950f0b1c52a4a8592da009c53e493185ba01fc16382b2905b24c4416821d12752a0e0e6841e93330b644cc4a7d85b229f2540c1a90262041408a4a7f87da05ca53ec1cd01150e6e168839a94f711642134a79858a25aa53bc1c1084129660328a5894eb0b2420b4a7385a210bc17844d987e613644aa4a718816293c2134a6f820a04cc08a4999839a10820c7c2c91331053e0c7814e82a3063c0a8439b88560bc21ccc39b07320c3a536c1d114b70b7c52d4a6b87e629a60e8842694cf06240f24a578396295a532c0a902b9298e1d6842894c304fc0b04a5f92ae105a52bc2d114ad2976060890894af10ac52b4a5b87e6109a52cc3e102c1295e1ce842094ab01a40404a5389c625aa037c06f011529464b38414949f10f427948e980ca0b4c47444e7887a139a254c4a909e929360c2894e94970b4c0464a1d864a2872524c023015d291e124849e943701d450d845f008529161a18033016d290e1a18319079a0da2520c00f148102860a380a0814f117c0534a2d805a28b24ffc32513fd29061198204947f00b419b815b016128f618c8a1c944b289401f4a3b868208a40088319098d28e60098040946f0c6419e83c314262872263c4c7007d28d619280a50212017a519c323143928c60748a0a94430cac5104a2f84ca0afa26dc34709b528b6079832d02af055c0584a2b86520dca514c3250405289e1a2800d1369024e4dd8092848b0d4c1228376944b23b42224a2386aa0dda510c241040d26c61b080b8807b0d1401a800d041a26c401e4a1f879a08841b44a1d802a042c0524a1b8036051c0534a1984a2008c07a804e942f0cb4124835306ed) (ReplayFast.packedGroup 6 0x2c6259bc1f5012a0ce415c8413057a0f7c3b78b4707ee1db24e5c9cb0e552a7e3b18b470eda0c541148035143e1314223803f001e09fc38a49cb81662a7c4e58b3f168e1bbc1fb816f0de12c964d486e496330d741fa49cb967e2d1458c82290066272a58ccb4512a213042348447167e0d0c54f80bb0822103c58c8b25168226ae599833903ea104c15e82b9012a26ac18a87b90fa60f7c1fe87e8964b2d1c59249af862e26ba58ccb4512a213042348447167e0d0c54f80bb012a2d1c5a781f506722ccc4d5803306260c545a487830f721f8c11d8b19047e279c38649ab935608ec1b483cd166d26ae20982bd05721ebc3e383df13552d3e54f8b47168a25442608469088e2cfc05d8b25964a2d3c11d82350f3d2d3e1a18369169e1dd41e6879e969f00cc009803e935f08d44d74b4d8ef2136c5a5c7c504ce1eba5a4c3150f8d2be658d8af908892d1e208840f1681133e1b484cf16352d1659f80bb14892d060ac8af6967f2a7c0798738967b11ac3ec4b35877e1192594cb3306b21f6408480330efa11941e287c0953f2a7c39c819f16522cd259cc22f0f5d2cd60cf817308220fd2594c35102e50656209841103ee065254fc0b306c6040251cc413057a0ae43d5879d03ee0f7a4f4c00d001e1bd21ddcb33067207d420982bd057202541ef835907fe1f9c1dd88da8f2f0fdc59e827d0f2d1e6e38d879a939b08d451c471b8336103c0f2843482830a0438d40f18f920ffc3c640b38166085407880e7033e050418dc9c902e50506059831b02811eb63d68221045a1e723d6c7af04361e7a3c7cb290f1d0c6e399821504362614398414181ea1ce2059c0f502820c6c05987b28637050407a8b3501ce27b43b340b381ea039c0a0877d01762cd44a8876704ce1f641a3812b0165050605d80e701e22cd459c87ad098625ec0a08343139a2a7a0a0c0bb166a25440a080b70282039c59a89a1063608343b0431b81ce03c43ae80bb166a2ce43d684c312f60c6c59749cd833e039c0788173063707dc20982bd057202541ae83df16660ccc19b875f0ec61da418d876c828302ec07a80e701e22cd459c87ad098625ec4a88413057a0ae404a8001167e2d040fb835d13d227241ef8b33066e05043af89cd0ed90506059812b02821cf25a0c0e716812d0e1ff87ba96831ccc01b872a967f067c07380f102e52cf61ff83fd0f1d2ce64a88b390eb52cee3b983ff0f092ce63b983ff0f0a10243bd89e913a61dda59ac0f101ea122459a877d0ee610143c184090ef609f43ba8317040a0a0400d8716966f0f043bb83590f012cd626080f101ce03d405d87ad0e712cce2098411012a07d419c830e86370c6c12e81ec96570f7c0b947ad88260af415c80950f5a07dc598833907be2caa598cb310eba1e241a184df079a1e32598c1f708260af420882b9012a2cc41ef830f06b22ccc1ff87aa966713bc1ff87e696630ccc19b8b31068610143b64b3188ee1ec620287e28f5b1ec45988a9f0f5a1e2c3c48317143e1e3254fc34106861d823d6c41308ee2ccc1ab83b70772137c3d28a9f0f592cce1ff87ab0f760c5c50f87c89663104c208809503ea0ce4187835716552cbe1ff876e96572cac596c40907fa1e62595cb2b0f1e1e6413e83f70f2d2cae2028b27964e2ca61ff87d4964f09f41ff87e88f632c9c3c587b709de1014204879d0f7209f43d84b27964e1e5420287e516521e9c13e84090fa12ca618b8a1f0f892c9e1a083c309de0da418a8b2708d61d7a593c46b0eba1db4204827d0ec92c9618b83150f512a060e08a80964703ac0264b21821a02921fdc1d1058a0fea4c8c3ad1321117e08680d308bd2c7e1e28464963b25444e94b19801a2c6254dc01115352c6e0198b19818e00fa58bc0f500512c56434887d01821fea589c2cf050927160df89c4950310bc20f43fb835a2a9c0ce84b30976138c2208a8107f6076a588c2db053e0b9a14cc3f3053115660e9819c81b7036c2ac4a9380222a4a543c1b1150d2c3e008886e946b007451a434b806e0d2a0ebc1b503ad206e0d5881a931f0b744c782e6824b025c092481b9036020a586c27d02c125a64b4818e960b202c1bb4acf86c20c3a4e1c2dd14d1265e16e81d1132d210e131884290130254582442385b2108a0aac80902aa1df436e80cf0eb5253e0e8899081c72b3c0714397857a09a2083c397129e0b8421b89c3038e2b04584810696170b1c16185e891231fe444880cf10f50e5e17083971612061421b4397830a0b8421b89c3038e2b04083c397020e255a555c1b515552c261ce8ac084d7142c1358508959f2b3c06e80e10f212c1e16e82e8960b026408f490d835a2432581c333074d2c060d481d102620772428c10d0216214253dc2d914f50ca6194832d02bd2bfe0da813903ad067616e819c901702544054a9189fe04c427e4a4985fe0c2c1d3491586662922480c2f7152123ae16282c705861a0a41bc2c5058618e240ac32b0509202e04b80f885af008c026415582aa0b5a06dc8371016030c06d88149017202c06788ea906f240441b80c112292bf619e836895f702fc4334af992f626ba52ec2c515012576557895d14b912160e8848514b528a602a838f14510a5e14b896a95d313c45314abd8372114c2718aa5157a014c574496794c6259c1da4af7866e0faa22fc04108be))) (q (q (ReplayFast.packedGroup 6 0x1ba401483330e0e056c187877d04be1d9c1ac87d902561acc3458247018a1e445a38284889311242b1873d012a104420981f706b20c3c19b802301662c3434bc247009d158e22481f70826104404a86e90dda0d6418783370abf1bbc2adc3f7167e1bc2224c4bd0dba03c425e86e104ba0ef41d58385016611241eb86b8897b02cc527449180061cca245c12b13f9112609589b10db50fbe2458b1a87db031c019809316350f763f183f7167e236a1b5c9cd147103c600187af0f361f041b580030f5e1e6c3e081f708260af415c8095066e0f7c5a380f0870f104c2078b0286d71f1c091c3f7016b2cfc3e44003800602cc2098411012a02d41b5832d069e0c3c0038a15070e268c0d0819b07a6048c257877115a21bca1c3c413081e0f3c1cf436b816a000c059836b0efa12bc3b380c7149e1ba21b5c0b5000602cc257836b0eb6038452786da86d7000c05980cf0192293c36e42058826103c57540b584120e5a001c0030e6102be1a7839680830f4c1cb400383de0b5c05984130822103c04a80b50036000c18e80af065a010412e86930d36157c2ad8203061e122419d834f06a20dac34c83bd070e1f9c1f784bc808302bc001831d016a006c03282d701660f7440f8205168e12443c6844900821b940118251009d010601a804087bb019454540af816a019415c82bb151e02ba190c9f312e21c82057c003063a02d400d82d70166104c20880af06421f0412e855f04061a6424483bd12a21f644de8726864302bc00180b3064209741e3869886430d0400180b505ae1de41e4898a815f02d416b83b906420ee4001831d016a006c10482d70166104404a87c104ba1a4c2af820304ae123401184c9015e04241ca83b30fb1000e05a82d70826103c00187c306660e7c1dc87cb0f820c861a0898a800702d403282d705720aec1468337168e0c845a38337041202cc20982bd0822067c00183ed07e6158c3cc8172856b26f41cb4003866e0b5c0598413081e0f74014839f074e0ee408482b500061c3a15ac411056a2d141fa877d0ece0d5c59e43dd8fae0ad446d43218826103c1a0898b07720f041cf87930fc20ffc1ee88da816b0b5c05982b9081e0aec38f8a3f050a1cd4386801704be1a4c2af80b5055612244bd869712a2130c1f987df0fda0c843ed83411336287c1dc84330f0d1fb62098411081e0254196830f06a20dac1cf88da8fbf0b5c39087ed0fb71f745a2872793a61d9a386c73501661c7c51f82bb05720a1416b8411081e1c9c190870d070a097434981ed055625ec34b84c307e61c843ef87dd086627941eb472186820f1c26f470d816628fc393832105ae1c340ab83330fae1dfc5678a1e8e1b02cc51f870d0e4e1f6c01487210dfd1f6e3c984050fad1c3605987e300521c32190c31706421f6a393c0b3147e1fb450c8727144a00a419087e2944b0b5c059872700521bac01a801314491fb619682d70166104c208840f012a0974349855f05560c3c34b835106d60fcc21987ec959f130c260897b13422b3a3e5c3d50f95269e23587e08e4f0cb416b8413081e1b4c3848013073e0f3c1d1870a8e431014383471f8e3e2c6405982b905760a3419b8727168e1c844d38718963302cc12e825f0e4600a437a47278d2e0ad41f98726934f104c2078341134e1bd44cd83b9078e0e7c39149a7862e0b5c05980290e461c5c12e89a708ed2c3615c82bb05092bde01a800f008301d40204acf840a00044f04a8b85720aec1464157805a055a4e5c3f90f051ec60598a3f103d1dc63b880c70f0d0b5e10a87b1130a0b5c4e58223043a1e7a4e5c6e5042e1b8216bc7b1042a261416b86e316721e724d4c9a90dca08a43d747b180460854059804e8f2f1ecc3d182170f810b5e10a879705ae272a346c12b0d191e5e3d8879b0f2e1e8c3d5c79b012a0ce40ad87670166281c3be80c716511e5e3d8823b0f562a2c1ff83f70f2e2d1c3e34a8b83ee025415c8413057a0ce41ef87c88f5710444e68b190f5527361ff83f70f122d1c3d447e583ee104c15e82b9012a1e9c19c83df04fa1f9c1fb87e4939702543d886e1067207dc15c8413057a0f7c378879b0dd21b9411b86e704fa26be1fb86ee85af02cc16b47b18f4208b411a821501660b5c37247a18e721e6e04a832d032902ce05989cb01ca03a404a815b066e1ce439f84050e5d1b561af878b16861eca059c0b30e6510ee00989f282b7104c20881f7159d05063d8879281670504059879b0dc210ec4e580e90dd20d0407286df0176104420784050dde1bcc57b815b0e361b541dc898a8f37272c1048413057a10440fa83390f3326f4134443b939603a405981410dd20824592417184fe2c320a0c141139603a439c414193960504599835f02e210142048b26841b0f341e0878082e3272c0a08b3306be03943cb8798828308a41a080351396039405d81410f1205c43cd84de82e3004c54541418876272c0a0817107fe2d143f44171806a272c05d820d02b605c44e68445093325ec4d7417180ea05c41ff8726841b10442078af6828310ec3d4820d00f201d40a087a0841b08a41a080350176083424c8449008510ee4e580e5087610143c4443b8176272c0728229068200d421d8b48968b10445a24b498682137c202879b87721e6a5a2c35f07e92d065a3876d167e0fdc3b74b3f8822) (ReplayFast.packedGroup 6 0x28240cd819f02e100f60068003166602cc5048159007a0d7c4d68003166600f41aa8738807b00340018b33007a0a243e0403d807a003405980030f9228240ac83f70f8d00f60598003141205640018b3306ae0d441ae800d05ae1de43d787c70ec61f043e28315152d0036001800d007a09344c2403d80062ccc01e835d04b102be0dc895f148500f601e80af165a00f43c780af801a000c19c80b305720aec057403d801a000c059833905720aec078824d007a02be4c98202807b003400180f1049e1df412687cd0f421ecc599833903ea0b5c20984110f2200f415a8766807b0314107846b0fba0d5c3ec400d80060ce4059803d001a055c05781410f56000c599833b05ae1ecc38e834f06aa003c3bb87b70ac61d820a0c0af0166000c19c800d02ae28240ac803d05ae05043dc871d062a003c3bb80cf02d61d820a0c09500060ce40ad800d166e000c5998359041a02cc50480af012a0ce40ad836302aa07d415c8413057a0f7c0068159007a050419d8a07021207f416b803306b600fc22384c513560da418a87e508ca1e0a057c0b3000628240068159007a1b8c377879b0ab61ba2006c03d00060ce40fa8413057a0ae40cf8095001a1b8c0ad8b2a801b00f40018b33001a0d541b086d4801b00f40598003140e0424599800d0f561ecc3bb878b0ec20d3c06e8033163e1eda006c03d0282000c599833b05ae02cc1b180e3015e00a411f87030eee1e2c3b0800d07da0ffc09587bb06ae1eda11fc36300062ccc19d80b3140e042419c81f505ae104c15e82b9012a0f7c1ac820d047e0c4c3b987950ac61d72189cb2f00660ffc3c284650fcd02be0598003140e042459987b50efe1e4c3b48359077600cc23287e0807b0824209800303ea104419c82b50282000c59980b3062602bc199877f0efa00a41a786fd0f0200f450e8acb145a1c5c03b836b0ef50cce16b800316660c4c0578141067602cc199834f06ae1f5c3b38029018e08fc4da43338282000c059834b0ece1da43b583330052037437d875d007a28b438a80770eca0dae1258984869705040018b3301660b5c063846b0fc21f64014835106d61f9c006834a815f082405786e886270b5c18983870dba1b6c37680c908d50e1e1b18003028202cc50482d7006a05541998387007e00341b58029134e1dfa1c3cb1d08850dae37e846b0e150cce0a080b30ed21dac0148a1d0df50c4e1b1814100062ccc0598a0906ae0c4c0aa83330ed21d6c3b78029047e26cc3b28a9f07fe1d72199c00316660d5c0a0835b0e5a00d416b833316350d6e1b18003067202cc007823f0052236c39183ff02ae1e4a199c2d7092508fe0018339016600344f48157047d0c4e0018b3306ae02cc50486f107fe1b7c0ac89ae8283000c599833b06720b5c05982bd012a0e140a08333097a1ba436e83c706260dac371826906b61b6c0648a0c86d71b74374815b06b21b6c1eb86ed01921a3219bc24313090cce0018b3305131e6c057425986ae0e5a11fc707040b1c3c1ff86fe8283050401c8003166608143d580af04b203c2108c033018e2cd2102c0f106c6050401c80031666084412c420382ae0a220a0c205078e000c59980b3141203c4125814106b6055410185f6840b000c599814106b603c411f824b05ae1ecc3be8767018e0a3a0aac0390342038c07081548407000c0a0833903ea104404a83b28283000c078823f072d03c64c280038922000c05989b08007000c248879b07fa03c416b81410626080c3ba875f0066121c13387a6840703c400182d707fa12443cd8141078e10ec4bd84c315321d6c0708b41166105063d1877d0ece004c18e825d07de080a001c4910f360ff407882d700061e943eb8013062e05043b4877f019f033c1a183cd099d050600180950822104c24881f7040a1f841ac830f066e1f8c3cd87d707ee236c0b68140840b000c24880b3040a26c43b4420580061e94248879b0fae0c5c1fe82d70066121c3bf400387ba12443cd81f707fa03c416b80b3082202540148333040a0e1c1cc815b06b2000c12f87070e161bf437d83171541000e04a849106661e6c001836b0f450f7624880b3012a0f743d286970666056c3ba84490ebe04ac34543dd89221e6c0fb83fd05ae104404a801307ba1f5c1998205070e0e640ad877d06760d643b387d90ac704ac1f643dd87fa004c24880f105ae0c5c4cf848912f62544261844907ba081434d83b915f90f7622483fd07ba29143b443dd892202540ad833707b9112622484910f360ff404a877d0efe033c199815b0eb51126248879b03ee0ff4208809501c2031c3eb8767040a0e1c1b0839887fb03c4001809507fa0cb43cd879d0892158c3da825d072e104c208834f061e16d41e987bc8ac7000c3cd820507aa1ef2224c00307fa1e6c3bb80f107720f2c10287b487fb000c39980f101660254224856307fa1bac37080290666081434d86d302b61b741dc833d0d321b6a34dc1f701e202cc2098411012a00a4199820502b60c3c1dc833b06b21c2c3c0876b0d3303244cd469783ee104c20880950f4a1e9c1998359061d0ff634b81f7082202543d8869908060ff43f187e9040a0e1c1ae83988d3307dc20982bd057202543e787d306660fdc1ef87d48d2f008c05986968ac711240fb80f105ae02cc209841105720aec04a87d70f46)) (q (ReplayFast.packedGroup 6 0xf4405942ad8e7a0a1419e822d079a03541564285801a1ca2134c26909dd098e00f8b228167103c05940b58e62024c142800d0342066c08f82b504c60cfc1a180b5057a0974352810d0eb205b43a242bd8f9205b43b140b5845a02d43d642b5801a06840cd811f01261d443e0810d04ba0f2c35286ab042e0f5c13387b284c70c7400681a10336047c1e482b5043608b411a886f01621b9400e80d50122118426482bd04c6267438242bd81620e545a542b5801a0ad4437825d0c5d0ad61e4831d003a04345094285801a1f0c3a987d7079a0c9406a822d050a0cfc1a188db02da1da2156c325050b137c134c8ed0985024e04980ed1415084608786f881271d0c134826706a60ae415d89dd050a277400684130342066c20780f7055a047c19c80930dda1f443e287e1056a08e41e5856d06061a9a049c00d057a024c3a787650dce08443e742bd801a21bc3b187c3021a04ac1df82bc812700341e280930db61b64375812b021a0af634f85670605024e05d800d04720af43b4875302560d1c019809315350af61e28345032a0cac1b786cb05790d16006856d0afa0434095874486731dec4e487850822103c0c388dd13950c0e1b78194857b00343af87a50dc21d2c3d38211821a0842134c7430082104c15e8269069e0eda17ec04106f10ad60068755021a1f82156c32707aa0e7a142c9d911c60a12135c2f707e90956207843484a722441298803018e220a129c0e101921fda0fcc29f033907de1548183058e2a9c4ca81f583560ad2092c2dd14c502fe0e98990809312dc02480d101aa02f44874049809202fc47340db8222042c48e40b1801a21bc0868778806f06841a840038006275a003c4310955000e0038515000602c401b81f905e102c600384d10a29000e003851513820c0c215803700060aac2d34049920e030c48b403d83a2060c40d40078756094c003850b06ba141a003c303000e00f412a805f14ee0d141e981070312094c17082fd03ee001c0fa8049024a02c419c825709ca0ab406d4255938a00f61298303000e07d402e88cf07a210b41ab8309007a1522129c3ab05ba0c0c285850103a610a427a847b05862a9c13581f7000e07d414e825304aa0dc40244339860607dc0fa833907a624e44a0821d10690d76161894e86b704344b9435984be0974422435783ea16e4184c8a71086231a181c30306120eda1a8c00d023d0d2e0da8a28868b06fc0f24225858e089219cc1f703ea0ce4416821b0452208a19cc1f703ea24b419c893a86430a0446a42e5932a076a16ac05510910ade0e5839d05a9096652984b2844b0b944bc8a8680f701a403d421f8102114c23f82b4832707440c9408f839a023a101c1bb040505860e38160843308744014193834e29bc0c9420f91f223c4063880c840704fc0c2816083f71fd458a41f985a20b4c2d3803d0a85050618f8b2081e3042c1d24003807a000c16984f8800700f400183a9006e150c1698309060607dc0fc81fb057e0edc1cb4003859e0bc4001803d01e2000c10781f703ea094c1e989d681e3083c01b89eb0a85000e01b81f703f207d400187310e861ccc394873504d200741e983d10e7203c4190873a806f080c0a081f70e66086c10b80370e71050610c820303f207ec0a082eb057d05060fb8345006e050210cc20303ee23041ab8219044a2352101c2b703ee07d439888b3114a087c10788a8807b07d412c88a70406096401b803d0436231201ec25903ee22d201bc1f7116a233c15b821d042a0c0c17e837706e621b405d83d51192200444788c701ee03d4077831d113e21bc440801d006e276c01e42598406085418182fd06b209641bb43458456085c45b425984060d641ab81f703ea0d441dc83d307aa0d141178259042e22ec3ff888d117a0c7407b80f5113a21ac00e810d069600f21a2c0bb06b207dc0fa88a5111622bc4568223068a0df43fe80ef10fe00dc095847109b50d660fb81f506b2229411088aa86b3085c11688b886a30d44101435783ee07d4459821711810d4610a830305fa0dca1a5cab507290ce611a8ad4862704fc0e18a6485af25a455742258e6a083c46742038a12080c155822484070b5c00382030b620c4c27885bd159215fa199c13f030a2962101c50b05ae080c259831388a6138c55282631485080e10182cd160d0b5e10182b783ea229a101c2030a11083e175895a8407080c10782ab0a29083e101829d059a083c14484b3154d083e10182cd041e12cc16b420f84060b340fb82d70962083c27685ad15be0ada16bc29d154d0ad60e881da8407080c1128514851b0984456420383ea0b7410182cd05ce0a7c154852c851306e4143c45309c62b0c55242038966114c271820284b3097c12e820c844b07d40fd82cf044a0a1c11fc3e100ca2aea112c1f503f62c4a107c1f503f6114c271895912aa01941f0828c841b2afc521420392aa29d44ac41fd862e08d457c41b7863e117a0b8c035002226da0acc31906d1055e0db838d058a105a0aac25f13dd05060a088d11186088445b41418282231411288b4828308dc10f88b881e31ce406a872c818b0c6406a8a1e81670dfc544839e814b0b44540403d821a0344052400d807a00343df8003166602cc50480f10f1a05643e3840307f20312078c401081203163e483510f8100f601e80b30006) (ReplayFast.packedGroup 6 0x62c1f5820d040e226c0868878841b02544938905041a218a107c855021a214a0f4c1eb03d10836086816c83d703c404c809b03d6068a0fdc16d10ad07ae0f181eb012a025c0fd41eb83c6202c2b2855507221572041c05309d20784041413d841e0ab448580c1103903c64b181bb01e207ac2b4813d025e15e209ec095012e21c41858893027a226a0f5c09505fe0c341f581eb07ce081c04f8867025e160a0f5c097012a221444b80bd10e903c60df81bb05fe0c3404a81eb0a6e155c2b2855507d60f9c07841eb837e06ec17f8005061a07ac0f1818b041a0fac18141eb800a2b8402d81ea841b06fc0dd800503c6062c18785930ad2083404a8a49033503c644b80f110e90c3e17f830d07d6025442d4303812a216c29e41eb861607ac09e830d012a21144508873033623742b4814911b10bf61f38552857b026404d81bd03450aee2c883e70b850ae62c783e70b810ad628c83e70a050ab606980bd102d0a160e4805e84e70c2c17f81c9073e2022134c553071a14e20d8c1b115c5098e086883e84ab103c0e68962843f164c1c6859084230dc421a889a840f15a41f38576840b148c1f3853482db15a428f80690a71056e0ad816c83b3155c1f38564834314a42d481df0b2d067e299838d0a69066e0b888730216224a0b8c111021e219a0b6c097012a21a443e80bd1111056e04b809515f621ea0a6c39101b9052e09881d8823f0a84173411d837e0b4c52580b101150466150898c81ff07440c180e394b611640fa40dd835a297c0ee40d98356087a068c1d1034e2b9a066c1d1033902de00880c10066254c05b40c3822e04640d140b3818e136a058c0270011024e542800880db088c0214003800601b2004c0030011010654e8a408017002c02080c3012602c40cf831b001a26a41b180b301f6278a058c00b0082024c0588363001a033407f80c30dae1cbc326840500ea1cfc1408710819b002c020809301620d8c00681a10822066c207819f01f600840ae868f02960fac197811f0d0e2674091409381b2037406c87430016010406180030942003420981a10822066c5a28093137a2b641e8811f10ca048c35280d1040a0034066878d10de1ebc3e18a3d0682261c23b40cd801a066c0cf825f04c203343c9875302be1f8c0a486a081a31dfc3bc82610df9024e5a2809301762cec068811d0786038c26182851306219451b86ff02ce1bd4508827f0e0104763f383ff0f29038e006815901c5024e1b1804f003e024c39640e38e920ffc3ac40d981b2010206ec04106c6002c006810301c6066c0f286910c9a060c39740d989421ccc110873481a30cfc19e87e6819b0cd419787a48163003406680b10e91033600680d9019a1d12061c04100161cdc204872e81630364061875c80831ce40058743001a104c0d084110336103c020816d11ba056c38d83d5023e05c408e80d101ba02c40a5827f029a21bc3c681490f8d05360a68207045e1e240a487a8840f103c34a868707ce04343f1414d801a1d2c3a9822f04ba1a4a058c00d0342066c08f868f0d0a02c41178223029a04343a589d90e9905363d289d90f69047600687730e8e053436e877901ae04720b8c00310162b3208ec68f045e088c3ba89d90eed0376068800d0dbe1b6408e82730ddd034600680dd0dbe034436c40dd801a034c06e874882b71d0c00582bb081e10440b688dd05722054001800d082610440ad416d8006003420984110336067c194815b82b60654187835502da03e41bc416d86da0bf20adc3051609010639c87430016066c0f28255148e01020a6c00d0ee61d1c0a48782829700340a687490eae052c389414d8e4a05240a68718827b0c9c09e4123801a048c3a386fd02221dfa09ec3d5074102d60198a9a8017002c39640b38f5a1e5a049c2850e7a1ce451b86f6801702cc0058037804a012a005c0b3006e024c3a1800d016a04f40ad816d10de13343a887530db21d340708035098e002c188416d801a05c44d480d50d0e03f40b684c30982260c4d08091000200444f086e282db03540b687c30f5e0f241a0815882db03541e680c502b20fc40b687ba82e31f043eb86e90f660c7c069822302e1056e01b8413081e0cc41d083d1072d04f601b800d0826103c09e833113ce0e841dc83d102b621bc3a886d90e9a1be43aa80e11439056e08587070da628ec381413d801a02c408e813d0ea61f5c3da83cd147504f608e81230056003408683cb0ea21d3407080350621047600686d9021a1baa05ac093016a02ca058c0b10f8502d605a8003005600dc0cd820705fe01b403140b5816a00dc091811d0f821f5c38382610c01047605a8123006e003408e813d01aa098c37586d304c20844344856f066a056c07e4263847617fa108c1230bfe08ec2af413d801a1d4c36c86f904c208ec3524123801a048c1088752824704340858708823b0824006886f0dca1c1406a8a3d08ba254408e8763012e056c19a82b4823b00cc5a640b5806e104c2078331074d00de00681a1033604744f380368167024c39c80b50e860034156886f0f3e0c9406a80b30f8a09a405987c5027a1eb4209840f02461f1c19783a6827b0f0c006886f01aa1e7c00e81a10336042408e809108c2260c23984c309de08d437282630ec604ac09e42b58f8e0fdc15e42ad816a1d0c39882ad0167)))) (q (q (ReplayFast.packedGroup 6 0xcf41e18077088e1314466823b07460da445f83151362238407288a3081209f44694077806a235c42c88cd01c208ec02180750121006601a88d710b2006400a888700f201dc261898302ce02460b588a280ef235c04e880711ae0354048826700ed024611d88cc80f3005444388d700f2260c2618091013b22fc06288cc81230d84121821280f3035451e80911402211a03bc8df067a0f0c0ac406d879a2332026c1e511a500d601a8877009a0dac469404d806a21dc03688bf009a2262036c0311441013601a88770cca201c5188887018e216403b800f0066089c1a44035919a02f4443803511a627544038a2301da228c03c827d10b2228c0a3809d02c6173201ac859017a221c01a806d100e03bc012804c80db08e403b85d0806b216444c8019042a093c1208807117e034c03b803500da0e8c0db844511be236c4c184af079e03b445185cb0bb204cc05040bd802a226203cc07900ea234c13f8858814709dc5174015817a22c40518807002a22fc01281ec817b233400a88bf0282028c4038015117e02f41a383c503f20554423801f1406235c124804a83f3005445f8215045a127c46b40b584ce22fa051c0a31162033c05a40a38066005445f80bd03f2235c05184db0283099c46f40a38022119c4a88983014628f40a08215108e279c46d40b5802a22fc13380b511bd07e600a88bf0482127a067c22f119900560678015100e088c4664015819e00544588217119900563328014819f08240fc401591ae0c641038015100e004406788cc802b081c00a88cc840f235c11088cc81470044221803e802b02f400a829111ad005605e8015108e007c4f6845d146a22c412789e7140a236c07b831f028204344518019014621640a482058506238200ac0bd08d6237c0aa88b1049e283c00a834f028228cc46d88e1079e28aa0fdc463091e27fa0fcc8bf017a0a3a0f6c243009502d605a89bb0165046e08d899c83d7101445141e984ba0f0419e822d062e07b41be8489091a268426584c908f2082c1d8839304e2074c16281f883cb102445141e184960944458880704ba0c740098035151906d60e6842281b7036c42641a185be0a620aec13102b9030e04c8272801b0034061417385ba29aa059c0330165024e12a8092810b06d4042415d839e12020a9c00d02a5050e06b8a1a82570b94173409b89a2012a04cc0990136050a093c4fd0132026c0938143037a202427f830b05fe04ac1cf412789fa026404a8127101204844a681cb0392014c0d081730b46057429f41738342014c0b981cf034a14641668179103505ce0d2858302bb0b3456e8aa4824f13f4282809b0132050c0ae84ff025614640e4812682bb13fc09b85168287103c5764127839e0e740d281ab00fe0e1404b8095148602bc27084e902ea07840ae89590342050c0a382f3024e04a447983d111dd04ae4b180970e561d0c09583d102e5078e0d481ab0a7102de19180b683ab0af402241a3830605e429141a181c616120b9c09901361cf40d1415d8386026c04a813982be08fc0ae40e3834a0c3418283f5012e026c071817502e5038e0e8813901c616fa09cc1d10356075404d8095059a078c0ad80d907c20f9c032858d02c605940c381c30ac215c457f81390341078e0e880e2834b154c0d6851d030607442a584f714b5067e4bb8b108317061c04d809502be071c4058ae1008a0014108804a82e3066c422817104c620f20bdc10b0461056e48481da827b0b1c161854482470b1417340f18a8a14a4543858a811f062c490408385b2023a02dc05b0ace15ec09d858080b7016c2b581370ae9016e09881330b410116002804500b6020c02f8122810701142078a4880b7293417f830d008a103c1f5830b0aee081c3f5805b08620e842ba815b0fc5016e04a8a4d05fe0c34022840f07d6081c3ab8783012e1db405e85550fd6002c219837103122b82024c08302f615da022c0450132026c0e081a2808b0bfc18680f1027a01240f28963037606fc0f183eb00b60694022838507b6067c431821f00d209a42a841a580b60e1410281a5071a0aec1ed8045860a0bfc07b8377008a094414541e5949a026404d81a305fe0c340df83eb040e07ec02dc00500e5012607881e5009215dc02d817b8aea056e1c5856e825f10a41de82e880b706ec2b48577037e14e404b809b097e15cc4b084e105ba159c27681d303d501260f281bf037603c404b830d012a016c02488dd03d212fc0ad85930b06027c097817b11e9056e1068579025e056a106c09f012a05ec10682fd11fd07a604a8097009202ec0ecc30505fe0dd20d2c0950b26083c2a9408383d20e441c685b280b703c417f830d012a06940dd81bf0a32016c29b8557059a0fac0ec89610106062a02dc38d061a2b8446e82a7000a025415d805a854f0c3457088dd000a02541b884bf054e14f417e805b80b6062a153c095059a08342c78589054e0b740b882e712f22a92106c00500e6083415c852f02fa01a442f420d812a083c16e809701360814290895503a6138427681eb94fe109a0f4c5c3071e16da0c5c18b0222043c47c418b90960434427413d81e207ac0f481bf0376062c106813c841f01a4107413d85fe025c186809507d604f42aa8927021a2412106c097012a081c0ec8811021a203c06388f283170bfc002830d012a) (q (ReplayFast.packedGroup 6 0x2024046401785fe008418684fb003207141f581c900660b4c04b8005012a0bc400b808709a2012c07e83d509fa0ad404740338032008400d80c3086a0bfc18583a10092248a010c2550033006400dc0450212049c39681d4803300cc00c8035003600842a7809903c614740c181db090611ec154813d154d006e01a84fb0066006401f81ab0082077423f845301320014021807310aa05b44ae801a8087010444d80991582106c0c54041881e01040e389628083068c09381ab03b62aac23f8453003500fe0718035806614fc00c859f058e1494154819d07e6166a00cc035060a0c3400c859a806b0014071809900c6038c01a8099081e001404a896300b6071c44d883f00e610740cd816d10a900d62158099000a025444d8879024e042c0318848806700d402281d1006500d627d81d114ce00ce0e9857a80630414096402f86b22102014c05515722aba010c1a50a7d007e18483590519006e07885ae80330fd41f98000802f0b4c002808b050a022200ac2c501b9004e1f98a5b054a044a007c101004603ea000c01911ae003c4588001045a2332000c89900620004403800f116200542628447098625ec0098887012e006446b88cd09ba010c423816b114602c401040158032235c03680310032235c00788b109de237c18b8369068202d2009c01911ae0004403800f1162004c0fe4001919a000446d8899002e221c00a88770032235c1a18031001e22c41e6899b0236211a000c01911ae005c4438343113200c400788b1062e0f241b484c3098225ec4f688bf119a27cc00084870281005e44c8031001e22c400b833b119a006c46d825d06b621dc07380b88037006446b801f002e0d0445f824711a60cf446f801911ae100c04840179132006446b806d001e22c4018801911ae240c00c88d7001e22c400b801b003a211c42c887701ce28fc01488e111b600bc0f54031806600c440340338032235c07088988063006446b804d0062236c01988870176006446b87410046245444c8aa3022e037c0b488a28067006401a88d68063006446b889901c2032406a80df100e221c43b88a3005f264c470801f0032235c4dc88df005e22fc1238030805f233400c88d7001e07a4458402180ea216200fc01f100e003c458801911ae126444c84c3001e22c400f88070032235c18b80e109de237c1338021117d007e00788b10032235c18b803f117e010444c801f0986008650f88cc803f003c458801f0042216400d8019095a235a00fc01f0066221c00c88d701ce21dc07588a3080a2384017828110b1007e00c88d70066221c469801f01d6079200fc89911a6007c02740418032235c020804d90ee035444c4041804601da01fc0330942221a00fc01911ae003c458801f0046211c0bd8876806b032444c4033817a21dc011804a805f006446b800f116207ec0b340198032221c01f8033100e00bc50c88d2805f00d442c8a2d005d00d64668033100e010450b88bf006a0064443800f116226fc24a897b13f6097412f88db162e211a017c8a3008228fc0174035801e22c401a88d304562332020c033100e00640268886806b00d443b80331432201a019c019110e003c4588057114600cc10e8233117e234c44c801510ee0cb412240338032221c05180571146003c4588019110e02740628859018e21dc07980a10066010418e80a6818f00cc19280c10081031602b88a30032221c516803e814f27d446d40a18032221c05080a3818e2262050c8df013a015c4518019110e00cc01a8877145a21644e7844312a2028204ec0571146234c00c888713ba22fc04e803510ee0cb40798899018e02cc46f834f13ea0ddc46d81e11199027646989dd117e00644ef888680af0064443800f1162004c051809d08d2111c24b8a9511a6277402b40a3801e033c458409d813a22fc00c888704ce237c050c0b31131027600c88870196274a02bc9bf117d00d601a8019801e22c450580ef100e033c00c8859001e22c4505889901d221dc05d8097016223340aa88468033003c4588a0b01de201c07688a301d221dc466822f0285004612e88fb077a2692007c011100e006446b800f13aa221a007c00f0032235c0088807049e008400c88d70022201c026c0f5007f226400a88768023003c00c88d704fe004443b8a2d11a6228c141802f880e2382008c00f005e006446b8011144222fa008c0bd110e003c13f88d302d6228c0088204806b02f4443401186460044549814901ae029a00cc00f0506238400c80318806234a00cc27f001f226402b88bf006a235c46683cd044200d446b801910ee00c4007803f049a01dc13e88e1062a015c45f8341009a0da203bc0bb009d013600c8877001e00fc12680310982013c007801910ee015c03b88be807f00d446b800f11a6006443b804d132600fa026c04d11ad01de07389ed110d015e0078019066e21da01fc40311c1003e01a88d710b21d04403800f00ee015c45f803f047a234c03cc27b014500fe40388870066235c070803f08862544245814080af201c03b8887006a235c42c800f0452015a03bc03511ae01e403b88de80f301e446d803511ae006443b8859095e039445180b501c208a41a08a2715ed01e600c8877006a235c03c88df095e039445184050123239421288e080f300d446b807781c22164007801910ee) (ReplayFast.packedGroup 6 0x1b3a04cc06908d9024616d811e811f05f430b408985420fcc066407f834e026a001c1c9000501260378616806b00d400a82c305420fcc03f4035806a024c00a82a1002a0b0c16e82e70966138c25884ed149a023a01ac035002a0a8416e82c305ce12cc2298049012100d600a80ab006a09bc2f78119096213b40574035802a02ac04482c305ba0a8417184b109da12cc22980b1044a02bc05f8609030a0264040806507d200d2057cac90c2502260558015015e09bc32280890bdd02be00a80ab037a0b7415082c305c612c427684b30162138c0578333011d02c62f780bf0bc102ae4be80ab002a0a8416e82c305ce12c425984ed015e0a2456485e0815f2b2430a40ab92fa005452682dd05420b0c17184b309c612c4276808f9592023a04cc18d14b5022604c811880930a941f98558804306b40e882dd07f60084044847f09da138c02489c2814f295435e40a3835206ac33b40a18bd2295430c409b85ba074404d409d8836232a019c281006501ee0be807a812302442f04031826600c204cc1b9050e12ca04ac1a90295024655785f8811f185453c8608811b02ac563408b85ee27da012c02509a5021e043808b04360862045c8b9046a1ffa043c8a5115608a43fe40838392022a027c04f087d01fe06685590c1501de54181b5073a10e203ac1f70cfd01ae53e843905520c845414067858e0b0c33f406186ca103200fc01f0611009e1698a4b0116009c004404d85a62ac40358008807b053c213403380a6020a00dc95d071e01545578191156e045200ac5d5002a00cc31f80930bd6103c00d862703a20abc0d881830c3603640e3806515820fa409f8a6112ae05940a98af4806700cc2f585d50c6a005400d8627009a180c0d681d1055e034401e861b02b602bc06c881b07c20e141308065032e17cc3078135111d00f60ba801b0c4e013430180d102fe186c2f981c3015204fc09c4033802a0b7431d803d002a183c00d8627055e04c4486847f09c625ac046401b802a00cc539801a80671754019863f003217ac20c80908067005400dc2dd0c75005600d8015012617aa00ac0150c76006c5398627035600cc31e860f0083074409b894b14c500ce2ea801b002a18ec52b860314e6189c0e88183155618d200dc0150c76006c2f58033007b015c3014033802a18ec00d85eb0032189c31f860f0262021c4c4401b8c7e006c31385d50066183c0e881b9059a01fc28686350082060c01e847f02b602bc06c8adb07ca0f8c1c4825b00ce0ebc17a82750565006e31f8075002a18ec022863d0c1e01dc5744015811e018404a8015012e189c0e88099013a069c00d861a813b175404dc9f1030604aa04cc2c30c69005603080150129025e2168aee812b18fc04a862713e20fea04ac04300c30184047c63d011e18d2030c09500c217ac216862701322c2c04b40998976110402085d4812b018417084370c7e2c2c2f58095012f27c417340958966138c4b08091949a186a030c63500c218f4047caad011e12c2030c0910c7e0adc030409180c202443138097012a183a04bc0910c4e17ac31a828908fe008204ac1d10bd606e403f8b0b132e253c1748135025212c425985f305e6114c2718abd015225644aa81450c35024653b80618c0601842f5408f89da298c30740778372138c03b408d80de186a044c47d096213840ed8123080e2972043c47f09c6063c31a4077876a18d2030c63500c20b52002c005121901d6301863f009b0b5c31a403380ea00cc02682c703e607c449884b3162214aa03ac04d05ba00cc16381f303e201fc154849a80930fe420a403380ea00cc0248531054a16ea03ac049053e0aa4295406d84b20b9a024c0490a1d018e1f0820280b30b140cf896a8093013402c81ef03e60b6c14a8975096a0b9c16280490126010c2d2405b87e6016a02cc1ef03e60b6c14a8975096a0b9c1618546809b00cc2894043837e000a019c033009a016400c854d008625d42798ac90a750136019804d09a207cc0f785950b3a150415182df07e60a4c25184d500de161c04985a507ce149c02dc17d0815016616f80190a9900ce02680330b32016c03f8059059a29cc28d405b8b5600ce167803305dd01660f981f105be129c0214033853a0b2c03f850f05be07cc0f78032809b270414e8059009a143a02cc0490a55015e4bf804f80b20022026c2a5009307440f981ef07e6296c16f8ad2806700cc2528294808b10c453b404383e607bc1f9829a8083060c0fa403f8716290a01ac13f02c100ce0f881f3056500be42880da803f007c017402183a206b41fd82c503b610042038a511385006e1ce8107133100560e68a7a800b120c23d847d09da074416e82c5025e0052001c00500050066002811c802f00140ca4011800a2b12004c009000b008400b800501760064182849d012a0bfc1bb821503b20f4c433801b111e224c44a824f0022222a010c005012e0254438401b800a025c04a886710f603043fc4017802e011408481271135005e00b889a800b0014010801b00320b8455940198036005e282812702122a42002c0170a2213ec00d81270212016c04b8005012a00641b18371009603e40ba8a910a4a15ec2cd81d30025006627d8097000a025401f401789f6006404b8005012a14441698033002e0bc401a803f813603f201ac01907aa))) (q (q (ReplayFast.packedGroup 6 0x2202bc21d0011015610d8008808f085c0044045847a002201fc23b001100f611b800880770d9400440358306023a019c26d001100b601d80088043095c0438008800f0084037800680430084030803500420184016805680430084019805500ae001c0318177002a074403b83e105be0fcc1528a70804301ac019805500ae018c0bb8075012a11f42768020806b0b2403640338086001a006c17d054a0fcc16f803280130034311805914e618cc02c8009006a179c552844b002a0114018862f007e183447b84e0801301645398059095601642288047002a0fcc000816f09da2b2422d84eb001210c401a85e70d5a1adc35a803d00fe290a023c05908aa113c0238a73006a179c33386cd054a01ea023c45b09d600d44b085e6806b010c006862280370274463400d8ba2006c31981ad001a005200dc01b12de000c0ef8014803700c41cd8058801b0b7c1f981830035001e033800d00aa06ac00380350102006a006ca4d00ae0034033897d00c20b34016c96b09c213b403a802195920052006c06300ea019c526805702fa01a401a803103a60eb453184f3087a00541f9800d0042004c02c806506c606240518073005a011c08140a390ba0c1c43040a181ee0de2044c8db01120efc1de891e813f0bec135409b830e0c4a00cc1c3003100f60e180ad0079025e155898480e312a40d0401b83a2006a018c0710bb200c43228a730c56005404980ff0bdd00c600a85d90136187c04b862b02f200c204dc0970c5601bc2f785d9013303fc00a4097949a187c1f385d902fa010c2f78015054a1362048c17d0061022649283cb128d00c616f83f3054a00c2042c00101030fcc00a405b854a016a03fc38d07161a72003c06303060152001c003000d01d6001861080e3000c320406d800618da035c0030c09019e00185ec80cb000c2fa40638006175a030c0030c850166001863080af000c30e4055800618a2019c05b09aa135c276847502a2109a001c0030b9600540e980030066174a017c02f10dd014e0c985fc8083178c0c985e480670b0c019403d80e227e2019c9f107e60672018c3e70816135426b84a309c60a5a014c3f7000100861b38012801b0a8c0304007801a175c0038020804f062425f40218b9e175c00680210052172c01381ad0b8e04d40c08485002900a601381d100ae171422b85cd01522af42788a5b0029009e52b85da8043175c00680210cc2196c0e8865302620e6c3368027121900862e585cf005200842e440298b9200c401e8131020a073c2ed85c505a210ac165802903ae0e140428421038e1732018c5c905a6176c215899915060e14176803302b9009e23e84ed14b619a2010c2c90041006e27b8a68801b00342eb4019827e0592006c00d14e6003400c801b0cae197c33181d1160211f427680408037006c32886590cc20d2c32581cd004d006e00d865b0ca62c0423e846f0061006e00d864f012604dc0e786470356077423e84ed14b6195200dc05302760e3c00d8649007a0572029c1a902760e3c4b6805302ba07440ee847d09da296c32e404194b619ba00cc5d9001a173c0e580270b9617140d580350081003600680190865003600c866b0ce619c41c582b114ee003200cc019001900f62e280550b9100662e985d90032176c2e585c50372259c01ac2df0029008609881cf029900362ec85db0b9e174c0e882c90716037409b85ca800b026452a4003800a00f4006800305c201aa006c00d000a000c01e803505c210e41008021058e019433e40218122019c4bc80a6801b001401a80750d89001600a8003007a024c58580350382103c0028185027e255c56083e90706057c0068980800b024425984530141000e41b803d002a01640318035012212c42768021024a1aec01a8091054212cc271802102ae001400186a280431b1c01086d080c7010c02cc035007a005404884b109da12cc150805900c61a0c0fb86c880c7138c0318125000a1ac2031c6c703ee1a0202cc035007a005404884b308a601643418a55149a1b0a02cc0910966138c25884ed05c210cc53b8059024a055c34e405985ba1a045548a4d0d8100160e8800515e60efc4c7403d807a016401a801500de018c0c9861880b300d402c82c50d9e00f403686c9032601bc361406d808600f202cc03d00b2018c0448059007a01b40318035013606a458486a880db018c01a8067811201fc35f4063806a025c312405980b201bc01e4059806a018c04884b109da016456486ae80b300d40318091096213b402c8ac90d75018e16e86cf0d7e0aa4036403d806a00f403182c700ce23ac0e880651612028c0c184f702e501960c9867a80c700f401a8063011219fa031c1f7007b00d403182c1055e0b1c03388eb0cfa0a840e08ad712ca10b420f867b0cee0f841f9817d035e102c0f384d509ae19d42768475013e00f2031c035015602bc0318091096213b456b8ac90d61018e05782e1012212c425984ed09c6018c21b867d0d9207fc52183ab070a0f62031c091096213b40318ac90cf1018e04884b3096213b4271845314b62b240c6808100ca1aec0318954815f02bc04884b308a625f4053c0a70cf902be04884b1096613b422980b1159202ba058c68300b219ea057ca550d5d02ae01a86c5006a19fc16e82a915520b9c35f84b3027e06140dd8a5915ae) (ReplayFast.packedGroup 5 0x19413b89488023003c24f883a801f003c4128011107200f441740118dd601e2007c00f0022029413b803f0f8628ba008c03f008a250a007c03f1265002e0e88012800f001c2698005017a00cc025800b13ba0022005c0070096001401984d3004202c4180806f06f20d54084808b0176024420d80770146002c2338983003a03cc0548057006a000a005c0ad010e029c0598822800f001405e83850066001c10989dd1392006c0454007817a00140198007004a014402a832706f60c0403783550142022c20e81990119001e45a8801013e018c45388c5000e09f4180806f06aa21bc4658109067602dc440400587aa001402a80bd000a000c04c83d501260224005827f000e134c19889e7004a09f413b89c7002a0afc1c083a7003200d404b816b00f5001605e80890132084c480804f07aa024c00a821306c2240414e800b002228bc13c8003009a025c01c80510046003c04d8175008201f41658005089a2af4310409784a62b94014c5dd01fe17c200ec01d15e221ba00dc01b00522312036c06d1189007e090801f02e21802003c097000d009e0138006817f12ac00340bd9382001a05cc4d1000d02961678006813310ac00340938862001a048c42f000d0226175800680eb0aac003407385e2001a019c033009901be1bc808906e500ce019803080a706e402683b509c213b402981ff0029014e1d68015149a01d4001404d802a014c30c8003000e01343128a73012218e2029c04d149a1892026c003009a18e400a809301fe17a2026c015009a18640488002809b000c04c806f0bd1003602685fd001a29342fd404d80a617ec003804d0b9203fc2ef405380a600362e48007001a29cc303400d814a001c0d9817d054a003426c8072814b001c1f083e7014a181a05ac10f0fe102c625c808910d902be04f88a6810f021c41840ad815a204a051c0a31231015e494892b00ae2082056c91100ae244a043c087126902ae08887f2814f029c4148813069a20c2053c057010e02cc48940a39032015c48d409f9002015c45a408986de0224018409d8ffa0184452409580d22012044c015064e0dbc17c82f705f60fd41f983b70111023e03488aa810f015c034893c80ef01dc49f883300ae24da00ec86f161e0074411407780ee24bc030882680ef01a403b407f80c62002004c0091001015602a807f1156011c45c407f80ce01644524055916a229c02a88c480f7227444f80610ff500264628009114d01de4158047106501d6048860880e723a42ef406d807600c2035c09f11f9002611a800880d308bc0044067845a0022032c2390011018e114800880c3088c00440598442)) (q (ReplayFast.packedGroup 4 0x18840be801303a61852003c043000b00540068005001618b41008ac10172001a006c001000a000c01880350c16074c00980b90075002e0028003009a0b24005801700921792005c00105be001402680310372259c3054009812202fa002c001000600c405e8075007600540c1800a8003000401380150012173c15280b9000a06844ba84f31592182a004c015017a02e414e800500e229b2002c0a500120014039400984120034004800100aa219400c400d806e002600880a500e6002419589d1130a0054002800f02420032004c209001100461048010801f003c017806100360434055401b816a219a00cc0f5003d005e1f3896b09ce016a000c0010179002600b8008802300440574017802e018401f88b8801322d403f88c480030214000801900ea01440358009007e023a000c01900ea01443fe8081000201ac40180670011006605f8019012601d400a827f0006008400d802d0051006e13f8021003a01d405f804d00a20064002800f003609843f74021814a271c041802b00bd0076015805c803701d40288800803301d4019837900d9005e40180590ffd004604e804700d21ffa007c00f100a0184463400f9176003c0088095105d00460078069118d003e00780110fae1e941958016802322b4008800f04ca127c0528945057e) (ReplayFast.packedGroup 1 0xb9000a00240008015000a00c401d8007149a00040028003009a00c400580530592005c2f1400b8006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15938 : (runProg 6 (evenMask 217) (s15938,get4 s15938 0) p15938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h8 h15 h16 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u91 (R u79 Z1591 79) 91) 93)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z346 71) 79) 103)
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have good : Claims4 f s15938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1734 u42 42),(R u60 Z3062 60),(R (R (R Z4804 u8 8) u72 72) u102 102)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u106 Z2178 106),Z3617,(R Z5161 u102 102)⟩,⟨⟨(R Z1040 u88 88),Z7546,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u113 Z2511 113),(R (R (R Z3996 u8 8) u72 72) u87 87),Z6064⟩,⟨(R u60 Z1431 60),(R u113 Z2713 113),(R Z4406 u87 87),(R Z6480 u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6831 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1824,Z3208,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z904,(R (R Z7439 u16 16) u80 80),Z904,Z904⟩,Z2249,Z3703,Z5433⟩,⟨⟨(R Z1144 u88 88),(R Z7679 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u49 Z2530 49),(R (R Z4066 u76 76) u87 87),Z6212⟩,⟨(R u93 Z1497 93),Z2782,Z4538,Z6544⟩⟩,⟨⟨⟨Z165,(R (R Z6936 u16 16) u80 80),Z165,Z165⟩,Z1847,Z3339,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z992,(R (R (R Z7460 u16 16) u64 64) u80 80),Z992,Z992⟩,Z2329,Z3793,(R Z5621 u102 102)⟩,⟨⟨Z1309,(R (R Z7775 u64 64) u104 104),Z1309,Z1309⟩,(R u49 Z2578 49),Z4147,(R (R Z6344 u16 16) u80 80)⟩,⟨(R u93 Z1530 93),Z2846,Z4702,(R Z6608 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7246,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1940,Z3491,(R (R Z5003 u76 76) u102 102)⟩,⟨⟨Z1008,(R (R Z7486 u16 16) u80 80),Z1008,Z1008⟩,Z2435,Z3873,Z5992⟩,⟨Z1356,(R u113 Z2617 113),(R Z4290 u107 107),Z6416⟩,⟨(R (R Z1632 u16 16) u64 64),Z2946,(R (R (R Z4754 u8 8) u72 72) u87 87),Z6676⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z6794 u88 88),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1765,(R u60 Z3072 60),(R (R (R Z4813 u8 8) u72 72) u87 87)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u106 Z2185 106),Z3632,(R Z5318 u102 102)⟩,⟨⟨Z1095,(R Z7572 u88 88),Z1095,Z1095⟩,(R u113 Z2516 113),(R (R Z4012 u8 8) u72 72),Z6084⟩,⟨(R u91 Z1444 91),Z2742,Z4430,Z6496⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6848 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1828,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z920,(R (R Z7446 u16 16) u80 80),Z920,Z920⟩,(R u60 Z2261 60),Z3722,(R (R Z5475 u102 102) u107 107)⟩,⟨⟨Z1152,(R Z7689 u104 104),Z1152,Z1152⟩,(R u113 Z2550 113),(R (R Z4086 u76 76) u102 102),(R (R Z6296 u16 16) u80 80)⟩,⟨(R u29 Z1502 29),(R Z2786 u102 102),(R (R Z4598 u102 102) u107 107),Z6560⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,Z1854,Z3359,(R (R Z4907 u76 76) u87 87)⟩,⟨⟨Z996,(R (R (R Z7464 u16 16) u80 80) u104 104),Z996,Z996⟩,(R u45 Z2337 45),Z3813,(R Z5723 u102 102)⟩,⟨⟨Z1322,Z7818,Z1322,Z1322⟩,(R u49 Z2589 49),(R Z4156 u102 102),Z6360⟩,⟨(R u93 Z1534 93),Z2853,(R (R (R Z4736 u8 8) u72 72) u76 76),(R Z6624 u104 104)⟩⟩,⟨⟨⟨Z471,(R (R Z7400 u16 16) u80 80),Z471,Z471⟩,(R (R (R u103 Z2024 103) u104 104) u111 111),Z3505,(R (R (R Z5023 u76 76) u102 102) u107 107)⟩,⟨⟨Z1019,Z7490,Z1019,Z1019⟩,(R (R Z2459 u16 16) u64 64),Z3878,Z6008⟩,⟨(R u91 Z1388 91),Z2651,Z4318,Z6432⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R u106 Z2991 106),(R (R (R Z4759 u8 8) u72 72) u102 102),Z6704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6806 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u103 Z1797 103),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4821 u8 8) u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2197,Z3641,Z5363⟩,⟨⟨Z1114,(R Z7589 u104 104),Z1114,Z1114⟩,Z2522,(R (R Z4030 u8 8) u72 72),(R (R Z6176 u16 16) u80 80)⟩,⟨(R u29 Z1474 29),Z2754,Z4454,Z6512⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6859 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1832,Z3310,(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z933,(R (R Z7451 u16 16) u80 80),Z933,Z933⟩,(R u45 Z2298 45),Z3758,(R (R Z5533 u87 87) u102 102)⟩,⟨⟨Z1203,(R Z7742 u104 104),Z1203,Z1203⟩,(R u113 Z2554 113),(R Z4103 u76 76),(R (R Z6312 u16 16) u80 80)⟩,⟨(R u29 Z1506 29),(R Z2810 u39 39),(R Z4604 u102 102),Z6576⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u76 76),(R Z7011 u104 104),(R (R (R Z192 u67 67) u72 72) u76 76),(R (R (R Z192 u67 67) u72 72) u76 76)⟩,Z1864,Z3451,(R Z4955 u76 76)⟩,⟨⟨Z1000,(R (R Z7468 u16 16) u80 80),Z1000,Z1000⟩,(R u109 Z2358 109),Z3830,(R Z5812 u102 102)⟩,⟨Z1330,(R u113 Z2603 113),Z4174,Z6380⟩,⟨(R u63 (R u29 Z1557 29) 63),Z2868,(R (R (R Z4741 u8 8) u72 72) u76 76),Z6640⟩⟩,⟨⟨⟨(R u106 Z505 106),(R (R Z7405 u16 16) u80 80),(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z2051 u39 39),Z3545,(R Z5047 u76 76)⟩,⟨⟨Z1029,Z7498,Z1029,Z1029⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3882,Z6024⟩,⟨(R u91 (R u75 Z1406 75) 91),Z2673,(R Z4346 u107 107),(R Z6448 u64 64)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u63 (R u60 Z3004 60) 63),(R (R Z4788 u8 8) u72 72),Z6717⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6821 u88 88) u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1820,(R Z3183 u61 61),(R (R (R Z4829 u8 8) u72 72) u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2214 u11 11),Z3651,(R Z5386 u102 102)⟩,⟨⟨Z1139,(R (R Z7644 u88 88) u104 104),Z1139,Z1139⟩,(R u49 Z2526 49),(R (R Z4042 u8 8) u72 72),Z6192⟩,⟨(R u93 Z1486 93),Z2764,(R Z4519 u102 102),Z6528⟩⟩,⟨⟨⟨Z141,Z6864,Z141,Z141⟩,Z1836,(R (R Z3315 u124 124) u127 127),(R (R (R Z4874 u8 8) u72 72) u102 102)⟩,⟨⟨(R (R Z985 u67 67) u87 87),(R (R Z7455 u16 16) u80 80),(R (R Z985 u67 67) u87 87),(R (R Z985 u67 67) u87 87)⟩,(R u109 Z2316 109),Z3763,(R (R Z5555 u87 87) u102 102)⟩,⟨⟨Z1212,(R (R Z7747 u64 64) u104 104),Z1212,Z1212⟩,(R u113 Z2558 113),Z4130,(R (R Z6328 u16 16) u80 80)⟩,⟨(R u29 Z1510 29),Z2840,(R Z4616 u102 102),Z6592⟩⟩,⟨⟨⟨Z290,(R (R Z7200 u16 16) u80 80),Z290,Z290⟩,(R Z1869 u104 104),Z3456,(R (R Z4968 u76 76) u87 87)⟩,⟨⟨Z1004,(R (R Z7480 u16 16) u80 80),Z1004,Z1004⟩,(R u109 Z2365 109),Z3860,Z5976⟩,⟨Z1348,(R u113 Z2613 113),Z4276,Z6396⟩,⟨(R Z1628 u64 64),(R (R Z2890 u88 88) u104 104),(R (R (R Z4747 u8 8) u72 72) u76 76),Z6660⟩⟩,⟨⟨⟨Z585,(R (R (R Z7410 u16 16) u64 64) u80 80),Z585,Z585⟩,(R u106 Z2166 106),Z3594,(R (R Z5106 u87 87) u102 102)⟩,⟨⟨(R Z1036 u88 88),(R Z7509 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u113 Z2507 113),(R (R Z3980 u8 8) u72 72),Z6048⟩,⟨(R u60 Z1426 60),(R Z2679 u124 124),(R Z4370 u87 87),(R (R Z6464 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u60 Z3055 60),(R (R (R Z4799 u8 8) u72 72) u87 87),(R (R (R Z6781 u16 16) u80 80) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6787 u16 16) u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1735,(R u60 Z3066 60),(R (R (R Z4807 u8 8) u72 72) u107 107)⟩,⟨⟨(R Z695 u16 16),(R (R Z7417 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u106 Z2182 106),Z3618,(R Z5163 u102 102)⟩,⟨⟨(R Z1041 u88 88),Z7552,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u113 Z2513 113),(R (R Z3998 u8 8) u72 72),Z6068⟩,⟨(R u60 Z1432 60),(R u113 Z2714 113),(R Z4414 u87 87),(R Z6484 u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6840 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1825,Z3209,(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z905,(R (R Z7442 u16 16) u80 80),Z905,Z905⟩,(R u60 Z2250 60),Z3716,(R Z5455 u102 102)⟩,⟨⟨(R Z1145 u88 88),(R (R Z7681 u64 64) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u49 Z2531 49),(R Z4070 u76 76),Z6216⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R Z2783 u102 102),Z4546,Z6548⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1848,Z3351,(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z993,(R (R (R Z7461 u16 16) u80 80) u104 104),Z993,Z993⟩,(R u45 Z2331 45),Z3794,(R Z5623 u102 102)⟩,⟨⟨Z1310,(R Z7798 u104 104),Z1310,Z1310⟩,(R u49 Z2579 49),Z4152,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩,⟨(R u93 Z1531 93),Z2847,Z4714,(R Z6612 u104 104)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7291 u64 64),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1943,Z3495,(R Z5008 u76 76)⟩,⟨⟨Z1009,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1009,Z1009⟩,(R Z2456 u64 64),Z3874,Z5996⟩,⟨Z1357,Z2628,(R Z4292 u107 107),(R Z6420 u104 104)⟩,⟨Z1645,(R u60 Z2947 60),(R (R Z4755 u8 8) u72 72),Z6680⟩⟩⟩,⟨⟨⟨⟨Z35,Z6799,Z35,Z35⟩,(R Z1786 u39 39),(R (R u60 Z3075 60) u64 64),(R (R (R Z4815 u8 8) u72 72) u87 87)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u106 Z2186 106),Z3633,(R (R Z5331 u87 87) u102 102)⟩,⟨⟨Z1107,(R Z7575 u88 88),Z1107,Z1107⟩,(R u113 Z2517 113),(R (R (R Z4016 u8 8) u72 72) u102 102),Z6088⟩,⟨Z1450,Z2748,(R Z4434 u102 102),Z6500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6853,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1829,Z3304,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z921,(R (R Z7447 u16 16) u80 80),Z921,Z921⟩,(R u106 Z2279 106),Z3735,(R Z5477 u102 102)⟩,⟨⟨Z1155,(R Z7697 u104 104),Z1155,Z1155⟩,(R u113 Z2551 113),(R (R Z4099 u76 76) u107 107),(R (R Z6300 u16 16) u80 80)⟩,⟨(R u29 Z1503 29),Z2787,(R (R Z4599 u102 102) u107 107),Z6564⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z6956,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,Z1858,Z3373,(R Z4910 u76 76)⟩,⟨⟨Z997,(R (R (R Z7465 u16 16) u80 80) u104 104),Z997,Z997⟩,(R u45 Z2338 45),Z3818,(R Z5757 u102 102)⟩,⟨Z1323,(R u49 Z2590 49),(R Z4166 u107 107),Z6364⟩,⟨(R u93 Z1535 93),Z2856,(R (R (R (R Z4737 u8 8) u72 72) u76 76) u87 87),(R (R Z6628 u64 64) u104 104)⟩⟩,⟨⟨⟨Z502,(R (R Z7401 u16 16) u80 80),Z502,Z502⟩,Z2041,Z3506,(R (R Z5024 u76 76) u102 102)⟩,⟨⟨Z1023,Z7494,Z1023,Z1023⟩,Z2473,Z3879,Z6012⟩,⟨(R u91 (R u75 Z1394 75) 91),Z2660,Z4326,Z6436⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R Z2994 u124 124),(R (R (R Z4762 u8 8) u72 72) u107 107),(R Z6708 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6810 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1815 u67 67) u107 107),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4822 u8 8) u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2210,Z3642,(R Z5373 u102 102)⟩,⟨⟨Z1116,(R Z7597 u104 104),Z1116,Z1116⟩,(R u49 Z2523 49),(R (R Z4031 u8 8) u72 72),Z6180⟩,⟨(R u29 Z1477 29),Z2755,Z4462,Z6516⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6860 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1833,(R (R Z3311 u124 124) u127 127),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R Z958 u27 27),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z958 u27 27),(R Z958 u27 27)⟩,(R (R u45 Z2312 45) u61 61),Z3759,(R (R Z5542 u87 87) u102 102)⟩,⟨⟨Z1205,(R Z7743 u104 104),Z1205,Z1205⟩,(R u113 Z2555 113),(R Z4106 u76 76),(R (R Z6316 u16 16) u80 80)⟩,⟨(R u29 Z1507 29),(R u103 Z2816 103),(R Z4606 u102 102),Z6580⟩⟩,⟨⟨⟨Z247,(R (R Z7188 u16 16) u80 80),Z247,Z247⟩,(R Z1865 u104 104),Z3452,(R (R Z4957 u76 76) u102 102)⟩,⟨⟨Z1001,(R (R Z7472 u16 16) u80 80),Z1001,Z1001⟩,(R u109 Z2359 109),Z3854,Z5956⟩,⟨Z1335,(R u113 Z2604 113),Z4182,Z6384⟩,⟨(R u63 (R u29 Z1568 29) 63),Z2871,(R (R (R (R Z4742 u8 8) u72 72) u76 76) u102 102),Z6644⟩⟩,⟨⟨⟨(R (R Z506 u73 73) u76 76),(R (R Z7406 u16 16) u80 80),(R (R Z506 u73 73) u76 76),(R (R Z506 u73 73) u76 76)⟩,(R (R Z2053 u8 8) u39 39),Z3547,(R Z5049 u76 76)⟩,⟨⟨Z1030,(R Z7500 u64 64),Z1030,Z1030⟩,(R u49 Z2490 49),Z3883,(R Z6028 u64 64)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z2675 u124 124),Z4350,(R Z6452 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u63 (R u60 Z3005 60) 63),(R (R (R Z4793 u8 8) u72 72) u107 107),(R Z6719 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6823 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1821,Z3195,(R (R (R Z4832 u8 8) u72 72) u107 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2215 u11 11),Z3689,(R Z5388 u102 102)⟩,⟨⟨Z1140,(R (R Z7652 u88 88) u104 104),Z1140,Z1140⟩,(R u49 Z2527 49),(R (R Z4043 u8 8) u72 72),Z6196⟩,⟨(R u93 Z1488 93),Z2773,(R Z4530 u107 107),(R Z6532 u64 64)⟩⟩,⟨⟨⟨Z161,Z6869,Z161,Z161⟩,Z1837,Z3318,(R (R (R Z4889 u8 8) u72 72) u107 107)⟩,⟨⟨Z989,(R (R Z7456 u16 16) u80 80),Z989,Z989⟩,(R u109 Z2323 109),Z3764,(R (R Z5557 u87 87) u102 102)⟩,⟨⟨Z1216,(R Z7770 u104 104),Z1216,Z1216⟩,Z2575,(R Z4135 u87 87),(R (R Z6332 u16 16) u80 80)⟩,⟨(R u93 Z1527 93),Z2841,(R Z4675 u107 107),Z6596⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1934,Z3458,(R (R (R Z4970 u76 76) u87 87) u102 102)⟩,⟨⟨Z1005,(R (R Z7481 u16 16) u80 80),Z1005,Z1005⟩,(R u45 Z2383 45),Z3861,Z5980⟩,⟨Z1353,(R u113 Z2614 113),(R Z4277 u102 102),(R Z6404 u88 88)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z2892 u88 88) u104 104),(R (R (R Z4749 u8 8) u72 72) u76 76),Z6664⟩⟩,⟨⟨⟨(R (R Z588 u11 11) u16 16),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,(R u106 Z2173 106),Z3613,(R Z5118 u102 102)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7511 u64 64) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u113 Z2508 113),(R (R Z3986 u8 8) u72 72),Z6052⟩,⟨(R u60 Z1428 60),(R Z2680 u124 124),(R Z4378 u87 87),(R Z6468 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u60 Z3056 60),(R (R Z4800 u8 8) u72 72),(R (R Z6782 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6788 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1736 u42 42),(R u60 Z3067 60),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z696,(R (R Z7420 u16 16) u80 80),Z696,Z696⟩,(R u106 Z2183 106),Z3619,Z5314⟩,⟨⟨(R u29 Z1044 29),(R Z7565 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u113 Z2514 113),(R (R Z4006 u8 8) u72 72),(R Z6072 u104 104)⟩,⟨(R u91 Z1440 91),Z2734,Z4426,(R Z6488 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6843,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1826,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4850 u8 8) u72 72) u102 102)⟩,⟨⟨Z906,(R (R Z7444 u16 16) u80 80),Z906,Z906⟩,(R u60 Z2252 60),Z3718,(R Z5464 u102 102)⟩,⟨⟨(R Z1147 u88 88),(R Z7683 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u49 Z2532 49),(R Z4078 u76 76),Z6224⟩,⟨Z1500,(R Z2784 u102 102),Z4547,Z6552⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6941 u16 16) u80 80),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1852,Z3352,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z994,(R (R (R Z7462 u16 16) u80 80) u104 104),Z994,Z994⟩,(R u45 Z2332 45),Z3799,(R (R Z5719 u102 102) u107 107)⟩,⟨⟨Z1317,(R Z7803 u104 104),Z1317,Z1317⟩,(R u49 Z2587 49),(R Z4154 u102 102),Z6352⟩,⟨(R u93 Z1532 93),Z2850,(R (R (R Z4733 u8 8) u72 72) u76 76),(R Z6616 u104 104)⟩⟩,⟨⟨⟨Z459,(R (R Z7398 u16 16) u80 80),Z459,Z459⟩,(R u103 (R u71 Z2016 71) 103),Z3498,(R (R Z5015 u76 76) u107 107)⟩,⟨⟨Z1017,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1017,Z1017⟩,(R Z2457 u16 16),Z3875,(R Z6000 u104 104)⟩,⟨Z1358,(R u60 Z2645 60),Z4306,Z6424⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R u60 Z2957 60),(R (R Z4757 u8 8) u72 72),Z6692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6803,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1788 u39 39),(R (R u60 Z3077 60) u64 64),(R (R (R Z4816 u8 8) u72 72) u87 87)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u106 Z2187 106),Z3635,(R Z5336 u87 87)⟩,⟨⟨Z1108,(R (R Z7577 u64 64) u88 88),Z1108,Z1108⟩,(R u113 Z2519 113),(R (R (R Z4025 u8 8) u72 72) u107 107),Z6092⟩,⟨(R u29 Z1468 29),Z2749,(R Z4446 u107 107),(R Z6504 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6857 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1830,Z3305,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z926,(R (R Z7448 u16 16) u80 80),Z926,Z926⟩,(R (R (R Z2293 u76 76) u107 107) u124 124),Z3737,(R Z5511 u87 87)⟩,⟨⟨(R Z1172 u7 7),(R Z7733 u104 104),(R Z1172 u7 7),(R Z1172 u7 7)⟩,(R u113 Z2552 113),(R (R Z4100 u76 76) u107 107),(R (R (R Z6304 u16 16) u80 80) u88 88)⟩,⟨(R u29 Z1504 29),(R u63 Z2796 63),(R (R Z4600 u102 102) u107 107),(R Z6568 u64 64)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),(R (R Z6974 u88 88) u104 104),(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,Z1859,Z3433,(R Z4942 u76 76)⟩,⟨⟨Z998,(R (R (R Z7466 u16 16) u80 80) u104 104),Z998,Z998⟩,(R u45 Z2339 45),Z3823,(R Z5777 u107 107)⟩,⟨Z1327,(R u49 Z2591 49),(R Z4167 u107 107),Z6368⟩,⟨(R u93 Z1536 93),Z2859,(R (R (R Z4738 u8 8) u72 72) u76 76),Z6632⟩⟩,⟨⟨⟨(R u106 Z503 106),(R (R Z7402 u16 16) u80 80),(R u106 Z503 106),(R u106 Z503 106)⟩,Z2042,Z3531,(R (R Z5027 u76 76) u102 102)⟩,⟨⟨Z1024,Z7495,Z1024,Z1024⟩,(R (R Z2482 u104 104) u111 111),Z3880,Z6016⟩,⟨(R u91 Z1395 91),Z2661,Z4330,Z6440⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2999,(R (R Z4763 u8 8) u72 72),(R Z6712 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6811,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1818,(R (R Z3181 u61 61) u64 64),(R (R (R Z4824 u8 8) u72 72) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2211 u11 11),Z3644,Z5380⟩,⟨⟨Z1119,Z7612,Z1119,Z1119⟩,(R u49 Z2524 49),(R (R Z4032 u8 8) u72 72),Z6184⟩,⟨(R (R u29 Z1483 29) u61 61),Z2757,Z4515,Z6520⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6862 u64 64) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1834,(R (R Z3312 u124 124) u127 127),(R (R (R (R Z4870 u8 8) u72 72) u102 102) u107 107)⟩,⟨⟨Z959,(R (R (R Z7453 u16 16) u80 80) u104 104),Z959,Z959⟩,(R u109 Z2314 109),Z3760,(R Z5547 u87 87)⟩,⟨⟨Z1206,(R Z7744 u104 104),Z1206,Z1206⟩,(R u113 Z2556 113),(R Z4114 u76 76),(R (R (R Z6320 u16 16) u80 80) u104 104)⟩,⟨(R u29 Z1508 29),(R u103 Z2819 103),(R Z4608 u102 102),Z6584⟩⟩,⟨⟨⟨Z267,(R (R (R Z7190 u16 16) u80 80) u88 88),Z267,Z267⟩,(R Z1866 u104 104),Z3454,(R (R Z4960 u76 76) u107 107)⟩,⟨⟨Z1002,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1002,Z1002⟩,(R u109 (R u106 Z2361 106) 109),Z3858,Z5964⟩,⟨Z1344,(R u113 Z2605 113),Z4254,Z6388⟩,⟨Z1606,Z2877,(R (R (R (R Z4745 u8 8) u72 72) u76 76) u107 107),Z6648⟩⟩,⟨⟨⟨Z579,(R (R Z7408 u16 16) u80 80),Z579,Z579⟩,(R Z2107 u42 42),Z3564,(R Z5079 u102 102)⟩,⟨⟨Z1031,(R Z7501 u88 88),Z1031,Z1031⟩,(R u49 Z2505 49),Z3885,Z6036⟩,⟨Z1413,(R Z2676 u124 124),Z4354,(R Z6456 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z4794 u8 8) u72 72),(R (R Z6779 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6826 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1822,Z3199,(R (R Z4833 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z7435 u16 16) u80 80),Z883,Z883⟩,Z2242,Z3690,(R (R Z5422 u87 87) u102 102)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7662 u88 88) u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u49 Z2528 49),(R Z4050 u76 76),Z6200⟩,⟨(R u93 Z1493 93),Z2775,(R Z4531 u107 107),Z6536⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6932 u16 16) u80 80),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1838,Z3333,(R (R (R Z4890 u8 8) u72 72) u107 107)⟩,⟨⟨Z990,(R (R Z7457 u16 16) u80 80),Z990,Z990⟩,(R u109 Z2325 109),Z3765,(R Z5599 u102 102)⟩,⟨⟨(R Z1224 u8 8),(R Z7772 u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u49 Z2576 49),Z4138,(R (R Z6336 u16 16) u80 80)⟩,⟨(R u93 Z1528 93),Z2843,(R Z4676 u107 107),(R Z6600 u64 64)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z7244,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1936,Z3488,(R (R (R Z4973 u76 76) u87 87) u107 107)⟩,⟨⟨Z1006,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1006,Z1006⟩,(R u63 (R u45 Z2385 45) 63),Z3866,(R Z5984 u88 88)⟩,⟨Z1354,(R u113 Z2615 113),(R Z4278 u102 102),Z6408⟩,⟨(R (R Z1630 u16 16) u64 64),(R u113 Z2921 113),(R (R Z4752 u8 8) u72 72),Z6668⟩⟩,⟨⟨⟨(R (R Z590 u11 11) u16 16),(R (R Z7412 u16 16) u80 80),(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,(R u106 Z2176 106),Z3614,(R Z5139 u102 102)⟩,⟨⟨(R Z1038 u88 88),Z7516,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u113 Z2509 113),(R (R Z3990 u8 8) u72 72),(R Z6056 u88 88)⟩,⟨(R u60 Z1429 60),(R u49 Z2682 49),(R Z4382 u87 87),(R Z6472 u88 88)⟩,⟨Z1712,(R u60 Z3060 60),(R (R Z4802 u8 8) u72 72),(R (R Z6783 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6791 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1761 u102 102),(R u60 Z3068 60),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z714,(R (R Z7421 u16 16) u80 80),Z714,Z714⟩,(R u106 Z2184 106),Z3620,Z5317⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R Z7567 u88 88),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,(R u113 Z2515 113),(R (R Z4008 u8 8) u72 72),Z6080⟩,⟨(R u91 Z1441 91),Z2736,Z4427,(R (R Z6492 u64 64) u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6845,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1827,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4853 u8 8) u72 72) u107 107)⟩,⟨⟨Z907,(R (R (R Z7445 u16 16) u80 80) u104 104),Z907,Z907⟩,(R u60 Z2259 60),Z3719,Z5469⟩,⟨⟨Z1149,(R (R Z7686 u64 64) u88 88),Z1149,Z1149⟩,(R u113 Z2549 113),(R Z4079 u76 76),Z6228⟩,⟨(R u29 Z1501 29),(R Z2785 u102 102),Z4584,Z6556⟩⟩,⟨⟨⟨Z183,(R (R Z6944 u16 16) u80 80),Z183,Z183⟩,Z1853,Z3357,(R Z4906 u76 76)⟩,⟨⟨Z995,(R (R (R Z7463 u16 16) u80 80) u104 104),Z995,Z995⟩,(R u45 Z2333 45),Z3800,(R Z5721 u102 102)⟩,⟨⟨Z1321,(R Z7813 u104 104),Z1321,Z1321⟩,(R u49 Z2588 49),(R Z4155 u102 102),(R Z6356 u88 88)⟩,⟨(R u93 Z1533 93),Z2852,(R (R (R Z4735 u8 8) u72 72) u76 76),(R Z6620 u104 104)⟩⟩,⟨⟨⟨Z460,(R (R (R Z7399 u16 16) u80 80) u88 88),Z460,Z460⟩,(R u103 (R u71 Z2022 71) 103),Z3500,(R Z5019 u76 76)⟩,⟨⟨Z1018,(R Z7489 u88 88),Z1018,Z1018⟩,(R (R Z2458 u16 16) u64 64),Z3876,Z6004⟩,⟨Z1359,(R u60 Z2646 60),(R Z4314 u87 87),Z6428⟩,⟨(R (R Z1654 u88 88) u95 95),(R u60 Z2959 60),(R (R Z4758 u8 8) u72 72),Z6696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6805 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1789,(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z4820 u8 8) u72 72) u87 87) u107 107)⟩,⟨⟨(R Z722 u77 77),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u106 Z2188 106),Z3639,Z5342⟩,⟨⟨Z1111,Z7582,Z1111,Z1111⟩,(R u113 Z2521 113),(R (R (R Z4027 u8 8) u72 72) u107 107),Z6096⟩,⟨(R u29 Z1473 29),Z2750,Z4450,Z6508⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6858 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1831,Z3306,(R (R (R Z4859 u8 8) u72 72) u102 102)⟩,⟨⟨Z932,(R (R Z7449 u16 16) u80 80),Z932,Z932⟩,(R u45 Z2297 45),Z3756,(R (R Z5512 u87 87) u102 102)⟩,⟨⟨Z1202,Z7738,Z1202,Z1202⟩,(R u113 Z2553 113),(R Z4102 u76 76),(R (R Z6308 u16 16) u80 80)⟩,⟨(R u29 Z1505 29),(R u63 Z2805 63),(R Z4602 u102 102),(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R Z6979 u88 88),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,Z1860,Z3434,(R (R Z4952 u76 76) u87 87)⟩,⟨⟨Z999,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z999,Z999⟩,(R u109 (R u106 Z2356 106) 109),Z3825,(R (R Z5805 u102 102) u107 107)⟩,⟨Z1329,(R u113 Z2602 113),Z4170,Z6376⟩,⟨(R u29 Z1555 29),Z2867,(R (R (R Z4740 u8 8) u72 72) u76 76),Z6636⟩⟩,⟨⟨⟨(R u106 Z504 106),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u106 Z504 106),(R u106 Z504 106)⟩,Z2044,Z3536,(R (R Z5043 u76 76) u107 107)⟩,⟨⟨Z1025,Z7497,Z1025,Z1025⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3881,Z6020⟩,⟨(R u91 (R u75 Z1396 75) 91),Z2667,(R Z4334 u102 102),Z6444⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 (R u60 Z3000 60) 63),(R (R Z4764 u8 8) u72 72),(R (R Z6716 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6815,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1819,(R (R Z3182 u61 61) u64 64),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2212 u11 11),Z3649,(R (R Z5384 u102 102) u107 107)⟩,⟨⟨Z1128,(R Z7637 u88 88),Z1128,Z1128⟩,(R u49 Z2525 49),(R (R Z4034 u8 8) u72 72),(R Z6188 u88 88)⟩,⟨(R u93 Z1485 93),Z2762,(R Z4518 u102 102),Z6524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6863,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1835,(R (R Z3313 u124 124) u127 127),(R (R (R Z4871 u8 8) u72 72) u102 102)⟩,⟨⟨(R Z960 u27 27),(R (R Z7454 u16 16) u80 80),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u109 Z2315 109),Z3762,(R Z5549 u87 87)⟩,⟨⟨Z1210,(R Z7745 u104 104),Z1210,Z1210⟩,(R u113 Z2557 113),Z4126,(R (R Z6324 u16 16) u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z2835 u87 87) u127 127),(R Z4614 u102 102),Z6588⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z7199 u16 16) u80 80),(R Z270 u8 8),(R Z270 u8 8)⟩,(R Z1867 u104 104),Z3455,(R Z4962 u76 76)⟩,⟨⟨Z1003,(R (R Z7477 u16 16) u80 80),Z1003,Z1003⟩,(R u109 (R u106 Z2362 106) 109),Z3859,(R (R Z5972 u16 16) u80 80)⟩,⟨Z1347,(R u113 Z2612 113),Z4262,Z6392⟩,⟨(R Z1627 u16 16),(R (R Z2889 u88 88) u104 104),(R (R (R Z4746 u8 8) u72 72) u76 76),Z6656⟩⟩,⟨⟨⟨Z580,(R (R Z7409 u16 16) u80 80),Z580,Z580⟩,(R u106 Z2164 106),Z3589,(R Z5093 u102 102)⟩,⟨⟨Z1035,(R Z7506 u88 88),Z1035,Z1035⟩,(R u113 Z2506 113),Z3886,(R (R Z6044 u16 16) u80 80)⟩,⟨Z1425,(R Z2678 u124 124),Z4362,(R Z6460 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u60 Z3054 60),(R (R Z4795 u8 8) u72 72),(R (R Z6780 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6828 u64 64) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1823,Z3207,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z894,(R (R (R Z7436 u16 16) u80 80) u104 104),Z894,Z894⟩,(R u60 Z2248 60),Z3691,(R Z5427 u87 87)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7665 u88 88) u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u49 Z2529 49),(R Z4062 u76 76),(R Z6204 u104 104)⟩,⟨(R u93 Z1495 93),(R Z2781 u102 102),Z4534,(R Z6540 u104 104)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1846,Z3337,(R (R (R Z4892 u8 8) u72 72) u107 107)⟩,⟨⟨Z991,(R (R Z7459 u16 16) u80 80),Z991,Z991⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3771,(R (R Z5619 u102 102) u107 107)⟩,⟨⟨(R u93 (R u91 Z1281 91) 93),(R Z7773 u104 104),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u49 Z2577 49),Z4146,(R (R Z6340 u16 16) u80 80)⟩,⟨(R u93 Z1529 93),Z2844,(R Z4686 u107 107),(R Z6604 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z7245,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1937,Z3489,(R (R Z4975 u76 76) u87 87)⟩,⟨⟨Z1007,(R (R Z7484 u16 16) u80 80),Z1007,Z1007⟩,(R u63 (R u45 Z2394 45) 63),Z3868,Z5988⟩,⟨Z1355,(R u113 Z2616 113),(R Z4280 u102 102),Z6412⟩,⟨(R (R Z1631 u16 16) u64 64),(R u113 Z2933 113),(R (R Z4753 u8 8) u72 72),(R Z6672 u64 64)⟩⟩,⟨⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7413 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u106 Z2177 106),Z3615,(R (R Z5159 u102 102) u107 107)⟩,⟨⟨Z1039,Z7519,Z1039,Z1039⟩,(R u113 Z2510 113),(R (R (R Z3994 u8 8) u72 72) u87 87),Z6060⟩,⟨Z1430,(R u113 Z2708 113),(R Z4404 u87 87),(R Z6476 u88 88)⟩,⟨(R Z1733 u42 42),(R u60 Z3061 60),(R (R Z4803 u8 8) u72 72),(R (R Z6784 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15938 ok15938)
