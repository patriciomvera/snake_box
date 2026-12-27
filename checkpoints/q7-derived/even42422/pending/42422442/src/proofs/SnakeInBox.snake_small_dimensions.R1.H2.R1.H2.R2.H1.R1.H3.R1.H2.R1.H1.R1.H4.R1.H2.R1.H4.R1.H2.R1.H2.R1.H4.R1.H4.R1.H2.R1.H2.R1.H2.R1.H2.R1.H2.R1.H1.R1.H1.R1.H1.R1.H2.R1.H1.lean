import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420178585559972954128) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8855337980866691924032) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 76974940848136) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823917)) (node (node (lf 84122371432583) (lf 95667712540696) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 972862741059141644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352149) (lf 17181081620) (lf 14564352149) (lf 14564352149)) (lf 7986667575)) (node (node (lf 1187857) (lf 94568603549726) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1269840) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 17181802604) (lf 2056415) (lf 2056415)) (lf 3293449)) (node (node (lf 118208171548823) (lf 1835104) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 1130538758749208632) (lf 12953559197) (lf 12953559197)) (lf 15906709733) (lf 3244369))) (node (node (node (lf 1409392645) (lf 7084324422609508073488) (lf 1409392645) (lf 1409392645)) (node (lf 1324114369164197927) (lf 138553498501216) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 119310502109321) (lf 747672310303211528) (lf 119310502109321) (lf 119310502109321)) (lf 132507192058031)) (node (node (lf 13624254603) (lf 138548666662936) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 747682759824424974) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 17181212708) (lf 48934106488855) (lf 48934106488855)) (lf 7047159865)) (node (node (lf 1204243) (lf 95668115193886) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 1130504672546062372) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 882806687403638840) (lf 15101304989) (lf 15101304989)) (lf 3522845)) (node (node (lf 1253401) (lf 9297978762848117375020) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 1130538759554515012) (lf 12953575599) (lf 12953575599)) (lf 7986864231) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 9297978747454954586128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1130512367248523272) (lf 11745452171) (lf 11745452171)) (node (lf 7315431437) (lf 78074720927756) (lf 7315431437) (lf 7315431437)) (lf 132507192107241)) (node (node (lf 86321394720901) (lf 6641602571436743295004) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 738675560972320788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 17181376568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085)) (node (node (lf 10182836931262867980292) (lf 98967589650476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499763) (lf 140748495478820) (lf 499763) (lf 499763)) (node (lf 53332555800657) (lf 1153040265150922822) (lf 53332555800657) (lf 53332555800657)) (lf 3178801)) (node (node (lf 119307280490633) (lf 98967723868206) (lf 119307280490633) (lf 119307280490633)) (node (lf 1459221259681832964) (lf 140754334302278) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 9076870068535266164902) (lf 3449251))) (node (node (node (lf 10134610055) (lf 8855139800492854706200) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 698139315498287116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223433) (lf 130851414065166) (lf 6510223433) (lf 6510223433)) (lf 9224480056519836713138)) (node (node (lf 96216999387275) (lf 9297978754052024352796) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 747682760361295894) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564270233) (lf 15570108496) (lf 14564270233) (lf 14564270233)) (lf 1157563658807279808)) (node (node (lf 12147990677) (lf 138550545711156) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 1107976778201088038) (lf 2056363) (lf 2056363)) (lf 1925349) (lf 3522881)) (node (node (lf 10478164998020038606868) (lf 7896071253637961613364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14430036103) (lf 1130537661385048152) (lf 14430036103) (lf 14430036103)) (lf 15906726059) (lf 7084234350616960499728)))) (node (node (node (node (lf 1106053) (lf 9297870661063897497616) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608644) (lf 9298122889031309770816) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57730333810761) (lf 8707529810309797806088) (lf 57730333810761) (lf 57730333810761)) (lf 9298240007368016167084)) (node (node (lf 110510650499205) (lf 7084369463003828371480) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583686701) (lf 1130533258238197772) (lf 7583686701) (lf 7583686701)) (node (lf 16443449541) (lf 101165136543766) (lf 16443449541) (lf 16443449541)) (lf 135805928259766)) (node (node (lf 44531361898505) (lf 105563719991326) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322647) (lf 16846225512) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728667) (lf 17181868148) (lf 1728667) (lf 1728667)) (lf 3211535)) (node (node (lf 100615985488019) (lf 6715398563727063498796) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 107762542051396) (lf 16980091061) (lf 16980091061)) (lf 16443613413) (lf 3375457))) (node (node (node (lf 4630683653) (lf 94567664025616) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 698136016694919176) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 8707745983091911983112) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080995317913796782)) (node (node (lf 1155085) (lf 7379409283991684235292) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 85221681266702) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 127554489745446) (lf 119311441748167) (lf 119311441748167)) (lf 1693418338057388088)) (node (node (lf 12013707411) (lf 100066161770526) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1130512369127571492) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1044936275599687736) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 31337759285257) (lf 8855301941074556616748) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 972886381565771846) (lf 12819226783) (lf 12819226783)) (lf 7986798631) (lf 3244397))) (node (node (node (lf 2617319431) (lf 9298023783451228373008) (lf 2617319431) (lf 2617319431)) (node (lf 3020201997) (lf 1130522262853320712) (lf 3020201997) (lf 3020201997)) (node (lf 16040681671) (lf 118756651761676) (lf 16040681671) (lf 16040681671)) (lf 1153054011731837160)) (node (node (lf 6346382602072256233604) (lf 7895981168451274506268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 99517816152213) (lf 1130504671472320532) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 129755526299716) (lf 53332287348761) (lf 53332287348761)) (lf 9445872513900345000124)) (node (node (lf 10268876947) (lf 131952938975276) (lf 10268876947) (lf 10268876947)) (node (lf 1548467) (lf 1130512369261789222) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 140751984590928) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391797)) (node (node (lf 972861642219094152) (lf 7379562416274619760686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125357748953220) (lf 138004279394384) (lf 125357748953220) (lf 125357748953220)) (lf 13282160193960349040712) (lf 3375485))) (node (node (node (lf 13355901063) (lf 8855148807692109463576) (lf 13355901063) (lf 13355901063)) (node (lf 3154468879) (lf 16845471756) (lf 3154468879) (lf 3154468879)) (node (lf 6510223377) (lf 828740402130911246) (lf 6510223377) (lf 6510223377)) (lf 8389566565)) (node (node (lf 9731956871) (lf 8855301932278463594524) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 85222218137622) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 16509747280) (lf 761939) (lf 761939)) (lf 3219847)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575925) (lf 1130511270958104632) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3227973)) (node (node (lf 990895282651873428) (lf 9298239976024551850036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453701) (lf 1130534363923857512) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 138551351017536) (lf 98967590576260) (lf 98967590576260)) (node (lf 99135754527527676485877828) (lf 9127460872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135039063399366828)) (node (node (lf 7379382255801213173892) (lf 105563317338136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362444817) (lf 1130537656284774412) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269854691524) (lf 135249997512726) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7986913385)) (node (node (lf 5435957261) (lf 1294366) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 16846274670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 882796791798988838) (lf 794717) (lf 794717)) (lf 3211543)) (node (node (lf 118209782210711) (lf 95669054717996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 1044942876092203076) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 3490145))) (node (node (node (lf 11074084997) (lf 9297942718657935556624) (lf 11074084997) (lf 11074084997)) (node (lf 126455515504774) (lf 1130493675550572552) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044953874296242312) (lf 1071931485487497224) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856913489)) (node (node (lf 3020038157) (lf 98966515908636) (lf 3020038157) (lf 3020038157)) (node (lf 1089971177462849682) (lf 1130531059349127182) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804250415255) (lf 107764488110136) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719513) (lf 1062939682415673380) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321431) (lf 140749837041720) (lf 15101321431) (lf 15101321431)) (lf 3309861)) (node (node (lf 10330573028832560988168) (lf 9298059827641410191404) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197744825) (lf 1130533262130511942) (lf 141300197744825) (lf 141300197744825)) (lf 15638257863) (lf 3309935))) (node (node (node (lf 4764852231) (lf 109960827043856) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 1071941932593037320) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 135249326424076) (lf 16040648847) (lf 16040648847)) (lf 140753663541480)) (node (node (lf 774704907278172292) (lf 6715398554930970476572) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447573) (lf 85222083919892) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288921) (lf 13288210502) (lf 6510288921) (lf 6510288921)) (lf 141304224686273)) (node (node (lf 86321931657349) (lf 105564793733166) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 1130522264866586662) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 1071986461069115472) (lf 141302345474265) (lf 141302345474265)) (lf 3506487)) (node (node (lf 972878684850651272) (lf 109962840309806) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1468220762355195910) (lf 134150821412944) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 131957033582820) (lf 3473789))) (node (node (node (lf 13745036271621) (lf 105563317338136) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049777679) (lf 1130494775330652172) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 140747018469390) (lf 1761491) (lf 1761491)) (lf 139104664576181)) (node (node (lf 96217938911371) (lf 109961632350236) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 16845668388) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007699) (lf 134154915053656) (lf 1007699) (lf 1007699)) (lf 3350935)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 972878682836893752) (lf 4094074925) (lf 4094074925)) (lf 7852597349) (lf 3211591)) (node (node (lf 10551960965571011592206) (lf 8855301946572114755638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933703852103) (lf 1130537662727225452) (lf 48933703852103) (lf 48933703852103)) (lf 68727060930605) (lf 6420169578360718196752)))) (node (node (node (node (lf 872488965) (lf 1179664) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049348) (lf 9298239994716249522262) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107668906183) (lf 130851011411976) (lf 128107668906183) (lf 128107668906183)) (lf 13503521126143666995246)) (node (node (lf 900803498022609028) (lf 9298122867041077215256) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1369155862459154448) (lf 698140415144149006) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1098999269451923604) (lf 1062931982679932950) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986683961)) (node (node (lf 79724123619464) (lf 7895981169550786134046) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 2097307) (lf 1515577) (lf 1515577)) (node (lf 761885) (lf 1071947978161913894) (lf 761885) (lf 761885)) (lf 3391773)) (node (node (lf 7896026205551489900690) (lf 8855247897879028072492) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309039) (lf 1130534361507938372) (lf 4228309039) (lf 4228309039)) (lf 7449944167) (lf 3309923))) (node (node (node (lf 13221601413) (lf 7379508356586416799760) (lf 13221601413) (lf 13221601413)) (node (lf 7181033515) (lf 1130504670667014152) (lf 7181033515) (lf 7181033515)) (node (lf 1663115) (lf 8707908112678497615880) (lf 1663115) (lf 1663115)) (lf 7584194665)) (node (node (lf 80999653353768227677749252) (lf 131951865233436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864357) (lf 1098963530759962638) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 127555697705016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675347548)) (node (node (lf 29139004497941) (lf 9298239963929923944478) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717040857240) (lf 1098968479434702884) (lf 101717040857240) (lf 101717040857240)) (node (lf 14967038111) (lf 140750642348100) (lf 14967038111) (lf 14967038111)) (lf 3227943)) (node (node (lf 101715094462601) (lf 123156845821996) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922748) (lf 1130537660177088582) (lf 140750441922748) (lf 140750441922748)) (lf 16040911015) (lf 3252619))) (node (node (node (lf 9597689991) (lf 5829873772398985314328) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 1107970729612066824) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 1153040261258608652) (lf 130855441318030) (lf 130855441318030)) (lf 16443662515)) (node (node (lf 25840603750411) (lf 95667980976156) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 1130537656821645332) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 130855172161606) (lf 123709622509721) (lf 123709622509721)) (lf 141304157569216)) (node (node (lf 10268876933) (lf 1425454) (lf 10268876933) (lf 10268876933)) (node (lf 1466539) (lf 1071947981182058534) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 9003074085033454960744) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 1302683) (lf 7084369478396991160372) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 17181139024) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 83572547584016))) (node (node (node (lf 9740205138888510980100) (lf 7084324427007554584600) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855780147877691534) (lf 891797947766325260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 9932767252) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 10671480967) (lf 123155772080156) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957911) (lf 13154607172) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 130857453863016) (lf 2056413) (lf 2056413)) (lf 3547567)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 1071957876786708536) (lf 8389107757) (lf 8389107757)) (lf 7315693605) (lf 3457353)) (node (node (lf 999886538786652302) (lf 117659958689846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933166964745) (lf 1108016360619688046) (lf 48933166964745) (lf 48933166964745)) (lf 139104396091627) (lf 9297861653864642740240))))) (node (node (node (node (node (lf 90117) (lf 6641539514444890226704) (lf 90117) (lf 90117)) (node (lf 1315079681447600132) (lf 9298059838636526469184) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57730333745221) (lf 78074452492296) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091565)) (node (node (lf 110510650499207) (lf 6715425574329711493144) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 1044920335097200652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 1044916484390387732) (lf 14832836805) (lf 14832836805)) (lf 135805995245751)) (node (node (lf 9346855575561) (lf 95668115193886) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 2056272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 135255903092846) (lf 1826971) (lf 1826971)) (lf 3326217)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980123837) (lf 140749837656120) (lf 16980123837) (lf 16980123837)) (lf 16443580645) (lf 3424599))) (node (node (node (lf 2483134469) (lf 7379472327789397770256) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368627269638) (lf 138554572243056) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 128106595131529) (lf 8707610875103090622472) (lf 128106595131529) (lf 128106595131529)) (lf 16175194287)) (node (node (lf 11476787339) (lf 86871887822876) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158069854226) (lf 882790748645785614) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426915254295) (lf 107763280150566) (lf 65426915254295) (lf 65426915254295)) (lf 1693418338862825560)) (node (node (lf 1543675923) (lf 9297969747952281223198) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 882795697320525860) (lf 3825655833) (lf 3825655833)) (node (lf 2072797) (lf 891813886658396216) (lf 2072797) (lf 2072797)) (lf 3359007)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 140750642962500) (lf 12953575583) (lf 12953575583)) (lf 7449927751) (lf 3309929))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 85221278613512) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285802479684) (lf 91268860657676) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 141303419363565)) (node (node (lf 95117487743109) (lf 6715389547731715719196) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 1130493676355878932) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 108864805060676) (lf 1777753) (lf 1777753)) (lf 141304224653533)) (node (node (lf 10182836931263069331460) (lf 100067101294636) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516147) (lf 1130504672680280102) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1062968266563715152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569)) (node (node (lf 119309428007061) (lf 7084369475098456277038) (lf 119309428007061) (lf 119309428007061)) (node (lf 15369576645) (lf 118757658394704) (lf 15369576645) (lf 15369576645)) (lf 1908841) (lf 3539321))) (node (node (node (lf 11208351879) (lf 9297861658262689251352) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 1130484879725854732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965257) (lf 135249460641806) (lf 7583965257) (lf 7583965257)) (lf 2007157)) (node (node (lf 9731956875) (lf 100066027552796) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 882790749182656534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622395033) (lf 15838576720) (lf 123709622395033) (lf 123709622395033)) (lf 3162371)) (node (node (lf 12147925125) (lf 1474612) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 1130538757541249062) (lf 2056347) (lf 2056347)) (lf 1990885) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 105565196386356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503777927) (lf 1130538760896692312) (lf 15503777927) (lf 15503777927)) (lf 16040943819) (lf 7379382255796850196496)))) (node (node (node (node (lf 1138821) (lf 86871082516496) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 117660629778496) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 101164197019656) (lf 48933703852041) (lf 48933703852041)) (lf 1080994218402152620)) (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362461201) (lf 1071941932861472780) (lf 4362461201) (lf 4362461201)) (node (lf 14564237461) (lf 108861718052886) (lf 14564237461) (lf 14564237461)) (lf 135805928128694)) (node (node (lf 5435957263) (lf 109961766567966) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 15838961772) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 17181884534) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 118208171532435) (lf 7084333445201925619756) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 138001863278660) (lf 12684992669) (lf 12684992669)) (lf 15906676933) (lf 3408225))) (node (node (node (lf 4630814725) (lf 7084333429808762830864) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 10402988040) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 9076680864566774104072) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1974385)) (node (node (lf 1946263563) (lf 9297870667660967264284) (lf 1946263563) (lf 1946263563)) (node (lf 12282388627) (lf 137998239399950) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 130853024677926) (lf 122610110881991) (lf 122610110881991)) (lf 1693417238545760312)) (node (node (lf 14161191059) (lf 7379562407478526738462) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 972867689868099620) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 1062950674377605176) (lf 6510338135) (lf 6510338135)) (lf 3178789)) (node (node (lf 48929945329673) (lf 9298023798844391161900) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144030826654) (lf 1130522267014070342) (lf 864796144030826654) (lf 864796144030826654)) (lf 6912794663) (lf 3162479))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 1044920334828765192) (lf 7315234853) (lf 7315234853)) (node (lf 13624729743) (lf 127552744914956) (lf 13624729743) (lf 13624729743)) (lf 1153054011731837160)) (node (node (lf 702640716170477700) (lf 8855211860285916020764) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573477) (lf 882790749048438804) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401625) (lf 134153572876356) (lf 5973401625) (lf 5973401625)) (lf 9445872513899808129212)) (node (node (lf 99516339626131) (lf 138550008840236) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 91269867634726) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 1062977062656868432) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424565)) (node (node (lf 972878684850667668) (lf 7896071250339426730030) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 138004547862608) (lf 1630279) (lf 1630279)) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 13356032135) (lf 9297870665461944008728) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 738675560435449868) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 9076626824669780443150) (lf 62128917192777) (lf 62128917192777)) (lf 8389566517)) (node (node (lf 96217938927759) (lf 9298023790048298139676) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796951) (lf 137998776270870) (lf 31339772796951) (lf 31339772796951)) (node (lf 778315) (lf 2097232) (lf 778315) (lf 778315)) (lf 3260675)) (node (node (lf 30238650343447) (lf 1490998) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575917) (lf 891813891691561016) (lf 4362575917) (lf 4362575917)) (lf 133056612319460) (lf 3293509)) (node (node (lf 990895282651873420) (lf 131953475846196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166964805) (lf 1130537662458789992) (lf 48933166964805) (lf 48933166964805)) (lf 7584194667) (lf 5829873768000938803216)))) (node (node (node (node (lf 1204363) (lf 109960827043856) (lf 1204363) (lf 1204363)) (node (lf 125356406571173) (lf 117661166649416) (lf 125356406571173) (lf 125356406571173)) (node (lf 119310502125765) (lf 118756383326216) (lf 119310502125765) (lf 119310502125765)) (lf 1957999)) (node (node (lf 900799099506311300) (lf 7896107267041817853976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583834157) (lf 1107970729880502284) (lf 7583834157) (lf 7583834157)) (node (lf 990910679371776148) (lf 17181098006) (lf 990910679371776148) (lf 990910679371776148)) (lf 7986913369)) (node (node (lf 5435957257) (lf 6641602572536254922782) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 16846323828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 891803991053746214) (lf 8389402717) (lf 8389402717)) (lf 3408153)) (node (node (lf 118209782145159) (lf 6715425585324827770924) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 1130531062973005892) (lf 4362592311) (lf 4362592311)) (lf 15369543845) (lf 3514795))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375686) (lf 747682759421771784) (lf 126456052375686) (lf 126456052375686)) (node (lf 1663051) (lf 1107960283043332104) (lf 1663051) (lf 1663051)) (lf 7584211049)) (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (node (lf 1482805) (lf 1130533258372415502) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 108863999754296) (lf 135804116164807) (lf 135804116164807)) (lf 2056435)) (node (node (lf 1220629) (lf 9298059819944828796958) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 1130533259848810532) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 1062957271447371844) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 10330573028832560971784) (lf 109962706092076) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624304824) (lf 1071965573368102982) (lf 106115624304824) (lf 106115624304824)) (lf 15638257831) (lf 3342703))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 1130534357481406472) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845455) (lf 17181016076) (lf 16040845455) (lf 16040845455)) (lf 7986913395)) (node (node (lf 774704907479523460) (lf 7084333436405832597532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716973625493) (lf 137998642053140) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 118760544075846) (lf 15101272279) (lf 15101272279)) (lf 141304224555201)) (node (node (lf 99516339658901) (lf 109962840309806) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 1044926383417786406) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 1099008059235991632) (lf 123709958095064) (lf 123709958095064)) (lf 3359035)) (node (node (lf 237595) (lf 117659421818926) (lf 237595) (lf 237595)) (node (lf 1468229558448218118) (lf 138005084799056) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 128108541542600) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384971407) (lf 828747552983023628) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990867) (lf 8707908115977032499214) (lf 1990867) (lf 1990867)) (lf 16443662517)) (node (node (lf 10671480971) (lf 8855401011470265925660) (lf 10671480971) (lf 10671480971)) (node (lf 93694038668630720082395158) (lf 11141341222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 135254426697816) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 47832447049751) (lf 1572928) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 1130522266074546232) (lf 4094074909) (lf 4094074909)) (lf 7047258181) (lf 3227975)) (node (node (lf 10551960982613777399830) (lf 9298023804341949300790) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874311) (lf 140754334613612) (lf 57729796874311) (lf 57729796874311)) (lf 7584194605) (lf 6641530507245635469328)))) (node (node (node (node (lf 1409359877) (lf 6420241635954756255760) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 135249057988616) (lf 119310502125705) (lf 119310502125705)) (lf 16175194347)) (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (node (lf 1369155863667130384) (lf 10403037198) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1098999269854576788) (lf 11006509092) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 7852597337)) (node (node (lf 9731948684) (lf 8855211861385427648542) (lf 9731948684) (lf 9731948684)) (node (lf 35737953558581) (lf 2097403) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 140748629082150) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 7896026202252887867526) (lf 9297969755648862617644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 1098986071620747332) (lf 4228309023) (lf 4228309023)) (lf 7986815079) (lf 3342691))) (node (node (node (lf 11074183301) (lf 9297969740255699828752) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 882790748243132424) (lf 11745468587) (lf 11745468587)) (node (lf 7315529797) (lf 9076842994153359736840) (lf 7315529797) (lf 7315529797)) (lf 7584194641)) (node (node (lf 86321394720907) (lf 138548935098396) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 1107970730014720014) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 129754720993336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347516)) (node (node (lf 29139004465157) (lf 131951999451166) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565532897432) (lf 1130537657895387172) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826975) (lf 9076843027138708570180) (lf 1826975) (lf 1826975)) (lf 3260711)) (node (node (lf 119307280507017) (lf 9298239971626505338924) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441922744) (lf 1107994370387132486) (lf 140750441922744) (lf 140750441922744)) (lf 16577781959) (lf 3375481))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 1130538755527983112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 91268994875406) (lf 130856783528078) (lf 130856783528078)) (lf 16577880275)) (node (node (lf 25840603750407) (lf 8855247889082935050268) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 10403102742) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 135253218738246) (lf 119311441666201) (lf 119311441666201)) (lf 141304157438144)) (node (node (lf 12147957909) (lf 105565196386356) (lf 12147957909) (lf 12147957909)) (node (lf 1466523) (lf 1130534359494672422) (lf 1466523) (lf 1466523)) (lf 876645) (lf 3375425)) (node (node (lf 1269907) (lf 7379517383576880857140) (lf 1269907) (lf 1269907)) (node (lf 13490512007) (lf 17181925456) (lf 13490512007) (lf 13490512007)) (lf 109412288176133265261412394) (lf 6346364587667236257808))) (node (node (node (lf 9740205143286557491204) (lf 7895981166252251250712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 1130512367516958732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 127553281785876) (lf 16309182611) (lf 16309182611)) (lf 16443547829)) (node (node (lf 11745222791) (lf 9298239962830412316700) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 16845930564) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 134155988795496) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 1130534360702631992) (lf 8389107741) (lf 8389107741)) (lf 7852564549) (lf 3391821)) (node (node (lf 999903581552459926) (lf 9298239977124063477814) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 1130538762373087342) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873069) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 6715326490739862650896) (lf 155653) (lf 155653)) (node (lf 1315106069726666756) (lf 109964048269376) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 48933166948361) (lf 8707502788712033533960) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590573)) (node (node (lf 110511187370119) (lf 7084360455804573614104) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362461229) (lf 1130531059214909452) (lf 4362461229) (lf 4362461229)) (node (lf 16443482329) (lf 1062930883168305172) (lf 16443482329) (lf 16443482329)) (lf 135805189939383)) (node (node (lf 1140973581) (lf 98966650126366) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 16846094424) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 17181818990) (lf 1728715) (lf 1728715)) (lf 3195149)) (node (node (lf 118207768879239) (lf 1966192) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058221) (lf 891820488761327684) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 3490135))) (node (node (node (lf 4630618117) (lf 8855211853688846254096) (lf 4630618117) (lf 4630618117)) (node (lf 1324114369164140550) (lf 698134917183275016) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128107668906121) (lf 828737103596027912) (lf 128107668906121) (lf 128107668906121)) (lf 16040943791)) (node (node (lf 13624270987) (lf 6346391615862070296604) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 891797947900542990) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 11140726822) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338862825528)) (node (node (lf 3422740499) (lf 98966650126366) (lf 3422740499) (lf 3422740499)) (node (lf 35737953542169) (lf 1130511269615927332) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810589) (lf 9002902921859335503928) (lf 1810589) (lf 1810589)) (lf 3408159)) (node (node (lf 31337759301653) (lf 7379562415175108132908) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 108862053679174) (lf 12819292335) (lf 12819292335)) (lf 7449927719) (lf 3342697))) (node (node (node (lf 1006706695) (lf 7379562399781945344016) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981860438154) (lf 137997836746760) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12249124504285802479628) (lf 107761535320076) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 141303419363561)) (node (node (lf 95118293082253) (lf 7084324429206577840156) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740181) (lf 747682760227078164) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 13153992772) (lf 53332287348809) (lf 53332287348809)) (lf 141304224653501)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558540946620442) (lf 882796796832153638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 1071975465952673872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244337)) (node (node (lf 119309428007049) (lf 7379517380278345973806) (lf 119309428007049) (lf 119309428007049)) (node (lf 13490495621) (lf 138003205521488) (lf 13490495621) (lf 13490495621)) (lf 7584161895) (lf 3187075))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 698140415009931276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436416017) (lf 17181032462) (lf 5436416017) (lf 5436416017)) (lf 8389566579)) (node (node (lf 87420906365063) (lf 7379562406379015110684) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 891797948437413910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 15972810832) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150015983770) (lf 140748629696550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925351) (lf 3178821)) (node (node (lf 846763051944411276) (lf 109963242962996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789254) (lf 1130533264412213352) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040943787) (lf 7895891089861657165840)))) (node (node (node (node (lf 1204357) (lf 94567664025616) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9298239982621621616704) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 107761266884616) (lf 57729796874249) (lf 57729796874249)) (lf 1135039063399415980)) (node (node (lf 110511187435657) (lf 8855301930079440338968) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583834159) (lf 1130534357749841932) (lf 7583834159) (lf 7583834159)) (node (lf 16443449493) (lf 10066984982) (lf 16443449493) (lf 16443449493)) (lf 1112522164304265398)) (node (node (lf 1140957193) (lf 131951999451166) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 16846258284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 8707908128071660404772) (lf 1663131) (lf 1663131)) (lf 3195157)) (node (node (lf 100615985488007) (lf 7379481350381815316524) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 972885282054144068) (lf 16980091053) (lf 16980091053)) (lf 15906676901) (lf 3440993))) (node (node (node (lf 9463472261) (lf 7379481334988652527632) (lf 9463472261) (lf 9463472261)) (node (lf 100067236438150) (lf 16845438984) (lf 100067236438150) (lf 100067236438150)) (node (lf 8560262138234951729288) (lf 8707754990291166740488) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856946281)) (node (node (lf 24740957921293) (lf 86871887822876) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 972862741193359374) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 135251071254566) (lf 135804250415303) (lf 135804250415303)) (lf 1024123)) (node (node (lf 12013723795) (lf 8855301933377975222302) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1044925283906158628) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 1098979471933440056) (lf 6510338079) (lf 6510338079)) (lf 3195173)) (node (node (lf 48932092846089) (lf 105564659515436) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 1044943975603830854) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3244399))) (node (node (node (lf 1543626759) (lf 8855337954478412857360) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 1130531058946473992) (lf 7315234829) (lf 7315234829)) (node (lf 16040681615) (lf 129751768203276) (lf 16040681615) (lf 16040681615)) (lf 132507124990184)) (node (node (lf 774698310208405636) (lf 9297933718055750565916) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 891797948303196180) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 135253084520516) (lf 6510288969) (lf 6510288969)) (lf 9335178535360133824700)) (node (node (lf 10537312403) (lf 1409068) (lf 10537312403) (lf 10537312403)) (node (lf 1548443) (lf 137999850012710) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 1071984262045827152) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359031)) (node (node (lf 7969822186296669536392) (lf 8855301942174068244526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 56630687899719) (lf 130852286480464) (lf 56630687899719) (lf 56630687899719)) (lf 132506789388489) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 86871619387416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449468967) (lf 1130493675819008012) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192721) (lf 1062927584633421838) (lf 62128917192721) (lf 62128917192721)) (lf 7852564533)) (node (node (lf 10671497359) (lf 105563585773596) (lf 10671497359) (lf 10671497359)) (node (lf 31339772698647) (lf 1071941933532561430) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 127557845188696) (lf 1007711) (lf 1007711)) (lf 3293443)) (node (node (lf 47830836387863) (lf 109964048269376) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 1130512370469748792) (lf 4362575901) (lf 4362575901)) (lf 1876069) (lf 3342661)) (node (node (lf 8117414155484147122316) (lf 138550545711156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 1130538761970434152) (lf 57729259987013) (lf 57729259987013)) (lf 8389501035) (lf 85771570872336)))) (node (node (node (node (lf 80273610948740) (lf 131951059927056) (lf 80273610948740) (lf 80273610948740)) (node (lf 125355869642884) (lf 131954818023496) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595147973) (lf 127552476479496) (lf 128106595147973) (lf 128106595147973)) (lf 62129856929839)) (node (node (lf 900803497552822404) (lf 109961363914776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583670289) (lf 1130538755796418572) (lf 7583670289) (lf 7583670289)) (node (lf 1098999269854691476) (lf 9076626829067826954262) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 7986815065)) (node (node (lf 79724190736521) (lf 6715389548831227346974) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 16510050422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 972868784883367974) (lf 6510321693) (lf 6510321693)) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 7084360466799689891884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 1130533261996294212) (lf 4362592303) (lf 4362592303)) (lf 9003074085041038983332) (lf 3539297))) (node (node (node (lf 10000375941) (lf 6715425569931664982032) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1130494775062216712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 876619) (lf 8707836055084459556872) (lf 876619) (lf 876619)) (lf 7584211025)) (node (node (lf 1946263557) (lf 105563585773596) (lf 1946263557) (lf 1946263557)) (node (lf 64325255864371) (lf 1071941932995690510) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 12348686392) (lf 135804116066455) (lf 135804116066455)) (lf 2056427)) (node (node (lf 15944596496403) (lf 109961766567966) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565532897460) (lf 1071946881670430756) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321375) (lf 1071964470836330564) (lf 15101321375) (lf 15101321375)) (lf 3162407)) (node (node (lf 84122774184073) (lf 9298122878036193493036) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 1130534361642156102) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577847527) (lf 3457393))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125901) (lf 1098963530357309448) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783528134) (lf 738667310071709708) (lf 130856783528134) (lf 130856783528134)) (lf 7852679219)) (node (node (lf 1171471) (lf 7379481341585722294300) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1130533258775068692) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 127556637229126) (lf 14564384969) (lf 14564384969)) (lf 141303419248833)) (node (node (lf 10537345173) (lf 131953073193006) (lf 10537345173) (lf 10537345173)) (node (lf 1564827) (lf 1130531060959739942) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 8707908156658962727000) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391803)) (node (node (lf 253979) (lf 131953073193006) (lf 253979) (lf 253979)) (node (lf 12027736550504451858438) (lf 135250333057104) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 131957033582792) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 131951596797976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131404458746023) (lf 1130504670935449612) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728659) (lf 101165002326036) (lf 1728659) (lf 1728659)) (lf 16980549861)) (node (node (lf 11745222795) (lf 9298122869240100470812) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 16845684774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 17181638744) (lf 1810643) (lf 1810643)) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 117661166649416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107765) (lf 1130531062167699512) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 3293511)) (node (node (lf 10551960982613777399822) (lf 105565330604086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453641) (lf 1099009161364930670) (lf 44535120453641) (lf 44535120453641)) (lf 8389500973) (lf 7084252365015470014480)))) (node (node (node (node (lf 2483101701) (lf 6641602564839673528336) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 138552827412566) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147913) (lf 17180983304) (lf 128106595147913) (lf 128106595147913)) (lf 132507192090799)) (node (node (lf 1006739467) (lf 9298239960631389061144) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667114000) (lf 738675560569667598) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1761367) (lf 127554355527716) (lf 1761367) (lf 1761367)) (lf 7852597305)) (node (node (lf 9731948680) (lf 94568603549726) (lf 9731948680) (lf 9731948680)) (node (lf 3825655861) (lf 747687708499165220) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 1153040263003439142) (lf 1843421) (lf 1843421)) (lf 3473693)) (node (node (lf 7896026205551489900678) (lf 98967589650476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 1130537660042870852) (lf 4228243487) (lf 4228243487)) (lf 7047274567) (lf 3178857))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 1130511267736879112) (lf 11611234443) (lf 11611234443)) (node (lf 5436383245) (lf 8781713103371979554824) (lf 5436383245) (lf 5436383245)) (lf 7584161873)) (node (node (lf 95117487743115) (lf 1277980) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 698140415546802196) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 134152767569976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675216444)) (node (node (lf 10182836931263069331474) (lf 138549069316126) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 105565532881048) (lf 1107975678689460260) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843297) (lf 1062958370958999622) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 119309428007063) (lf 131952938975276) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441906360) (lf 1130538759688732742) (lf 140750441906360) (lf 140750441906360)) (lf 16577781927) (lf 3408249))) (node (node (node (lf 11208302727) (lf 7084252369413516525592) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 140747891343368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783495310) (lf 101164599672846) (lf 130856783495310) (lf 130856783495310)) (lf 16577880243)) (node (node (lf 9961448974183116652550) (lf 98966515908636) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 16845553686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272265) (lf 17181491270) (lf 15101272265) (lf 15101272265)) (lf 1157563658807279808)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 1098969578946330662) (lf 2056371) (lf 2056371)) (lf 1594336947366314084) (lf 3408193)) (node (node (lf 1269899) (lf 100067638165556) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 1130531064315183192) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 6420151563962208682000))) (node (node (node (lf 9740205143287027277830) (lf 8855211858086892765208) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1071952929991475342) (lf 85221547048972) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352197) (lf 129752305074196) (lf 14564352197) (lf 14564352197)) (lf 1135041812513980596)) (node (node (lf 11745353871) (lf 131951865233436) (lf 11745353871) (lf 11745353871)) (node (lf 105015777091751) (lf 13288824902) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 135255500439656) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 87421443301511) (lf 1638472) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 1098979474550980664) (lf 12953559221) (lf 12953559221)) (lf 7852564517) (lf 3457357)) (node (node (lf 999903581552459918) (lf 131953610063926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933703852101) (lf 140753461534830) (lf 48933703852101) (lf 48933703852101)) (lf 139104127639725) (lf 86871082516496))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084261372214724771856) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106070263537668) (lf 8855401031261475225664) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729259970569) (lf 81372987424776) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399416036)) (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485265) (lf 1062934733606715404) (lf 3154485265) (lf 3154485265)) (node (lf 14832836757) (lf 8707908119275567382548) (lf 14832836757) (lf 14832836757)) (lf 135805928259798)) (node (node (lf 1140973577) (lf 100066161770526) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418967) (lf 15570526312) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 135256305746036) (lf 2056403) (lf 2056403)) (lf 3162383)) (node (node (lf 118209782161559) (lf 2064508) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 1130512371275055172) (lf 12685058205) (lf 12685058205)) (lf 15638241445) (lf 3318163))) (node (node (node (lf 2483200005) (lf 9297933711458680799248) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 1130480481410842632) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1044953874296258756) (lf 882780299124572168) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040911023)) (node (node (lf 7453250302387237781643) (lf 7084261378811794538524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1130512367651176462) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 118758396592166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338862694456)) (node (node (lf 10134659219) (lf 8855256897381701435422) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 891802896575283236) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 9076689898154307928120) (lf 16980353181) (lf 16980353181)) (lf 3440927)) (node (node (lf 48929945346057) (lf 7896071249239915102252) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 138001997496390) (lf 12819292319) (lf 12819292319)) (lf 7986798663) (lf 3359083))) (node (node (node (lf 1543577607) (lf 8855301925681393827856) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 972862740790706184) (lf 1417261) (lf 1417261)) (node (lf 12249124504285399777292) (lf 9395896332) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 141303419347177)) (node (node (lf 95118293049477) (lf 7379472334386467536924) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025331) (lf 1130494775867523092) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288983) (lf 127556503011396) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345131196)) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 891803996086911014) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 1108004263508508752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195187)) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907571875973) (lf 127553751547984) (lf 125907571875973) (lf 125907571875973)) (lf 7584161865) (lf 3219847))) (node (node (node (lf 11208417415) (lf 6346391613663047041048) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 10403020812) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 747675608838094862) (lf 7584096337) (lf 7584096337)) (lf 7852679221)) (node (node (lf 96216999387271) (lf 7896071240443822080028) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 1130512368188047382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 16375513168) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 882806692436803640) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3195205)) (node (node (lf 990878240020267148) (lf 117659824472116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1071984265065775208) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 9297843639466133225488)))) (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 131954281152576) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 108860778528776) (lf 57730333745161) (lf 57730333745161)) (lf 1135037413930598572)) (node (node (lf 684626317392527492) (lf 9298023787849274884120) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583686673) (lf 1098963530625744908) (lf 7583686673) (lf 7583686673)) (node (lf 16443285653) (lf 129752439291926) (lf 16443285653) (lf 16443285653)) (lf 135805122822326)) (node (node (lf 44531361882121) (lf 138549069316126) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 15973179502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 828753596270444582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277077)) (node (node (lf 118208171532423) (lf 8855220876281263800364) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 1130522266879852612) (lf 16980091037) (lf 16980091037)) (lf 16443547845) (lf 3473761))) (node (node (node (lf 10000343173) (lf 8855220860888101011472) (lf 10000343173) (lf 10000343173)) (node (lf 126456052433063) (lf 738675560167014408) (lf 126456052433063) (lf 126456052433063)) (node (lf 1044953874296258696) (lf 1062924286098538504) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584211053)) (node (node (lf 1946296333) (lf 94568469331996) (lf 1946296333) (lf 1946296333)) (node (lf 16308920467) (lf 1044920335231418382) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 17181229094) (lf 119311441649815) (lf 119311441649815)) (lf 1007723)) (node (node (lf 14161207443) (lf 9298023791147809767454) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 1130531060825522212) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054815) (lf 1107986671322398776) (lf 6376054815) (lf 6376054815)) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 8855337969871575646252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702584) (lf 1130531063107223622) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577798375) (lf 3285391))) (node (node (node (lf 2617368583) (lf 9298059812248247402512) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1130533257969762312) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966907023) (lf 130851279847436) (lf 14966907023) (lf 14966907023)) (lf 140753663541484)) (node (node (lf 774704907479523466) (lf 94568469331996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103916265447589) (lf 1130512368053829652) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287234073) (lf 17181474884) (lf 53332287234073) (lf 53332287234073)) (lf 141304224686305)) (node (node (lf 12147925139) (lf 98967723868206) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 972868789379727398) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 1108013059601662032) (lf 141302345490649) (lf 141302345490649)) (lf 3408183)) (node (node (lf 972878684850667656) (lf 105564793733166) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1468229559387750471) (lf 138004682096720) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1080992019110461640) (lf 3441021))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 747682759690207244) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078722576) (lf 1071934784022380558) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16980549875)) (node (node (lf 11745239183) (lf 9298059818845317169180) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508519) (lf 11007123492) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 130856380121176) (lf 778267) (lf 778267)) (lf 3326211)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389140541) (lf 138001057972280) (lf 8389140541) (lf 8389140541)) (lf 7315726437) (lf 3162439)) (node (node (lf 1302559) (lf 7379562420672666271798) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1130534364192292972) (lf 40136939708425) (lf 40136939708425)) (lf 8389533805) (lf 6346382602065745772560)))) (node (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (node (lf 125356406513796) (lf 138551887888456) (lf 125356406513796) (lf 125356406513796)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (lf 13503521126143666995246)) (node (node (lf 900803498022609030) (lf 8855401009271242670104) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583834129) (lf 140747891376140) (lf 7583834129) (lf 7583834129)) (node (lf 1098997070428668052) (lf 1044917583902015510) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986815033)) (node (node (lf 79724123619464) (lf 7084324430306089467934) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 16846340214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024093) (lf 1062940778772955174) (lf 1024093) (lf 1024093)) (lf 3375389)) (node (node (lf 7895918115861830975622) (lf 7896017206044386557996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 1071964473856475204) (lf 4362592287) (lf 4362592287)) (lf 1892455) (lf 3162467))) (node (node (node (lf 11074117765) (lf 7084360451406527102992) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 828747552714588168) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 1153040260990173192) (lf 1925323) (lf 1925323)) (lf 62129722695761)) (node (node (lf 3020136461) (lf 123155772080156) (lf 3020136461) (lf 3020136461)) (node (lf 31339638464533) (lf 1130534357884059662) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 118759604551736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 29139004465171) (lf 117658348077086) (lf 29139004465171) (lf 29139004465171)) (node (lf 864792845495992472) (lf 1130534359360454692) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827031) (lf 1107993268392165444) (lf 1827031) (lf 1827031)) (lf 3211559)) (node (node (lf 101715094462613) (lf 117659287601196) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1098987171132375110) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911047) (lf 3482023))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 1130537656016338952) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059348295822) (lf 140746884251660) (lf 122059348295822) (lf 122059348295822)) (lf 16577896691)) (node (node (lf 25840603766799) (lf 7895990175650529263644) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 1071941933398343700) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 129755660517446) (lf 14564384921) (lf 14564384921)) (lf 141304157569248)) (node (node (lf 99516071190661) (lf 138550143057966) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 1130533259983028262) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 8781713156148537688168) (lf 140752589668572) (lf 140752589668572)) (lf 3522875)) (node (node (lf 1286299) (lf 138550143057966) (lf 1286299) (lf 1286299)) (node (lf 14430052551) (lf 138005219033168) (lf 14430052551) (lf 14430052551)) (lf 131957033566408) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 1245208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403384938639) (lf 882790748511567884) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 107762072190996) (lf 16309215443) (lf 16309215443)) (lf 139104664461493)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957927) (lf 16845832248) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 129757942218856) (lf 1810635) (lf 1810635)) (lf 3514795)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 1130533261190987832) (lf 4094009373) (lf 4094009373)) (lf 7315693637) (lf 3342663)) (node (node (lf 855771350710796430) (lf 109963377180726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745223) (lf 1130537662861443182) (lf 57730333745223) (lf 57730333745223)) (lf 110016824881924623630630956) (lf 7379400270195359711248)))) (node (node (node (node (lf 4630585349) (lf 6715389541134645952528) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906181) (lf 8707601867903835865096) (lf 128107668906181) (lf 128107668906181)) (lf 16175194343)) (node (node (lf 9597722763) (lf 131951596797976) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1130493675953225742) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 135250937036836) (lf 65426915254343) (lf 65426915254343)) (lf 7852466233)) (node (node (lf 9731932296) (lf 8855220868584682405918) (lf 9731932296) (lf 9731932296)) (node (lf 35737953558553) (lf 1130494776941264932) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 8707908129171172032550) (lf 16980386013) (lf 16980386013)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 7084369473998944649260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 1107993270875504708) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 3211625))) (node (node (node (lf 13221798021) (lf 7084369458605781860368) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 891797947497889800) (lf 15772000427) (lf 15772000427)) (node (lf 7315529741) (lf 9003074032256896827400) (lf 7315529741) (lf 7315529741)) (lf 13577312605488510992464)) (node (node (lf 95118293049483) (lf 6420241642551826022428) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337380) (lf 10403086356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 135252279214136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050138345532)) (node (node (lf 10182836929063844724740) (lf 95669054717996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516157) (lf 1130538757407031332) (lf 516157) (lf 516157)) (node (lf 53332690018385) (lf 1071965570347958342) (lf 53332690018385) (lf 53332690018385)) (lf 3326247)) (node (node (lf 101715094446217) (lf 138550008840236) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 140750777180230) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 3424633))) (node (node (node (lf 13355786375) (lf 7895909108658213191704) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 698136016963354636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 9530114062) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16309182643)) (node (node (lf 87420906365067) (lf 7084369465202851627036) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 738675561106538518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272217) (lf 14496235600) (lf 15101272217) (lf 15101272217)) (lf 141303352131776)) (node (node (lf 10537312389) (lf 131953475846196) (lf 10537312389) (lf 10537312389)) (node (lf 1400987) (lf 1130537658029604902) (lf 1400987) (lf 1400987)) (lf 1892581) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 7379562419573154644020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503909063) (lf 1071975468972752984) (lf 15503909063) (lf 15503909063)) (lf 15906726091) (lf 6641512492847125954576))) (node (node (node (lf 9740205143287027277828) (lf 94568200896536) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071961176664260750) (lf 137998105182220) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449555) (lf 135249863294996) (lf 16443449555) (lf 16443449555)) (lf 2023543)) (node (node (lf 6420178585566483398790) (lf 138548935098396) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505339063) (lf 16845946950) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 135255768875116) (lf 1827019) (lf 1827019)) (lf 3227913)) (node (node (lf 100615985504407) (lf 1753174) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559213) (lf 1130537659237564472) (lf 12953559213) (lf 12953559213)) (lf 6778560549) (lf 3178833)) (node (node (lf 8191210140077751713934) (lf 138550679928886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 1130538762775740532) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091621) (lf 6346391609265000529936))))))
set_option maxRecDepth 524288 in
private def p28343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3afe1e98ebd81ba1c2c3b94ebb8a0a13fc25b4eb986b209e2704c22305361cd670487349d6f0d2c13c4e9f8b66108c74f45a780720f22168c2d1058a0d9203fc5a71d1601fa748ce9100f53ad632e86889d6712743454e758b62106473a4eb185f20d92757c2f11d063a54745ce8b0ee93ab62c080391d5710541e44e9d8b0a3a72754c5a307a53a9e02585a69d4b19641b24ea38ab2383a750c5b1082a3a7e2c285d29c5f000c06e407f8b5238ba03ec07d000201fa74ec4150b9d3a6e18182329b9306dc6e44e998b56383a121c24306c9384e228811c8ecf384c3b34e97803e0f0274ac5ab044937462d98dd09d2709ac1114e918e063a3e3ac87771c51169e2d3849f07a90bfe1d382fe9d1b11c42604e8b8f0e1cf2744c5b50f6a15a62b486289d0f37b43ce4e8584da088a25fc57b078112f625e84fd097d373626b8dcc9cdf0bc47374c55803a006462a4e838b4e12941ea47018f0e1c02740c1bb1cff016c04a4e7d8b760c5602f83e486270c4c1a883149cf700b408a8e489cf3160c2e94e778336066400680ed01211c2e3dc870a9ceb12bc1f24e73801a00240ca4e718012065a737c59f00a60892173c425012d0b8e173834905c539b629b83d7096d39ae28e85310aa536ae0358daa9cd3060429c84ba9ccf055429284949ccb14cc2ab419d86de0da41b5899a8333067400881989cc700dc10846118a3a13742a9460d8c2215843064e6188ba115405280fe8433164c10c41e78a4a079a064c09f0191397e32b867c9cbb195c2c7867c9cb703cc00a42ff85ca0cda17dc2ff05f60d9272cc51d0aa5395e1d2830c9cab049c0cb4e538abe15843144e518a02115a0f5c1d703d51e963ac87a4849f008c127820483d714940f54e4f82c20b82726c09f01fd392e29b850e9c93027c066468f8d621b6a345c68b0ace1a3a6c7c1d91b1e143a723c14d1c7939162de82349c870e846da4e4189e613dc22a4757868a1d8c3ab4e3f8d02222a71ec5251abd38ee12e8265047a032a0fec3a903f938e63448687061612e271bc1d703d538d604f80ca9c6707740eb80ca9c6308f400a4e0f8096383a717c2ef044938b61d083b28edf03a408e46e58df61b943b783d29c5711cc3304e298b560f4a713c03d0929389602b83d49c470a941b24e218b7215aa70fcd710df537ee1fa8dfa9c3b14cc22b4e1b8b72386602e82309c2f01646ee4e1580f21cb63968e138f8e1bf23a2c7b90e8938462e482231ae21e72704c7c50e8137ee6fd8e0900f11dfe6f6877e9c1f0f4c706c0791c171dbc704c7c50df5381e5e98e058d222f5a701c40d07e62902700c23b04f12b665bf82b715b137fe02c84569bfb15ac359865b0a1d37ee39a876f044a1a041ea4df98b12190c36086069bef107c2e74df58b5a17426f9c78b0a8d37c61b683ae8f7f1f3c35386f38de61efa6f7c5130d7137b63e2876e9bd7016c0484de988fe143a6f3c05900be115a35cc6ad0d711aee35683750d7537962d685ce9bc70b1c1b24de18a66154a6efc2b70aea009c1034ddd8476028c07f4c41988204440828c5e988331040858c469bb719e436440d3830214e40ff40cf819e002c0694d75874e35d26ecc1d5073605ac0f94dd78cea19bc2b54dd586f217d435f46e98f221e4c3af41fb83b207ea365c4a70f061c9a1dec6b10d921b2c32b85890ad50eee018859105aa085a04cc3bd068e0eea04bc0990012025a373c0070dd21b9a6e9c1b30f1a1c563e087149ba30c041194dcf8aea08126e6c47109751a3632b83050d19372e15683649b93049c0cd4ab7807e0052386c7c70e191eae3e287aa956b2adc55a850e9b8f164c01f83c89b8b1f1c3964dc38cae1a323c2c2b3066d1cce09483648e5312b434646f18de21cca053c1dd014d1c8e3c287228df31ca42a486f90f2936e66dc87229b8304b40ca4dbf824e06526dec0fd04fd36ee1c581e89b731f5c3c44db782be053400a41598292056400a4db5847609fa0f4c52503d136ce6d3854883fb14ec0ec80fd03f936c62df82349b4b0e0c1dc47af83ae3692387c7af0e1d1ea63dc87a89b5f1ac43654dad8f8e1d9a6d5c5bf046536a638c878a9b4f1f2c3c547858fae1f223c1c6f30f051d463c287930ea136860eb8da09b4b0e040f5476b8ed61e1c3984da386fe365a6d0c527071e07aa67dc66b06ea1af2678c23b04f5175e2eb869b0d3a32da2ebccb90d3e33b22eac5d50abe175a65eccbd19e21a8467d4d9f8dee1f4a6cec0a90bd2365a3dac5b50d111bd637a87b49b170ddc6c54d9b86fe0eca6cac3731b2936661998d6285070d641414d97847609826bcc6ad1af13656356851b0cd61af26bdc3931af5364e6c083ae9b231d7438cc7cd0e31363e09781fa8e931f343a44d8d858636126c5c51b0be21afa6c4c2a51b09361e1b7836d11dd361611d838506c9360e0e9851b03c136063e5875c9aff0e1c0a98d5e9afb0e541c989c49af70a8417a4d798a361af26bbc15b03a135d60ec817f03f535ce3958d718f8a1cd23b0c6f90ec11e5e37287970ab935be09380149adb07640fe4d6b88e212523e5c7cd0f9535a63ad8d678fae1c8a6b2c0a904c1358e1be83b28e3f0e1412e46f78dee1c7a6b0c38f0a4e07a60eb815503d1357e0eb81e89abb074c28a836d03c115360ea852d072e07ca2a5c54d09ce152a6adc43708a9) (ReplayFast.packedGroup 6 0x49c25d4fe382520ac27f0c0631d993f7e00e810d1c2a3f2a7eec10d00f93f6e2cf85751fb318f42e44dd580c637527ebc03704291d463a884a69fab1cb41034fb180763ec27e9c5391ad93f462c9803f1ee13f3e01d859105b6085a7e6c5731f393f2e2ba8f929f9315cc7ce80789f8f0e7c6cc4fc58e8a0a627e1c59d07f600742ba87a49f8309141b245e58bca09127dfc5750b3218cc7bf8f929dcf00640228ee69f7b12bc20987d69f7700642cc810f0c621e963d28078895712ac254850e84e309c47854fb98afe08141238e489f6f00fc7b94fb584920a627d9c57d1f253aae2c28eaa889f112c2274e858b4a3a127d8c5871f5f0b4c10b4fad8b06173a7d5c2b712b93ea62d18019021e383a7d3c2a506213e9609381fa8e7704fc387c70f0e753e8e2c2841f0ba53e8603c8e1f04453e7e2d884190ba53e7678886fc9f3716cc2e94f998b7e08c27cbc05d01293e5631e83f30b9137ae0dd8dea9f27008c12482049f2300a47c7c2b7040d3e3621280311d013e2e2c882169f130a941d283109f0f0e146cb4f8582b635aa7c1c17b02613e0602d81b901293dfe6e2879f0b91392e2388e4a9efb3cf43954f7b9e7e17227bcc4030ed53dde23a81309e5316b47944f758062097a3b5c57f040a1dac1e04f738b66161c7b8c2330462085c6c482149edf164c10b416982d21b8a7b6c37f07660d4c1304f6b8b2608527b4c03104213d9e02f841d01252596019842301250bb618c831305da25927b2cf131e113d8e01585750b921e7c6e282051ec3091c73d4f418b3e3d023a7c74f05e93d7e29e86de9ebb16ac02b826d1bed3cce2ce83f307a637b43ce8f329d9b09dc11ac5b90469375613b8dd4890f121c7664edf80aa3b7a7adc331076511be268846e9d7b0e7c1da4ea980a23aa41378ebc9eb30a9416e4f578b7a08c27aac4fd0a0a116a7a9c13100293d46281850d08ad3d3e1e584589e9b15943034f4b9e7e3c2244bc4d1098e225a7a4c5ad0b0219042e84f478b0217427a2c34b1c6d0be617c819a9e8714cc30847e589a2131c3f24f418ae618f42e4879d1ae23b6279fc79d1e7b37b47144f3b829e04c277cc6571df13cce79985c89e73157c1e44f378b5e174a79ac3811abd3cce2b683c89e630e9c0fb4f2f85da3a3a796c0a101953cae15381309e5319142e74f2780ba024a792c5af1d8d3c8e2dc8233002a0aac0984f218792163c24a4f1f8c7a25e278ec05f0f993c6e0198f0e9e332c9c594850e9e2f14ec0fc4f159e1215cc0148f138f3e3c466d683c09e1f16141e44893898e13444494f0d8872116a76cc04f1db13c2e2cf82229e1315cc2e44f058b6e0f9277bc59d0c7a0f4c3bfc77f08dd3a2e7458e949bf301446fc4df79bee38a2757c58b079139de31e863b1a1938e627e850508ad37ee05d80149bf338a42d5826b1bed14d629a8d6c9bef1ddc39f82229bb719142ea4dd58b7208c26c5c029078135ee28e8e64800f1c3c0034cfb832e066c1d3853b1ad932f62c085ce8faf16fc1f247cd8b620f923e3c5a91bf51f162de8e388f83018473b47b98b3e3bda3dbc5dd1bf1175e2eb8cbc8f4f011476c479b80ae3aba3ccc6ad1ba91e4e3588dda8f2316146fb41e183a607820fac1d503e9078e0e981e283bf074c0ef4787863635ea0f9c1d503e507c60ea81f08f031ab46c5477d8d5a33ea35ec6ad0d791afe35686be8ec7100c78247218ec61c823acc7930f211bbe3ac86ee8e071d6438146ed8f0e1bb23bac7870ee91dee3db877c8ef31edc3bc474b8f821d2a1a2c7cd06891d563e6877a8bb71f5c2ed474d8fae1d323a3c7b90f010a8e3e382a28e0b1f1c38246e38f8a1b8a2edc7a70bb515763cd855c8dd71e642ae43458eaa0d12151c7470545001e37580068dc71b8c00346ed8dda001a377c6ef000d079e0eb81e69d5301447544e6b89a639aa173c1c505cd3a5602b8e949d4f0fe47534e2b8d6638aa127c579049d38a602b8e2881a707640694d9b8742366a098c1db02611986359866083cb075c0f241ed83ae07b22f3c6b50bcd1b2635886c88d8f1ac436341f983b207e20ffc1d903fd07de0ec81f68d9b1ac43664d7986f635e222ec5bb08b937460338dd09b6301ac6d8461982ee00522adc0df002909962ad861884bf097c1a582649e0f13dc22d4f0580523b7273ec41b095a39f217fc351068e0bfa781c033084d3c0627984f708ad3bfe2c585a69b130e946c44efd80ba3a6a39fc7590e7d3bee17b83649df316d43434ef784da18cc7084ef5806610847404ef38a0a1302778c3031ddf16f41174eed8d823974159813e9b8716f41818dc29dd709c41114ee98ae63a5a372c59d0dc93b9e08180789dcb019c1858e449dc716741e94ee181ea005276fc4a107a93b762b983c09db70c046d54ed98b3e3a4a76bc0a10a1d3b562b985990c66172274dc5bd1d353b4e2ef850e8f4b1c0c3d285c89da31e943814ec9837e3b22767ce1f00e939d60348e749d9b1204287444f889e143a22ec069096a0f9222cc45909fe1172383c7c50e0d1eb63dc87ac8e6b1cd414c4ecb83823b2601780948f67186439f87590f651d4e3eb875306893a762d88e9c9d8f195c3434ec58b021774320860a9d871c0c3ac877707a13a3e02b8e8f1d29126e0da8094892f125c27a849a80ff015c03f4e8f9d1e1cfa760c6451be9)) (q (ReplayFast.packedGroup 6 0x2eda2e2c04904460a3c03c446f9f9a3ba46d6879f1daa1da43a38695077e130c27d85090b3a167c2e2849108de1f16281850917762d1c32b87c488df42bc089846f00f93f3600f8fcc87ab012c1ea50af94fa2f347738451155142b603e8fdd022629f2851c5dd1c413e6e0ed81d9095e065a0d6c04b035a01ea760c5650c1d389e2c08ba98c82173a3f7c585083e3e6a127c24f16151b8e02381a300e9093e84e824f14561b8c019844115f11b8e512803314ee10ec53e424f849e299a202c04b0c7215bc1fd859d0f49093e202810d049a01bc127909d002e0d341af82610dc610fc8518bc7174a00fc64d8fcb0e561cc4380845102322aa402287ef1f211ece206845117591e4639887011fb91b8e202909d0096043421f90a3178e00fc31c8fc319351016086824d049e427400b834d06be09840eb835b0f6608042bc8f930e561cc438090ad080a012c7f3807507de0fd45c48bd1007a0b9456882bd118202ac09a86e2880b42b42bc8f930e621c0439585ad021a09340378017069a0d7c1308ba90f2201d43f7811908a210143228bbe8fdf005c0eb87ef087e428c055803d0dc604d45684791808a1e425d4c5791f261cc43808ee70f2310fc7604405880a1e442208b84880b13ec2848ba9080a389c5c250ad802e428c01e843f0af23e4c398870109122b445e181ab1fba3e441fc8ec1955211445d247678ece01e23d9c24f03b6077485a8ab70b0e3b042208ba2849f1ecc133909d215a093c8578a250222290a127c017216e18bc1278a25006600c453b8a8714d615dc14c8205217337143a1424f8c5e093414c87431b8a110412790b9007e00cc51750b9947600c459150b79516294401990b6a15b1ecc133909d002e42e454390ad0af208143978745217a0a64317863b179942f6089810d14f942ee1808e72a17307740ed8ab7214542de2208b96a15b42d453547b38f6642b457750b5887e326a858ced100f142b68588a2b215a1ecc5878a870c5e093c3978745021a0a641368af30a1a140c7cc8454a16714b483950ad8f662c3c3178a87069a0d7c13090ab129242b453750b1a13a42be01990a2a13309bc08282988f671ecc5874fbb8b6608c23d9c1dd03b62adc84e8031069a0d7c13085d90c5e3eec51287b314de08c42cb85b321322a0a7ddc4411f7542b611885b30c993eee1268a3b21562d1411885bf0b662e145c8804b07f615bc7dd8b88a15709b449f509b881a2e22598c4ad06211ece13685a500921ecc1114a879662426c5434b31849209345984ab5956a09bc1358b58956b143428184fb0a122a841368ab4a1532d141358aa2a14f387c03c50a5872e0eba851d0a3087e10ec53b50a394fa11045c450a19b5a12fa84fc59d1c1d3dfe7bf8dcea13b076c0ee8014a137092c535509983ba076c55b8a77006200ec5128a61080e3c5284bc16d03e11e4e29183890f253f462df806b1fa1425605b81e2a127162c2c484909b27144c6c986be8bc71ad42f1850ea1231454804508f9b4200d482e418f8316063c00a508d88e21354249508b848209fa844c5ff0bf215aa843c6710cee15aa842c3a70a7206440fd50838a56282a840c3a702fe07da83fc539030207e283ec539030207ea83dc3a7031a07da83cc51520de36a42a350778a2a41bc83acda90a9141ce0fa90719b72151a779c4d720c1117e29b8ef308bd41be1bb80ad03c541b62968930a0d703a41f08458a0d3035408d5067871e1b2282fc48d1bc140e62939038a0bb149c82e42818a4e417a13ec28106a609f2832c15503cd41261c39048a0c703bc311827e93b70c9c19089daa0c30554249505f82a641761c78d5ea05f147c817505b8a261df282cc4790261415e1c18daea0ab0e040f4505380c608b2828c51f1cc9413e6d58458a09b11743eb830e997b16cc65e504b8872029a824c15303c9411e2c68214a03304cc80c5045874236622b4c5670ad1410e28b86be85af0b5c33e504184520ce27f1c65d1fc540fe28f86d31cc90bce1a082f28aab14742aa503d8b6a18a281dc2130b2216343665039871e36ba3ccc5170f3140de31180ef08b540be3678e649caf10e481746ed8452395a375c6ed0dd540d630085fb0ad540ce043811e9eb70e7c7ad5025871603140f2814502a202047189024a0530e348145031818602f400a502f81c6029a3c3c6810f0d40b60b381c885830dd416050298a3e40a2815c58f079108be2dc822ea04f0e2c81347c38ec21f0a814c6cf201d409e2908ff4a04b03140f2826104b605443a5c58d042d0b06160874b0f9e1af2811c37b0a3617a435f502186fe400280fc471097140760628da0a0370f7c2b550198cc60b8280bc4d91bc140560ad82e0a027147426f8de0a023018c00a500f8c0636ba806c7d30eb2150a29ac3a90a69402e263854aa01304e40f0500785ca40161ac825ca00705846af48fb8bea23ea800c3a107713ffe1d0827e9ffb148479a4ffb82de0bd27fcc2a10ea5155629885548a6b03ac29a455589a615527fbc59104251f463e8877b0889110e1df84429feb031471b4ff3873e0cb46b14ff1807608427f7c1670cfe0c427f6c5870425382e02483f90b5601ec70583d49cab06d472a4feb8062085278ec41d1e393e46022810700e91cb60d48f910e5a01f26b7c0611add3fa62d582229fcf3e4c0868e149fcb) (ReplayFast.packedGroup 6 0x2adc517802304920a643a187411b8a1eac1328204883310641f38a6b0b622af220cca6b0b62076c27d850903ba29545568ab7002a00ec55e841909252ab61278a6b14aa19042ee858106be0d3412d860a94ab231c5198a2514d60d7c0ed834d06aa077413d8a5104da28ec55b841504b628bc124898c9477290c512843d1475231e85e8a6b049e231c537804914aa2ab442380790df635c47428f4915152ab652a88c714de012485e81db03ba2adc5568a2915162bb603c8e1f1d0929564638a6f14fa42f453581db03ba10042058a7715022adc556848b1cea28a45458a6114ca068c56f48c7918e29ac2d88a54955b29ac556824e94ab0f9c286835f0a060d540ee81d9157a09ec52a845a95d32e2459186351f692b7e0248ecf1d092af6713824e918f42f4535824f118e3d2400c8abd009201e437d8d711d0a2f3421e8b96957b2d2c21e8b44918f42f4535824f06be076c1a681dd156e105412d8aad118e012455e48c783ba076c55b88c7157b2d2c5ac8b1d0c6a09244d7864716c9231e00c80790df635c437e8dc503ba076c55b81d71d0a2cd41248203118e005401e8ad7026e02ac3734aad8c823a72535c16906be076c1a681dd1506292c5e38b53021a29ac5f3843d17222adc12d8b2d049212d44064a6b8092043400c81db03ba18d41368e850e721cf43a28701053201e41248401165a2adc5c84a5d822e203a523ca6f16b22d1c2e28aa0908f006400f8a76905f20bc41288210512211a412c285051a2092417c81b105e0a4c4154a3f8b46383a514c01d003229aa1adc04b1c1a3a9a16bc2790c5105a61278a290bba0b5c1f3835f03b60d341ad850903ba28dc2c58ab704b605a452183f3081228fc52385b71e0a12b42b5860f0cde19820b4c34d06be07740ed82d7146e2adc12d8a2907ce0764207840d07f642f45e18a7d18aa326c5d282491f961144782872b0e62046455484af0e021ffc04e804515d205a47c84a2985ae076c0ee8a29156e28de51b8407213528de52183ff147528a616b81dd03b228dc5128a51145e290c31982491f960444397874521320a64514826714ab047c07f4a3783b607742078407081a0fec85e8b89178629f462a8bcd19362e9431982491f961cbc39887450e020a641368b4b1f7a0054574803d0dc62b42237cbdf1daa2e3216bca2b05ae093c85e8a37150229f431e846e946f28ac52a8a3715da18f45804a3783ba076c52a8ab7049e16345158019217a28dc16b8aad0bba181c55e8a5d0dfa36b456f863d17122f6425f86c117a12b7e25a8814957b170c5e184311e3d2ab616b8a2b217a2954556863d146e047c40a4ab989ae0f92556c1dd03b62adc5e18abd1711295651590bd05ae29545be8aef15722ab251bca2b05ae093c31590bd146e006456f8aed213e2df6286850309f6142478c8fdf1f7e01240228bb3168e37545524b41970a1f145914aed803242f40ed81dd156e2bb484f8b8495db006421e8ba50b3a012c52c4adf9456093c16b8a3703b613ec28481dd15be2ab45958ab7002a00ec2494aad9fbe3efc0228bdf08a22ab256fc24f05ae28ac51b8ab915de093c51582d7146e2b7c85e801903b6075c0ee8ab7002a00ec55e8acb15da2b8c0d180470dc6048c37e86e7168202ac42d4b41945642f408f84e110252bb60ed835506b607647cd81bd095e067c270904c957b006457687a30e022af421e8fdd0dc606847cd8ae895db3b5421e8bcc95bf18ac85e8ab90032076c0ee85dd0c8616dc52e86fd0e0236b43d18b410b1a2adc2b58ba3087a3c2425f859b17a2195c5ea4abd83b6077455b801500762b4421e8aca94bb00647ee8ee700f206840238f9b14b92ae67e58fdf1f7e1cc402280470e023f740d08f9b15da29762288a98946f42f43158a8108df28dc52e8a6b0aea007455c86fd0e0236b43d18abd0b9229dc2cc859b08262a2c23784ad1e092af6535801d0aea0f0255cd0ad00f206840238ab894bb28dc0ed81dd0b1a2adc00a8a77002e00ec5308a5d215a1b8c0d08ab99f36299252ec6fd0e0236b43d184bf1daa3c245478a8b0b36167c2ee8a9314de195c7104a3783b6077453c8a370b3a012c55b8a77003e29668588f0894ab006484f4a3794d629e43e2c04b1f851e462b98f648e8f143428184548d1b015c3dc45c5813a041475444b588a204621eac0511d7d0c162568dc285af093c1af81db069a07741ea82d7144a28ec2c58ab704b628bc7df8a510bba1a6c52a8a5d0d82190c30442d78986093c1af81db069a0774350869b0d2a0b5c55b825b08de0c145478b7d16723f7c7df8049008a2fd45ae8ab906063b32237ca93167a3f7c7df804b008a2fe45dd845115750c160ee81db156e123c2378b83152e2d0418287911f9511be247865703ba076c55b858b069a0d6c360867d05ba1834315864308de12d4856830583b607640d081a703562af41828194896b1664286850309f6142437e87010e1a1e8c2e4857514d6326c56080191f5206ac7768f19024616ec56f84b50d1911be5458b3515ae3f2c0d5879085af13ec2848b6717362e8c16b8b9e87ab130c12783bf0d421a6c34a83d509f6142451b8a5514ba296416bc5890cae1b0416b849287ab1a5434d84c3003e3f3477487651b5a35c46f6879f1daa11bc784863d0b8a42bc3a3804b07aa132c03d47478f8a))) (q (q (ReplayFast.packedGroup 6 0x166c2c48b610cae15aa549c7010f463f6a545cb23163a15cc31e859f0b9129765378b7d15061e6c0eb81dd01a238cc123810114ba373c398870100f201245794a5d9c66040458581dd03ae034412c824716fa2c7431e8049146601e459a86fb1ae21e9c52e4a8394de1e6c58581d703ba005c00f801d00362a0c77f80d1082609645958bd9158129762288a5c95072f0c5914a6f8f3601bc585874714de005c00f801d0036075c0ee80d104b22c8c5608eff091610ba53ec0d104b2326a537c1d703ba29bc53e8101019529f653e909f174929f6537811314fa1bf403c804b15f929f60898b0b0a1a075c28184fb0a1207746e280d1048e09646e7909f1e3129be58585dd14de00dc0048247018629f46e28dcf15dd29f653e87711dc62bf253ec1dd03b2012c0248045168e2a9413b80fe94df00dc01a803903ae0764067810114de1bf403c807d0096012402381a1170a2b345938b4715ca15cc39690bb16d529be5858dc514ce2b2c5a08b230c5615d4103860b057a16245cd4a679b5a3b72532c24701a129760eb81dd153a1ece12c80d08f3705a452e8de500c61e6c70587b314de2d1c5ac8fa916951ece0b48de500c61e6c52e8e0b0f6629944238019003629e45458a610d1a15c42478a8e94cb05a4021824f00f21bec6b88f0b04da167c1278e0f17651ece0b48043049e2a0c5a98be700322bb23cdc1691bca018c52e824f0f661e6c5d68a8316a6006474c479b94ba37943d9816900c2010c127879b0e7a1c043ba8079108e006400d8a7914ca2984245859d1dbe2a023cdca5d1bca38343d98a67161617740b4806100c6093c1a684fb14fa167470788470032162c3cd85b51c2a0ef43034a7d94ba379470687b314ce2c2c0b4806100c62d1c5728e6f177616d470a8bbe94cf05a4031804304ce039c53e8bad168e299c7854a7d82d2010c1278a7d15062d4c00c85ab1f4129f60b48043049e29f431e881494cf05a4021824f0e7a1c04533807894fb29f45a58019214e3c2a3d9c7b3178e0fec5d2479b950629945378a9307f61e6a706ce0d14cf00645334e0d849e05a452e8de500c62c2c3218bbf1d46383474c8b529d4716741fd824f1c1d38562ee86430c51382e70583fb1c1b0fd45e34e0b975a10345d24de594ba3d426d9cb5316b23b545a24aaf9b661afa52ec16900ca01ac127806f14ba2abc6f2806507b604644094de5881a2d2c1358aa894bb0d540b4806506be01ac13c824f00de29726e1c3e71b8d31563398660978700dc5e14a3b8b0228ea5efc03b092d2f66247869b16712f560c381ca97a306d40474bc38b1a096410a4ba3801200b40b44b918a1a140c6f38168971b35cc1024b8386be0d340eb81dd0196033c01b825c96fb076c0ee806b00292d9601a80d0965b15fc0158af99c2a08123d9c3f50f65296651b8a5917112ba65e68e8516952af628d837b0d7d2ab66b483ae94ef01ac7cc4a6b87e63bda52fc50d0a06116a52acfcb149742e414c4a4387ea3ea2519c26d0e6a3a12512c007027d254e0d384a11c15093e0b48a67020a043454d8059145505a60b481db03ba28cc4a98a4b02d229ac12785dd09f60d7c1a6850904b642740178a250c16162424c495394aa254c0b48a6b149616e41188a6702220d7c0ed834d03ba0054018825b14be10f401881d714862ab44a34a5f8c7a0ffc3118a4312912956127816914d6292c7a48a67087a2e42525ca5502d2254c1af81db069a075c0ee8a4b14be29f45e68bc70c661d1c7cc801504ce00c412d8c9b1f9622bc39780af1f89297e0b481db03ba28cc0b4895314aa29ac84e802f0e8e3e641338a5f022210f45c88b23172e2ba485c8fca94bf2a0c53b83ff14bd292e57c8abd14952be6018909c957b29ac5218abd07fe2a0c1248b2c957b29ac52181db03ba0054017843d14bf2a0c5458a610c7a166478a4a558a1a05a44a9824f0a0616042d98a5508a9292e53e82491935290e5218a769477191c2e8495386be0d341aa8a3b04b62af44a9827b1495295620e85d2949724fc52a8a6692a7254c0b48b011496297a55ec95314962c040b48a5f15e609b45874a5f88a229e421e8a6b1709254e580816914be254c535843d21512abe557826b16a5254e5808a5f06aa0d7c13c834d1476096c0b4824f14d6254c55e893f04922c8c1ff8b2c957b14342818abc92a72c0452f811106aa0d7c13c834d1476096c0b481db03ae07744a98014957b3b1422d4953955a254a52fc35f069a28ec12d8b0102d2093c28681db0a0607745378a5f08b600540198a77157a3b147a08a82957b29dc76283ff1505292e1a6835f1476096c5808169049e292c535843d15f11fde3fb80b710452ab60448a978fda02dc4064a6b8066427252ac24915dd292e5258a6e94a33cfc7ed4a4b83b607745258a7700660052525c5ab07d23d745458ec5150618f47a54a4384922c8a51dc1dd03b605a4519c031002928be1af835503ba076407f845104f528963218bd8918f0f2c3a347ab85722502132c5810c8237920b4c16904ca1eac127850d0a063d2422a47ab9506292c5e38bad217a012c1fa801903b6077421e8b91156e2cb47518fe684cb05a45838ea1049e09943238a9717b210f45d1426584ca16fc7a3824e8833096c306426583b607744638a25148628cc088841914a209b42d286351476) (ReplayFast.packedGroup 6 0x14945414b3d8ec20eba59cc4e120c12cd61d383649657059c0e54b2786560eba554c38715512c8e0b9852f03e52c762f79042961f146c837471f84761c7a131c35904c52c1e30d861f0ad52bf629b845a95e70e141068aef8476097230ec61d0c4215aa576ca73204929ae0858a6a95d30dbc6c941ad87f206b21adc3f906b52b960158f7895c716747ca4ae187fe3d02103c57d040d2096145882495af11c47794ad18a5e425a371c01b0dc52b361b9900884e30124138476b80561daa17cc12d05f1224e26688928d5f013c74945db8d5e176a54cc37715311e6e1bd879a959716d470a4ac580ae3fa2560c0691f352aee02d8e54956b0e2c7fa4aa98a4a400a552c0691f79015602a8e828c2f18bc2d1826f0c2d29e629d8a78954700fc7b54aa18a4e419a3ebc4231e3501ae03587d6843300fc10c4a9d874641f254dc51108ce152254cc51921292a4e28c83af1b224252547c51506e613442a38da921212a2e71b908f01992a0e6af8e37013e36da0afc15f03d92a061bd851b0e321f2c0f090191af129f61c4815b0cf20b823b1c5190ec529e61d480fd03fd12ce2dd84b307c929ce0629048894f14b42638173094e1534274907094df0e140eb80c51b1213e40f64a6582d61532530c52b0a2a151a52fc1911e611b2e36581f294bb0e1c0f44a59813a291e0108a24946f14bc0b681f2945f13242a54a298da23692463c53b108f03b46b647b982fe0e9c18647b384f609fc04f90108f4f0e1480282de8f37146c0f147858df207d23b1c0af03c51d1e28885488e5b162485146178bb2185a378c0491e15174620e8f1a8a1b016c09381b50335140e0ed81dd060912fe01c80d0840f0af410343db80563c42132c26507b6017c5d1909c87b709945d18b9107b638ca237c0570f090f6e2868503022a115a132c26514550a6e015857f04090996585829b07b60f9c1328747097e076c0ee846f00ca0052237c3db07ce2c2c14d85b10b022ea452f43db87b6174457e43db897e07740ed80150de20a6c5858ead097e2df40eb81dd008601941ed87b308dd0f6e2d885810c820f6c2e7446f88de1d8c3968b8915d2007c853476383ae077459a8b9714ca2cb2396c1d703ba18d45328a33163a2cb45a246f18e5a17440b4824f00862c2c14d8a79003201e437d8d711ea2018c5a38e850de22eca396c169053601945858f4914bd174614d872d0ba2006400d8a61108e122c5408a291f6229cc247869f151d1cb62e8801d15de2c2c25f81d703ba1eca2e8c5d1118d11be089846e8ba312fc2e88b0b053619042d68e33161617741e5850d0a0618a407784568ba30f2c585829b02d21744378c5dd0c8216b437845d18096093c03c86fb1ae22c2c14d85810e5a1d8c2d98e0f0b4617443238bfc8ec70f2c5238ab51fd11cb6025824f00f21bec6b8816900c62c3c7428af28de31434281862901f6115a25fc4bf0e8e0a6c39685b3097e2c2c28685030de209dc22b472d8e5a12fc0048169006e00e4585829b06be075c1aa8b45163a2d1c02583ef0e8e16b43788b4b04f203bc0898b2d048e033a396c049097e005c585829b0e5a1d1c2d686f104ce1d8c3c28bbb174a16a40898fa08f0b16ac6fb4763961612fc14d872d0e8e16b42c085dd0ad600240b48039002e195c3b1811316011d8e02480791d321bf45c290a1176d1cb6004816900721cb41f7840117491cb65c283f517111bc62ee86410c5112fe585829b097e142427d800902d200e401a8492897f16047cf429b80de2c2c3cd829b07ce3bfc51b8b06860b00dc00a429b960e1e6c58581d703ba0a6c1828017003a29f2182c29b14de1e6c18284bf0de21e9a25fc79b14de0a6c18284bf0de32df401c8b88897f29bc14d83050e5a076c0ee84bf156e326c5e68b4b0aea1bc225fcb45097e0124551810700f22ad43b1472d808601ac3c24305853629bc182872d00861e16032878516951cb6182829b14de1cb43d3cb4b009211443c2caa9020e429c3d3472d860a15cc1df829b14de12fc55a872d008a1d8c3b4c10700f11d8e37d87011ae21e8c7858db28e5b2a845e686f180921ee225fc06f145e2f3408085990c662d2c0248a58860b0a6c537879b16fa00d41828ad1097e2f342cc86331e2912fe228846f820e2aa2182ca6f0ae60a6c7ce85731e2601e418284511daa2f32182c04515510a6e537879b150629740048039006a00dc54581130c7a2a4c2288a990ae63c4c76a8f09166a2b5c2cd872d17f22de41818e4504ce0c143b4876d0e8a1c0c378829b00fa081c1d681a10f090c1676a84bf0ec62fd4182846e953307645918acb0aea2e5c2cc85c90f3e1e8c6e287011bbe01f43718b67034242ec5714a938c7a00e40898037006a2c2c54c8b2315962a8c2ba804500f21bf43808dc50f46081c2e482bd0b3616645cd8b9f15262e5a54cc63d022600dc0378b0b03ae2a6408e80cf048e2a6c37e87011b8a1e8c6e78ed51e12166c25f8a9c953701e40228a9a953307643b68dad0e061e7c03c807d1e12011402381a10b362a6455d830b1ce52a7659a8b3d16722a4e2ee86570b123882545c1130f36297401a8009150629bc545807900fa012402381a1158a2b847cd81ab169d2a2e3cd8a5d006e00e45418a6f0e021e8c5458a930e021e8c37e8dad16162d146d9863d0bba16dc25f8f0916ba)) (q (ReplayFast.packedGroup 6 0x32ae137826b195544764a8911d1289446649f910e92071ff4484828b1205351688c89089a2b34541368d44a24314b41cb8784a23f0e748594753850e245a277c321122913b63ad84ed09de1d4a88ec2871021446e062811ea23341cc88bc903222b0a1448050738a5a0e5c83951138eb2152a887d10f101d24fe148828b127d44462fa8ae8a21f0a14406510d81da41fa885c45b0a1e11cc3125109874e231a883c39d146d4416130803b0e9543ae2918dd70d9136361bd87190f961e6c6c680a921d538f60998e3ca207149455a48478a760e8c42342f786ca0bdc13c467d8b2219f256bc52515ad0c1e063815103c904b6183812ca20306e40fd50ff8062023a008c013002203fa87ec451084d04b609690fb8cba0ac20afc5250716031c0af50f980ce370287bc3e100d943d61b786bea1e714947254fcd9b263f3400a4dfd8b7637f21b8c23706e20d12878c38d06c943be2c68606a1db171c67050eb8bd2097a5d4c4cb1751196632c867ca18b0dec862465f8cbe11e415850e98636431a783c4f31e0d439e1d28cf08cb71a2c32d84b8a1cb11ec33050e38d660abc1b250e18026003406550df88e6125286ec6d7204136f630186d11b79436e1eb842ea1b31ac4291847109ae113c25c50d786ea2c7286ac3251fba2b32869c02d019542f62af86288cdb146c85e466782da06ba32bc6570d111576333866d0ab943462d8856a8403198c10050c1874628a26dec52320ad360e32e90c08ddf0c9c1d7427386f6360a051c273014504ee1a58dbc826f04dc09d86eea19f08a413c50cd85560d92865c037057f161c10b420184020afa6e6c1870a6e373285ed0bd1b29360e38c87cb1b060aec6bc50c98b0a125a863c393075d36761bd851b0e321f2c6ce50c59f2a367c58e4b2387362c8a6cec79b1b3a1afa861c71903c13dbe01f8f6ea183003415850bf8b0619f21dac3a1076942f63e986f715993e2e130825d006e3e2a85dc03505c942e601b803505b942de1d08a28a16b003c00480cca163172c1ec842aa15f0e1c85450ada12e00c416e50a982a6418482450a786fa38b252cc37b1b0629643cd50a187ae3b3629b8ecca09f413c13e509f8482412a84dc4371c95425e16e90430429090e35a82428c4b1894313856a831b06340c480148bcb1794033827896bb1acc5ae4fbd806a00dc17145e59f7a09fa051c0a30bc93fee3408ffaa12b11c424c849509aa3bfa749c53b1d25419e3938715035d406e22d8459086e406a830d0431fae0b72821c2dd0b220b82812c0690335406621c80cc966b0a9459a50118e2a40260d78b9b82664172375cd6715a1087e16f858d1735087610f821d0dd540160a782e08193393400480c8a00736046bc4ff5874635b27f4c67b0ce62c1a6b1c3a31ac535d629d8d7497cf16f43444b0f97ce2c3a7e0c3a31b31029628580a5086e3f027f3c5890b0619227efc50709f2124a7eecd91075d1b2e29786ca9fb739340048e349f9b05f478b4fc58b9619327e1c05900ba09e27dec627046609e2376c1830dd90b2e1ac82cb04b90b6e1c282db04b207b227dc6b1070a2d1c12e84fb05aa1b327dac38504163bb27d4c5b90c513e7e1c286770c0a1b1a7cec6d10f253e6e05781de9f3313fc05f80a69f2b0dec3b14f799b263c5a7b5c37b1b053d9681a85e70ad53d2e36b80989e930a941864f4783f601846b64f41805a023a391cd9303ed1ae639186b89e631c940f94f1f9bba39341304f1b87ae14dc22a4f1986b2096a789c6db19e9300e601811318bd3c460168090971314dc5c44ef780b2024c00580fe85930b241b243b78dae0eda3dcc17f1dee1ee2785c13303993bde18885bd0462018c0fb4ef380b6066a6d9c37b1b653bb6016825a9dd308343d34ee784fe09e42dc8ee180ba08ca11ac05d04693b7e11d8dbc9b0b0ea46c24af38c022bca6dec3a91b792d062928b409d5b08bc7564edd8a2e10fc35f4ecf80ce117a766ce3909713afe7778db1045a019c25e4ead9b62414c22c4ea987260c7c1d74ea786b20b92751c36f0d793a6e3478b1a9b7b188c6de4e939b2635b2741c5230d9939be36f8cc09ccf0d4453e4263870a098c16e4bd5865e2f525c4cb890971396e1eb84289cab0cbc1528a7c9c9f1b7c3c94e338a460e247194e4586da1d8a719c6790d99385602c80610391050e1eb8458827b06141ee84bc800b050c002813c9c1b08ac6784e0b888234826fbcd9f0f3536ce3e58719070a146c540879b0d7e0d640548db29bcb1ad411f83648c3305f430c4db38bd209826d2c1771eed364e07c8e5a9b1f135c2388e669b1b146c35f4bfd873a07d25fcc0fb1dc12fd60ed82a71b0903c607b80f097cf367c6bc4bd9841638d25e6cd5b08b203cc12245958b9a08342ca4bc78296057400a4bbf8cc61a9a5ddc17f14f12ede1cb832b155a28da5d9c2e31546125a5d6c3871c9d2ea60b781ae81e303c400a4ba5828e00525d1c1fb1b1e066a5cfc2a90cc12e6e16f82e1007608522f3c4370bcd2e5e153801497232f0c1724b898a0a11525c2c27b16ce09fa5bcc03908612d866af8b611c6d2dae0318e9a96cf018c1194b61806a03325aec2a906c916561e1867b0b292d661b2823f0ad52d1e1c28b4696a708ec1c282651b1a096a5a7c47309312d2e58c8d88968f09745a2c2c306c92d060b081ec9507) (ReplayFast.packedGroup 6 0x87c0ad848d0fc9032655480fd01921f8c89985110bd209943b580a501aa14f436d868f22d2130c27247e38c9a1dae3238e33155203f406491331b9214f43238e330db63fcc1d68aa901fa02946bb8d5a8c03144c28a88ee8bf70dec4d540fd814a358c07e4485801a0a9c0a7909681fb03f429e848489cb19e48bf8e49226638cc5548d7721121dac3fb42d3870e2d0205bce330db50296052853d15521f8c199832d07621b441be83ad01aa0b4c32685e90bf6130c05b85110c02139429b86eb013e3f6c0658cf11ce62dac6d58e8c8dd744cc8ba880b160642cc5a9839d12b1180626180d509aa1bac4059133013e3f6c0658255078a42c45c240b78fc60eb4368832d05a61934554862b1d82033c5b3913310521fec05b8c01189e312c621859904da012470445fb8c9a17a41328b4f0bf61804609913522f1304e217806507b237745ae856a969f1934554862b0fcb3b040678b672266304c3f290db09250b4e3f1832d07620ccc368837d075a14f40528aa90c8e378c70a91771bd23f6c78f8e3b04c2019410682d505a608fc7208b4f09ca11c48ab4b4f8b96107c5a7856a9c2b2aa48bb8de91fb63c7c71d826100ca449410682c305aa0b4c1af83611c82172c86f8b589bc7033c6ad91331b93130c06787fb1052452405b841f189a311c21d8c449ab7033c8998d5b092645d466f4493899a124a6adc62b0b962d9c60987e50a6e11c41eb901f096e39040308dbf0cae12525e6c4751e751f8e29e80a51552035474d86db1c6619e4291917f0c8e033c899851122d2130c3b5915b02b6385424a81c908e211d40cf476b898617a413284cd2112124e26887e2814b14f407e80a50666121636d917f22390be612f8e3b04ba00d41b08485200d029607e853b0a7a02948bf86db07620cb40fd905309261dac32382f909ca12bc25885c1206a20b6154915285f318041c280f909aa1a2c6e482f9105a066c6ad482d87b217023b5c4930a7a02948bf86db065a14ec1d881fb048e2aa407981d90c9a39d45e68e4108aa1394282850b0316455c8b6825f007233bc6088cd1193633141f7876a892714ec29e80a522fe1b6c1d881fb065a0e1455480f303b2124c3239123105a032c01a8eff04aa3f7c6f18496905b03f4829882ca24718041c280f9085e0f641eb819b1b920be46add15905c9124e1c2853b01f203cc3268bcd22a2449422a825f1c7600e42494bcd870a07642e585cd0336097c71d825d006a0d641b090070ce62d620cdc38501e6076410582c305aa063c6c98de50d164592052c53b155203e407980fd03b214f48c1837d0da20ec419681fb229a461c0cd84e5095e2f3422a8d5b0a1602943079123059e033c162858b0081066e29d81fb01f2076426a819b22e2372417c800d0896411c172867b090a1ad43075187a29a130c8c1853b076207ec368837d1552193473a917109aa033c89991858ff64524414514da3060cb407e905307621b441be83ad01f203cc0ec862b229a191c8a791351825453e218914f078a1ad42f09122a29b460c19680fd20a60ec41be83ad155203e4079862b0c9a033c899914d0fca304a8a6c53b08e246148a88455096e453479b51858b9614ec0ec847107ae39b45e68b5d0d11460e55480fd019e44cc8b74b3583b22cd2549c37715254226291842f089e0f642399088a3031b6c8bfc6031c6545f65e38d5ea2f713344be517999de337a8bbc38501ea08ec7c3825d006e032a484c36d03c51ff648491290ff945d623088509c933ef4724514995321c64390878b0faa152c3cc84612291235626688d4a2e7414c7ab8fa699df118423488129517149c6d0809f1515329e2c1858705bd304e66f8c1319de329c089804904da1694704517183b214ec07e80f903f6115417c80a4a2df20a44198285109545b61c280f9074638c4891516b92b2447c48842cb870a0b2a8b4c80b20e6212a8b3c389210e1b328b2d0e50ad51bae29690b30a8e0e6c3c489f90dd6222a8b1d13f2149458677284b6a2af0b4c8ab4f83873a2d12624c4751f05229605788a483e314b437c81f08fef033c6098cdf189233b4899840d0fed457e85c80d0a2bb245c54c88a6a2af371c8ab4f3b854e3cea8a0c5130a2a22ea6a2cd45228241cc4a8c39d12a1456e1978d769fd716347f54f83854e3e0a760c55f1d8145462d88ea10ba619ec24b816322a10666153814f033204c28acc673206941c6296907103e1455e16a8498a24b0b4c8925155820e042c60851538ce638aa8a8c14f0029453e21883c30c1d453627b85050cf6452e2c28490905b44d44164de98016002407f4485890a37a2249c4f70a0a124c0b1814f1b254526234884ea00b19cc8024b59870a2d62705ce0b1a552e9601a8ba4a28f1c6454c5007870a401a8a2c12b089d42ee85d80d0a28700bc172490792120c844835141a22e24226a2d0b31a8944fe1b6836b06de23320dcc1bf03723d4a89ec05f227700c404951399b7207ca5a2c52d20e207ca167c2cf168944de0ab81471b2544d626884cd10e544ce8998c47021a3042899c11102263002898c35906960b92753ce3b04be097401a8ea6a25f0a9c0a38130a25b060426d84b8a25701840318f48a2530a44480482d9892337c6778ca7022209b4230882ca24f144c751511da2324472892cdc705aa125a891cb9706c9)))) (q (q (q (ReplayFast.packedGroup 6 0x2f125c0cbe317021a745ff4be38d2e2f8a84bc40308122e2a849cba121231a5c5b45089a1120fcc1ff8b86a1132e9c1f68b8aa09b2f5c5b9c69716dd1abe3578b72a02b1a5c5de4057969a015c5d350058d2e1a545b947c1883612bc0dd87c09fd31ad435985930ad53f9634b8b629fbb1a8434a8b8097c71a445bf46af8d2e2f8a2d5c5ab0d5e35cc14d4e1180ae38427edc24b04093ef6027826b1c213eee02e913a9ad7163c6b54fb988ce17bc12a4f9b87020792708c59f1c213d9637490c69e970de42f882549e770c848634ee9867a0c4224dc05b005e126a769c63514653a561748d711d293a9e00e80789d47012403c4e258b563892724c02b041138ee1c081ea909b11a4230884c9c5713442a5416b82d60e6c5a24d6b8a3a134c6b546d3a126181c35a8ed287730e0c36983b89c2b0ccc7a54df1854a0cbc80a4dc98f7e3a8a6d2c37f1eb535961d791130ebd1bbe1b486ee9ab714ac2638546989f0dcc0f04b9780c63eea3ecc7d908b12ce628c8f9a955f149459c4a6b80a229aa0d6c01d035917ee1b685fa8f8f05246d24207804e081a3b5c3732121186e07a909e855f0abc87245cd86be09942f4834d04c112fe00e8c9a894f00ac7dc42ed82ce0bb223dc0570f8d0b0e34084a684ab144c557419980d24132051caa903322d3c05140cd86da313a051c0a30a7a066408e80e3023e1b6c06682a51c660e243608bc3217503360cc80cd097e0cea0ccc0cd01460df4423832d0762047c08e80e90c36392412a80cd097e028c32286470ed6172c2e682c304ba0d641af8361098640c45ac847b03320f5c7368afd0cae36fc803476b89863a9c449876b0ac6157c2c185370d1240c480384791fc9095626180a3023a03a408f84bf226a10bc22883d90c9a40c412a90350bcf076c87142c384a20b0c2f386b30ad51dae2c382c30ba616c410f42c38586094428183648c37028c08e80ef01aa211c368914122d6130c06680a3023e186c322811d01c603a41968847097e034401c8e730ed6396c6f8476b8986224c8a88b888c370334051811d01de038c07480d50762211c368837d097e186c32684512282385230dc5e904ca45048b584c3229e44d2066cdc922fe03343b5443181da0472066cdc901460334322861b0c3e188c25f811f0ede02f40618847070a356c218913520622e5c1e190050ad5356e288811d01aa45aa066cdc922fe14f436d80a31b920e1406686471c56356c07484bf1aca0ecc1a88e491c763a9e26185d3112616c42d78537171240c409784b69c93028c6ad851101de0354423916a9c7740c42e5823f070a4012066c0a31ab603bc06a88471b920e1425f864d0a22359412c83b3019a0d4416e848f22d610c62618431226938ae2c18ee8950f12bc5434e15a2d6130c21791349c130e541c989c69b93028c08f811d01c637245548e330d823ef40684dc99b921daa6f8c4c709a2226a6e4c0a31ab6038c1be8d6507660d446e44de386f21af26e4caa922bd367e1bb81e29acb047c0514d638a5a24422fdc3770bf5356e08e80a29a8b003c00480d0989f3f740f144bf8a7a313c36d8d450146047c140811d013e056c33c917f097e125a624c14718913516051811d01de03b406a853d189e1b6c261917f0a223512627c3331aee028c08e837d06660ecc28884c301aa0e444238c4e98ab14b42958936989f42cc4884c4b89120b82621c52d1015304e6cf8798946f0e5c51b4c038e321e6c054838504c20d645404bfd95021e6c1ac8d6485530aa462a4bd9872e37c2051c0a30dd620625d1c06b08b12e1606b8bfc96cf1404285845a969f14f48c04b418c8a116257ec53709712a1e03483e48fef44e42a447e58b7e15aa3f1c52d0e2e1c646b3878b03ea042c2a447d995fa0f923d3c81106561f62375d155180508fe2b5823f1ec9196e1bb81e088a70e243664355850e26b217cc291132103f621c8456819b0d441a382de8193251483c88b4814b004c00680cc8147035405286430c461134228861f0c36114c05183851c6603f478f80c900c20be43d3820d0ad60aa47158bad228214f436d8ff30cb6130c8b542f98c862aa429e8e330db60cb41d883851e3e01840648de901aa175c7ed85111c760d641af8361041a15ac2398e2b0a1e196c34584830986135467786eb198a066e2208c4681fb028c1c280fd07460ecc052845301fa0e8c0fd832d0666028c3218385155203e40ec861f08a2113432285d706c21f8c1aa82f9041a066a1aacfe906a91f8e217842b09aa120c5d14355a24a0d522ebc38504ba2f641304355870a3a9a05bc5270d99028e05284530c36187c22686230c8a190c0518e33016e37a4064876b06fa0ecc1a8835506ae425c24385d6816f358c05b476b8a7a1b6a064c67b0ce615aa051c0a50146114431186450c8638cc55480cf226603f41be833307621dac6f480c90ac62d7410a8a8710191dae07e83b106660df40528643014638cc55484510c8a07645ae80c881fb029432180b78a7a02da064c0cf226603242499184819310ac1e18b06814b029429e80c922fe1b6c6cd80fd15523f6c272d1331031087e280850b08a9032655480cf019203ec07e80a501aa14f489981690a22429c36d868f22d238cc261864709c9032655480fd0fc61dac6f480a50c5603241d6837d0da23fcc1d98351212e) (ReplayFast.packedGroup 6 0xf6456980ff149a18dc2b78ab7148211542dc8f7b14692ade1b083570fca16dc51a864d14a609ec89140ff80aa2a8c2f48361069e09845c98b8700aa3fa47b7803f0a1614041ae850708ae189c02c8115013e03fc0478ab7226e18640984b93843e2e1e02a8aeb882e371a569c0551fd22a56872821494eb16d410f4a63950a2a5434b8a7487b3298c03780551fd20f644ef8215085e19f2548c04921b50f6633e85c314c601bc02a8fe907b210ba534c03b0929298e531863b1309298e02a8a630b261acc5834a6380aa19f4209821e8cfb371c02a45918b3e044c31e8eb28af709b408640558b22015433e90e5170e15ec21d8bb08af70154872857b0c8e2f023b6c50b0a0237fa33ec76d14c6015433e8591087a2c345e18a6894c71db42c88be517262f0c21e8a848edb1db457d4a4980be106c73e80951d02071418849ef838a02523b6c43b0b211d96348869b14b63f64524470380b62f4234ec26d0de1043608680491f4119f65ca858d17ee42c22c8c055174e43945e4869d00aa2e9c8728bc90d6a142c1b1850109f216446fe867d20991a765e986318d221a6c5eb8fd9178915ee35a86b121dd10962858e5080ab015457d43c180a23b8a10ac5ad043d01ee322821e80ab18c421d869d0b0e18c42bb857b005204cc02b82151fbe0f0433e87650eda2dbc6f6870300f6291401884251d023cdc575805517ad01ee025807a842b04cc10a469d8c621a744bbc43b17911a762ce86310af6015c31c8f148c6315ec02b86b50d6218c45e5858d0c0e18ac5ed8bc90b3a3c52318c57b02663f7c2bd813300ae13e428384990b2219f431885010d66142c35a80570796164434e84d509a625dc2b5846712f2187c22a469d8cfa16441e5869d12fe19fc35a86b306ae0d74340896b061e1d9e710821e8d3b015c34e8bc30ece10f454a47678d663c94871868716aa16d44f7469d97ca3c9467f46318d6a1ac42ce8f150c5618c43038bf316ee2fbc36b86971cd63be467f457b960610f45818a631f9e141c27c849108763f3c3b3857b00ae1a7401d858d17ca2eac571469d9f9e2a443b3869d17862b4c53a469d96ee1a745f24a9197e22f0c548457b8ae615ec5f547679f9e10ec7018bff0ece2f0c2bd8bf09c07015c212897c8ecf015c5ff8bc3149e012c00f8e9702261d9a5d5c79f0f3a36b46f68baa97b7191c5ed4dc39eba2fba5ffc58700ae1ad43588a271512007c3038641022628fc5464ad38d3a2a12531cad3087610f456a8bc314c501ee0d4807a97570f040008ee2971f1acc5bfc5bd06061a2210ac4f90a0e126201dc03b1f5d015e1f380571b8e08545bf83f507de2e2a5bfca4507d228f210ac05707ce371c10a8a4121a22e1a201ce03148a0fec5d3405780ae016428082150a16115a1f5cbaf17260fa45e4405787ce00c404a834f06ba015c5c78bff1edd015e1f380310126100c0098095042a0d3c1ae83eb1d96071402b903120c2084202bc03107ce025410a850b06c2024c20183eb038a3b2c740908902021ad4359834f06ae1ac41ae80a701c22dfc8b990ad2086091c130856b0c0e18ac02b8afb07d22bfa02bcbc9169a015c2d68a33179d100e01883e706ba141c00a8403171f0f9c10a8dc707d72e3c1f58bab07d22f121f5c3fd07d62e9a5c7cb8717160fc45c74b7f86c20d3c10882170b1a0982201ce811d9604c210ac3e7042a2dfc201911d0062017c04a8dc317c6071473e9092a24709b44aa4bff891244925bfc21521ca2dfc5c989dfa1ca164c3f28b5513be2a8a5bfc215081a103c5ff91230d2e1a445bf867d17a5448e28084f90d6a142c1b185931bfa2f5a5ffc6b3171e2fdc5ff8ba097ef1a5c3488b690cfa2e725ccc6b50a160d8c28084f91732164c6fe848917f61a445fb4403842a28f42c9850109f21ad428583631bfa296c8728a4d148a1024524848907c71a4452b42158d6a1acc891856b07c6448c88e83ff0806101c1f38215148944ee5298a3506c20d5c13d909e842b0d841ae8507006244f410a8bc51d023b2c0988015227340c472b51259d9607141705123a23a0ffc20383bf07ce16445228be317a600c402f8095038a1a745b7511d961243962c390ba8e531acc2dd8728966336ac598806aa02b16f45b69015175d1f9635a86b30fc9312e2458c4a9d873b0c03d4ed19b5a3b42871c6b30b7a1a1a7ecc6b317fd2d7e280859309f21ad428583631bfa2d8c33e869116bd2b1e5a6867d16be15c41fd804b15c6044c3d1870100f2006c2458ac697ff16ec256868697c31dd477146958b261ad428583630a0213e4702857117722f846fe869517fd3b462b98ed09c0b38142068fd89c0b1ad428583630a0213e45d38bd31bfa381286fc40717153b462038e9695573b647428bcf174e1144555467d8d661ac433e4eb38b923b447514e258df637b47598e248cfb0b5433e50db8c5e28ca4f7cf5d17d1277e1238fe9009216dc5f489df150a09645f28bc90c5e044c51949df9fd216dc5f482470092043451986351791276e4ed89ef063a277a868c401174d3a2e7458e24a1771ad435990d0a1631ad428583630a0213e45d08dfd170d401600c801b14c518b67f485930d6a142c1b1850109f237f42db869717f618b467f4b7f8d2240142448b7ea13f09b44e35097869e0d5c35883b30db12f8e84b8b8f07fe)) (q (ReplayFast.packedGroup 6 0xd5c7008add0b62114432282d695bb16c427c85071bf60d841ab8fd904f60d741ab8e75062e2bd456e8e03162d2b7673a8adc9c072c44178909e9c032c6c6ffc07b0ba937f60828a549bf73a8473c84908d0f157c34347e3872e0db428a87e303c537de23884d30921370e1d2823b054a36245fa81dd0b9a42e400a912b219d32261ac834b05b929561248a5498eb1ac436c495b818237ea438cc891816068c63a486f8a0621c4193886e8a070ca4195895a87ab163485141698a0605a2001c3d50006383a6dcc00d1ce136061978f889ad31d8469cc36d1e7533b6075908099a71e4c8bf86de99170da419283ae98af14e433e4c4d88020fa46074c4b89a2277a609c3a119e12ffe062825a97f71c643c58e2a97ef14dc26040ad815a314a5f9c4c720f12fb62898beb8efa131c8064be981de09f25edc4d10a8d2f461c08f5a978b023408f4bc18076092c64d4b9986c22e625dec1c11abd2ee61988d9a956f0df455b49df93be1daa5dac21704b919f6075867c975702a408d4ba7887a10ec626419b998a066c6714b99807609725c9c08d02392e1e36b900096fb41d454c4b7b86ee09340f14b7980760d841a7825c96ef0e041d94b438a2a2d0a5baca371ad2429256ac38b15a92136233884c96db132457c8a3696c72a8482e8b5f891a33d2374c6e9075d2d6e8a3878a9693444c3e94b438a8a36a43b54af99b721512577c139035d2b9e01d8f7095ab03146cb46c7871a180c3634343871a403a160c3270cd60dbc3be82c10faa0d0c59e4ad38c062bba567cd8121492b1e1c781ec956f0cb475e4aa7818a0b4a52dc37d14b52a561f78c1494eb0ccc04c4a718a7244b2534c08d03a1298e69c844118ad296e152832d05c1294e1b78ea894830a94196839f061928d654c89df9b52152a3fbc03b16662f945f78fbf15111e861d18fd28ecf0e8470047658af23f6a372c24b053516ae12585aa8d5f13cc6af46998a5a0e6c3fb4695863e0dbc7b2854a8d1b3cbc65f467d875235b231bc327214918b66098a988be30df4152832d150116f621f8cc88af70dec251c7190f963b743cd44a19bee2af224fc02d16f10bf617e8efa88f7157c2b2860a87ef01747644075820601d2084c0450212103403c43f18096007457c43e38aea17221ecc38120010efe1bc85f10a261afa1b1c38115050bbe326825f135d085610a8ced19be0fcc66942d585aa322c2518cda85ab128424f8c90842b085467083f719a1085620483f119a9043604c83b307061b5a07fc7590a8d01fe2ba8ae280af177485e860680ab00fc01d8b7d1fa100ee02b803b178a01547f48f6f01fe2dbc16a8bd30d361a4c03f40ff8d321a8403fcbd70b5e2f2202bc05700aa3dbc1a7835d1895015e01d80551fd23dbc16a80570b7a381c02a8fe900ae16cc5844057807601547f48057152a2f2202bc057007601545eb8f6f05aa1a445e9405780aa3dbc16a80551fd216d42d785bb0076015c5d38bd3169a2f245e785710d1900ee02a803b00fe10846e3407f80aa3fa403f85bb14e901fe03f80ff1fba01fc35780ff807601542c984f90a0e03fa03fc03b00aa164c27c85070cfa108403f80ff877629a203fc03b00aa19f4211842117ba44745d78fe90b26015c35a86b316ea01fc3b38b5480ff01fc7ae8bed0b6a2fa201dc0ff00aa164c10a810d00760bbc1b189df00aa3fa42cb805717622ebc5678bc30b5a16cc00d8a7b176a15ec5a4436385de01542c9810d00763dbc16a821501fe3fa42cb8aa3048e015c35a86b306c62ec45dc8acf178615c400d8a7b022618f42c88e0516921e843d18e210e8a1c045da829921321b8c1338aa715ce0c04829436380aa164c3f2810d16be01547f485b70c7a3dbc17785930226140427c86b50a160d8c6fe810d05aa085407f85971546091c1df805700921b9403c87010f461a545198b9885df01547b7810d05aa08545208a5721ca1d94526410d842a01547f485930d6a142c1b1850106ae13e41ae810d148228e43f28dfd0b6e28d41878a5b05de44ea086c21500aa3fa408685b30b7e4052086c113042a015455182471fd204344ef8baf169216b40248ed317690436089821501fe01547f4859700ae0f645e183e314f62db45a48019021a1a5c1368bbd0b6a2ed21f1c5c3022601547f485971546091c2c980570d6a142c1b1850109f237f42db863d14c60f8c23d8b7b0af62d0a23dcfe500921a5c5198bfa87b3015455182471fd22ec45bb8b570b6e18b40248a3317dd08561e586b500aa1acc2c9876704290d6e29e86d6842b015c02a8fe906b6085408980ff0b2e0f642d685b517ca2f0c1f18e0e87b311ec1ec45c1883e371a23dc11301fe01547f480571eba2fbc5f48bc30b5e18dc5fd801908f508561e5821514990d6e02b835b0b8228d47ae8a528b83170c1e580551fd2170407f805700960f64538811300f2006431b8bc31b8529c637d8e951c4918de7ae8a8c87b303fc5ab8b5b1786290c538435b8b8603fc02a8fe90b6a0f6431b8b5716c62f0c08983e306b62d445638697168518de02a8fe90b6a03fc372804b00ae044c31b8ea28dcb170c02a859300360f8c5e18cff15aa1a5c01d8b768c6f015c37243e380aa164c00c90050076298a1ecc0551fd216d47b78a5b0d2e28e416a83e281ff01547f485970b26015c28585010bd2) (ReplayFast.packedGroup 6 0x3a12151c72d0bba19bc307421f808a1da20dcced91c3e3e4203ac5dd0b6e15aa00cc045003201d2092c12505d60a8c388817481230fcc3bf83c080f700cc20b83c880af2c6c02b807b05760c444be803b0a160d3c280835706ba02441b0845d150e0c3c2db845b0f8206e424582dd0912087c4b1436181220d5c1ae830d0e520d8424483db17ae0ffc5d043db87b60ffc5b943db891242421b0c09106ae0d741868729170102461ae834f0806170c048848906ae0ecc77a868f061a2e04735868a86230d8402b807b06220aea1b0c05716360aec1a7835707661a3c4b684df10e60cac57b431186222bfc1f98b02862316fc1ae8357150e2cc2177cf57062208b216bc10b01b90aee03d8057160a1a8457b429d95ee0ae4589427b84f617d42f7899884f7266c2f989e880f72c2402b8b1b00760d84359834f0d6201ec14e90bf04f6425c323825d05760b5c10f848b05de326c5b782b917a50bbe17783db08022da415c8b9c87b71ac44bd89470cd6092c5f842ef80762c9421d8b3285af00ec1b0834f04ba25744a082ef08020fd416b824b164a3a8459442d7972a3a845d842bb807628e451884190f56295a13dcb1b00ae141c35886b3053a42fc27c914b04f50a761a7835d194e09ee85d8dfe80f72c2458d805706ae0d3c1d98c750d621b6c03d8e6b1e39087e01d821f16422cec15d8ac2843f2b6415c82bd159108560248ea6837306e420683ff147906e686f8a44812342241f5405780ae06e40198eaf00ae06e4019821f01220fdc04a81c507e1024610a82d700ae2b74048836106ae0a74133827b04f211444d982ef04962f945d88b570aea18f4708429d85ae015c0dc8add043e085401980910d6a101414e8b6707b616dc2ba86290c5626cc1258ab31f7a2d5a14ec6b108a20a7432684250fee26bc2f789b0880b085410f8057037200cc048850b0a02115c14e84251365087e3b681b8842b06e428585011bce2c6c16b80570372087c0198095038a08521f8c4f90a0e3c8210fc03301221acc1a7850109f2141c7c08095038a154c58483f1080a087c5b38f0509761ed47ad868e880b2d342048b5087e314042838efd097601aa1edcbc917ca18ec2bc824b16aa2ac4135804f02160a643a187411b8a1c1c7178204843f0d841ab84510c9a09ec14e821f0c7a18e45e5429d8a020d5c08a859a843f10944c7826d17de2f3c21f8a8c8373015c04882d7163600ec0dc829d043e0f6c64d8e77165e2ccc5188b290226012c20280171e650f6e1ed840313650f6e5e48be5149a2ebc089857907ea0fc210fc0910d6a1ac42c586090c86087a14ec09100761ad4358829d0b163bfc304862b0c860f6c64d8a31165229b45218b3687b709245428a7f144e29ec08987c4853b00ec177841902260a745998be5176218f43e2429d8832109401c803b049618ec5978b2900963cca0dcc05705ae2c6c01d81b9053a10641ed8b2f04962f9220cc03b1462092c52743db96360b5c02b81b9053a2c34177840d0c7a00ec2b7824b07b62c7c4bc8fbd0c9a114454f43db80761f942c78b3b0d222e3c59f42ef97822f2a14ec3cb00760a741778c9b148a00741ed8dce85df0a740dc8091145a18f42068113135e208c709864c853b0bbc0dc803b165e2f245f28a4d0c7615e4089801d040a1cbc39887450e020a7414c83ad007202441a784191562019404f8a8301a1106601d8b2f003a044c022826b00f22d54205806b17ba134c34742ef83720bbc5e48be5087e2a12177c1b9084a024401d841905de293c21f8a2685df18f4206811305dd109601d842515ea2cca212c24b04922a22177c2ef096a208a20cc3cb0076326c5228a7f1f960f6e3958d7107b62d343f2858f08310f6e0248aaa8373024435a86b10b16183a048c03b06c20d3c12d8eff1731015e16b8b090aee2c6c01d897719362e2c2bf8057179e0f6c02b8bcf0122422435a86b10c622f4c2c4860e812318cc01d8c9b171600ac1b0834f048e096c6e7872f1b8a1d143cf8ed521122f8c2038a45005a017c0e286e501222d34080826d0531015e5c586b10c8606e45228057048e183202bc6430076326c01586b50d62373c39580570c0e35c413385890de210665e986910f2d06e60dc803b06c20d3c358841883731db41b0850106ae0d74283802d0b4206e421282790b7e01ac77e8edb0466292425d41b9805a0d742838115013e06e4048476d80be1db24bbc57715f625dc56ec03b15e125de58d83ff0c7a28541ff85730c862c441edc3db1da91b96016835d0a0e0fdc02e8f271f0204c481845a18d62015a2cdc091220239322bbcafb05ae168437285770b36167c21d879797ae2e3c5a646e585ae25da2bbc57707fe42245f18407148a017c0e2844114fe194e01680948aef00ec2bb843b193515de31c85770056092c7bf45a180762f2c5998be50c7a15fc1ff85a10b36167c67f8b8f16ad168678483db87b61e7a16bcb1b00761ad41b086b3069e0b5c2d9856b0baa28ec73c85850c8a097456e8b970b422c3401d8af10496251a2d0c063007616845928b95049637ec5c5850b0a0228f408990371019168635986b50ad615b45c78e0117962f4c5eb8653179e00ec64d85d90b421e5c39586e49c0310040318a2d1bf713e42838ec909312bd61268a6c95bb2c6c2ea864516cd0b5e58d86b506c2))) (q (q (ReplayFast.packedGroup 6 0xa6c080811514aa314214dc053199a081460d802319b600cc3784223840a306c0118cdb00a633342e88cfd19d218f420b826b1db237f4085873918a21d1477f8299049633fa029cce90446318c0118cdb055e088c63182051836008c66d85a50c6a014c21e8c51005a04547b18cfd083a0b9a029c6350536088c631802319b6081460d83e707fe0ff467e8cf30b622a1c64880531466091c1248e7b18a10a6e1118c63040a306c0808ce90222314401684a70446318c0118cdb0e5635c414d82af88a2340a14dcce90446318c1028c1b0046336c2d2826d0e5a3a1411083fd00a60ba467987c11921088e111810b19d1088e1028c1b042a3144016804f04d6008c66d805f19d22b8467e85b1083a088c2bf829b0e561cbc383874505ae0a6404d862b0c7633fc2c08fad00ea0abc00a457f8046336c1028c1b083a16c41258e2719fd088e0118cdb040a306c20e805f0b6233a402780d51a061f6431a84371466091c1258cff0b02182c3238d0a842b10f46744205840a33343ce822319fa0814666804919d2044c10a8b2d1a0610ec1238ec519fd088e1028ccd0afe00742038590840b01240118cdb044633f42cf82051d0a3b64681864188a2318a102c01d0e6e35c46e282051f961d941f38c511dfe33fa111c01d0092008c66d84150c821f94631826b043e1bf437d8dc51ae21d941118cff0ab23bfc7c98c508fcb008c66d845119d2085468146418046336c20a85b100921904631845119d2340c089840b1d0a33cc39e848b150e1c0463f86e3192119063208cf3081633a2320c1070046336c20a85b1003a122c5438c7f19221b8c0d186fd15be37146818e9d0eca190467f479d880233a2011c0230f3a306c1fa8ce88f3b008c3ce8ccd07d233a23cec7d70f39008e3f2802318351f96674801d0f7f044c74c479d99fa15d43ce87bf183600742c8c59119d11efe3ce8023804633a23ceccfd07e633a2102c01d0aea1bec395879d00f2081414a85c88047008c5288cfc8f4b3cfc57140239bf2318c02c802318a200b479e81150e56129c4b28ccc8d1b123c68340239eba340c21e8ccd08463df401185ad0eca3ecc67f8d070c823eb2173cf6705ce016c04942e799b61a341738cf30ed712f416a89748d1b1a34648472d9eba336c10a8c1b0c6a1694080810b0222318c628802d0de233347b18f6719f91bc602f84170125085608982151c3e2a7a350c6330b32044c2068a3f0f4a336c0238edb192118de3508cbe8a6b10ec66645298a2619ac3df877c816f0e3c05b435d83f207dc279835c896b00c47cb429d83b640c42e641ff874a08ec13c8229053a09fc6da86f103fe14d452f90810943258c45e898112fe21dc3b58da90aed07fe2508911074a08ec13c822915920a740ff85cd06ca0d9c13f8db50de22b1c4c38963072e19ac19387e5117912861d2823b04f208a4564829d03fe17341b2837f12e507fe1d28db50c4607fa1a7c397191507fe1d2823b04f208a4564829d2062076c1b2837f06ce030c05e80a904fe36d43788ac7096a0d3c29a818d03fe14a44c384a111723ee445b44a1894217bc4c2434f921a243c1a788a2896b12d431b896111760e5c1938a2c8c6f12d41cb82290c6e17bc45c895f0a2e0f5443a814908ea05e47914637896a18dc25088b88c6f12844588b1d0faa1d8431b44b592de25c445a834f8bde128214ec34f074a1acc25a80a916f236d411d82790e5a17a401d8a310de22b1c14e8961094222c2564c3a506920aac156903109692b1e1d2823b04f208a4358838d158e40c40ed90cc958f0e3435883a5047617346e584b48de30e143784ac3864e1ba2129c03b04a51d0e26b87428623148c188429d853a2b72559c1d91b092ac601d8fd0955b00ec7db4aab80763dca54fc0491d091c0e0178702951b14746fb43c187e60f02544c57f1c910bde1d282f6950b14dc86c4a7f8a6e406a176c21b05d929ee1c3917c847f2c1c11f4a6d86463fea52bc32317510b3e01d82ce949b0e7c5144661855a1982522c47109aa13e2374c6e90a8d290e1a388c6947b1ac48784a3986322cf2518c38b17fd27a665589e8945b14640664a27871a2b4a4f4cc5b04da31824d7c0a3130126661b9876287d70f5c1f5497b837a0cea4bbc0ed19f52576289836f064e2b3c3be49478a26449c439cda71ab51fde1248ae48fcb400c1d747ab86da1e5e2968515075e03343ad80a91ace07d406a81188eff14b4268876d8a26151a201c4cb08051da62938ac6880714bc0b6840287ab0dcc86a41038206307213fc3a5047609fc0eb838b06ca0aac15683d50e8f02fc06380148e8719e47c24741816202bc467472984fe428c13c46f1854a370c359803b17321cb416f46e5801e0024065468f955a07ca318c2a5065e0b82304c519015e0332303c16d09922d122eec0ed1e2d16d61d480eb03ed168623487468b3714ec2bccd6d1e8e2a0a2bbc4c914c115be779800d1bd514062968b8489f30f5c57e43d584760f5225ac23b1b6a0f5613c8d9707aa096a212c23b017e03d482544199ace1532202c4711cd9100e1cb906703e50fc6195836f16e9095e33583271b91089600e8049171a0892129c25304ae0d92042c08b010a00521f5ce391cd90f6e04f80351add0d866b6835d868e38da188c679212a38ca175c5b51b5e17741de42bb809e) (ReplayFast.packedGroup 6 0x11635781fa807f000c67e8067000633f40008ccd1daa340c0128c1b003e15cc2e4859d19b633a40898fc9008a1902014c001199a009460d801f000633f42b98590804b00046668ce9004a10ec67f4025800633f401180250b3a336c20d8cf30b32340c0018cfd0d360152012c00319fa019c0008ccd000633f43c88001199a00940158c51193e2f0c67f8ce9000214d2013c1a918fd008e0118c1b000233340018cfd1da21e7c37e8001199a008c60d801f000633f42b98ed5043e340c63184510052336a011c001199a000c67e8573004e336c011879f00532b8c67440238002333401f8023195a01747658c7f0052000c5338cfc807f33cc01f800319fa009c3b58f810c6d009e0118cad00d60124257805d1b5629dc0138c9f00623eec25a89ef01de07fc6c08210804f01240118cad00ba3b2c63f8a771b5601ac257802718a200b44f78cbf1f123eaa024ccf3007e008c656806b00ba36ac6e68094807f000c67e8001199a00b40188c510fee327a011c02319b633a40018cfd000233342b987a48047008c64f8001199a00fc10a8c50807f000c67e8001199a44f408a8ce915c2318a00cc1bb0add000e0018cad007e33a400080191999009e6748001087a333200cc43b087a33fc5e18c50800733a40008ccd0b6610ec67f8a3b1a15000600c8c1b000633f40008e9f195900060138001000633f42458cf30032306c211849b05aa12f46488023193e3ec41768cbe807f008c64f40278032306c2e8800319f90066000800319fa122c00c8c9f1f6233cc65f848f0d3e341a00cc001007a000c67e80191d56336a00cc001091633cc1fc804b0796007400c8c9105aa069c7614019804632b4000800319fa122c6798dd1197e1a342be801d035a0ae47ea40038002123c68380030d3633ca001c48b0003014c66d801919fa33a431e83f3003233f402484891a0e15c40298cdb0b3a17240018c9f0b26009c02484210002318c02c803f18fe1e7c3868217012a024c77a82b3034204546488c510246008409f4049803233f40138cf30006327c03b83bb009101de05c8cfc80a7009c0018aeb193d012634d8d06804f0004631801919fa31fc58a8b171836006c013807719b601242078cf30906014a024cc1b195a012467e8ce9022601e437d8d710d3a0aba03bcc1b004e32b400c8cfd18fe006c1fd87bf19d1009e0008c63004e088a02acd0b0f6e341a013c01919fa31fc00d8003193e2c54674840d022628fc08540038002318c00c8cfd18fe009c0118575195a000c60d807b19fe162c02a879f1b8a373c1038ddf048e341c65f82a319d21a84681405599fa01fc60d8cfd00ee114402a407b9836008c6568cfd004e18e43b28dc50f3e01dc1f18599044501de2068ce88007008c6568cfd0aea000c3978dc50f521e7c03b8cff0c72092c03d807f99b601fc674407b99fe018c2df8451082e0f9468185d90c9a17dc35b8d0b1cd61b5a03bc5750b1633a4571807b19b5000e7e58dcf1ec23142000c01919fa000464f8575000601dc60d841719b633a41e08e8715c501de00183e70002327c0118cad003233f463f8027020e087c03b86fd0e0233fc6e287a30b16373c10382471a0e0a8c02acd030b3218cc1f140038002327c0118cad003233f463f80270006099c1378d0300aa33fc70d8c1b020e01de00c8cfd0002327c63f80270eca1cc43808639004632b410f86e30f8a103c6488cdb154a33ca02ac001193e008c656801919fa31fc013800304de340c2dc82670b160f2400482308007000c60d810700aa33fc77f8c511bfa019e31e8ce880ab18e4021c7650496292a001c023195a00cc0018c511dfe33fc31c876504961cbc3a2829902023c9a001cdfd0c723abc67f4001803233f463f80030002008400d8c511836010c2c9803f162a017402a8bc315ce336c67f85b91a06185c6e387b107ce2f82001c593007e006467e8b150006306c033805d00aa2b9c66d85b900a2340c6e383e71dc617143b98c510f5a2f0c30b8cfe80cf000c60d801919fa010e6568ed90e7a1dd457580428007006467e8c7f020e01dc0d481a3197e32440018cad1db21cf4380810919d1000e1808edb00ce08b41198cdb04ce165c1fd800280ef2c540dc8cad00ee042e5588cda817318dc67940779b8e0f9c7c886fb1bda0114771404399b60f04674401998fe010c631807719b60064656802305ae327a00cc5d11836041c0228eab05ae00e464f8c510492027400c80dd04ce29da00cc09d00361c2438587051b8a1bfc05c82030272006203bcce90086318c028858518fe042c10285ad0ba60f2c58a83e70846107c60d8cf300363a640d58cad00ee1bf437d8dc51bda0f4c1e8855905aa019c6e88aad197e3e3c64f42059e9e010e63f820500c2016403280631922306c66d8cad0046327c00d81230346010c004895319e63e8c15f85ad0566340c09f870f1d0908161028c9f05361704679429b840a327c16b829b19b50b5e01f8eaa8537081464f87d718362c545568cad18fe06ac00d804907f23a42102cce9004632b410287ef19e508160118cad040a0a6c16b8c1b0066024a16bc1130816204a14dcc7f004e0f9c21184151836336c0898a3f04473754681420581de2e5a029c47d089d008e0118cdb040a306c0298ccd0ba233f4674863d0446318c2288d0304da)) (q (ReplayFast.packedGroup 6 0xfb454a46c799aa101c60746b39986331c1fd8c0c841f083c12e4695940a0a2c4e846738dca018402d802288430cdc0638e6e882b20fc41a8805041b0e5c3774151871600543a3815103d908266eb8414803b0acc123856d041a32841048a89003a333c2108c1c8cb30cdc0638cb68acf0e2c6af44838a5a1e121abce3909810ac606383371969059603781b2818f0594063423387ae0d5a0b2c16506560c9c44140c782ca222419489d880a7014c42580c702be0e2c29e81b7046613440f487e884670ff441e832706d214441198c4310160e5c374423387fa20f4193866308e2149c35881d70a72143c21b84391bae063c1ef8a79098220cc33f83950d4e1f0c37740d78562159c119407f8e8e01fa063c0d702be031c0e6c48315ad031e06b80c700a604f452f8aa910961b1c405413d8926212c3f4885710a2210c230869481af031c1c5852502be13543598ad702aa363c2c781ed017e03e406b8e5d0cb204f482c874681af057c1c5852502aa07b405f80f91b1e135462480d70ce602141ee813d00da2dfc0e646b389aa149429e86db00a614441c58cf51552357c09984d10fbe1f8416087e681af0e2c0a98c4901ad031e063806507162a0a241d02b1b1d031e35984c301aa014c28884711552120c12b80c70cfe2fda12bc84b10ae095c41e46c790ae257441e46b387161acc0308a828d6711c457e40c780a6059c0639071101515ae34286830ad51abe152868516b10b2601d82c8818f02fc06346a18cae0b9234ec9e320b6284227bc31f064a2772063c0c7031d029e27b80a68d1b113c260463789861ba230bc36921d106163ca87610ddd03e60c2861681af1d1c0f640b98c06365a029c0f90d1a36ec5548511072e14f474d852d0716075c02990730a8e2d1406b879502ce1d8423885251c8e057c6af80b90dde221c4e0832b02d608ec29b83e10c6e277417d84c080a70e5c29684c3099a134444a888707ae0da4193853700a6407a34dc1850972017c0e4468d8a7a3a6c07c852d03ae11a428885490f12359c28089cf1b7622446ec84d113ea36244f18329067a18da320c2ab147903e607c89108c6f0e2c2928d5f198232dc36f86db091a180c05b41b7954202dc30186de828b2ee48228d9b07420c1c11d81d720ba368451e8145036e070c7f180bf002a0f8425e461782f600521abce61030a2e2207cc357071603e4541435782be0d5a2fec3a30bef3cd484785d98a763e9474945d1955609f22e4c1fd126d0b5682e815105aa368215ec2bd0d5509ce30285fd0ad5062611e904a81e30dbc13990a4808b0ea411d838b060e01140c480f10c323e646b6404582ee051402245c586e6078a2d0c5011ace1e2429685a08b3b214c067859d18a50c1e1c583068b833ab468d45bd8a2615242d6cda70f31167e38c8bfc8b3b02c405788c88b3714b437c85008b330e4c4fc45938d66372a0ffc397126d06360ff823d0319066e1d0837f04763ac46cd403f807e066a2c8c39513a516061ba8fb88aff0e042cd41118a2a23d2082c7e3020a0444890457d87022e1a273d03503590b5605f82d48887139c27586791c66125c2f4844284930924650457986561ba22bac6c70c063e7c3388b07047e172c32445738eb61e243e483af0eda1a7c893401f84223fdc00f451b8a361c5c3e48b7b15790f6636a83d88adf14f4727455b96b62a6a239c49708e642fa2acc75f08c2444a2a9c7170f121f243cd8edd0a9114d66b4879484a3138412845218cc637c214dc29b0e3913fe19690a689c7198c31844b586da05cc297868e894f11dc5cf43e3874614e41f187a089370f8457e448f948607a2241c52500fd111e0a98c492092256c0c2808103910d5e29c84710a4a075c0fc8d6d06c2063c1ab8ed6887b075c725906b087236da211c4d71e25107629c83d2882f135c67a44158ed2149c84a80b687fb0584188876887f314e43d083a31b4241741f1c3db03f50f4e29380ed03f20d8484780bb031d052e23c818b02963caa0c1c1790306256a1aec35d060b03942ad4189875203c40fb4049878e0e9c29281f71ada062427f895b00920c121e3c0e520f50f0628988730ef90c166db81e685db0e9c2cd42e78746166a16bc381074615e216ac1451f990afe0c08a8485730f1484642af8d16019a151c3d715fa2e24766847708f2191487e8b07078e364a14dc77b088d0a661b790a4850714842a94255811a0722128c08d039908962f78abc844714e480f421f86fa388a10bc32b035e3fbc353421584a20b3a102c6630d5507fe5e6872283d738cc33c8b9083730a947eb82e4835b08ec1a482ab04ba0c146cb41ab8a4a36dc24c41a99b5226620d3c37b04a905961908323063a2212089c0650f99042e28f86cc8093256c7a280a6807f00fc024410982fe42040e380df01ca0562081c38f151502e600a8165017e07aa03fc38b1c6d01f61a8828280f711b483b4079822a3d0203bcea50d91019e340800080ab144434c405382ce1a3a024cba7188900fe0cd8ba70b7900a62cf8224804f11b47a5402589c63782011cc650206314a00fcaa317bd000e4548b0f126500060018cfd0002333400f83ff19d1007e0128c1b0002333400f803f0f461c0410f8c63005232b4011800319fa15cc674842b022610f4228807900fa314468180470d42324465f83db004d) (ReplayFast.packedGroup 6 0x1e2c3e5850720b6255c2cd890e8a0f253c2cd890489f33bdc54e80968977135c66f40619c9a0184522445f8b72117a24ac8651142365444344938a6e2bf425d83df0d0608fa23bc93d086f416c49243cf88ee0f3a1eec3dd00d9041629b841508b238e426086850209109e29b84591c723a24260441587ae3c02202c53708b2115c75d843720790f3e3418660878714dc22b843921a50eae6d1869f04b90c2e2af8f4c855308ec7e1809300623bb213ac2571a9618cc6a842578c5e18e46a6422f83b61cca116c6eb18821b94788422390da166c440413d9b62414c117822d1dde3b3a090c52d15f21402082c5e30c510376130858d04b5026e06585371cda026c02b83648197141c32f8364818f142c78d80568137197c25b84bb07c23702029c4db09f1001602980051095014e234810519d501462688890803b148c3a14013884e00cc2174005800a0074063810516362c646c48013093a188c02883e707ae337422c83cf0ee2088c6e28c4901362fe2028c01d00a6031c00281051632188c028860300262c6c6c4813d09ae0c2467a405184760e147c3825d0bae192c372820b0ba1007606381050f26014c0638013000a0414363826704760f5c66e849d07ce2c6c58c8d89079e1dcc3858051003a14dc23884d51c821b4a00ec49d07ce2c6c58c8d8907ae33741e787770e7e08ec1338385003a2d7413a8ac5195d0076313849d07ce2c6c58c8d8907ae33741e787711b8a1a24312801d0809026e1598247002e082c1018ca080a30e1412e82610bae082c0658c650136014406e4105818e14f48c08f5e800b001426b800509aa004c0638005020a130c02985110f2604f48428c430a8e1e543b087a71206429414c86e2820b14f40639181000a3d7c26a86c6800b031c12b815b17aa00140908471055233d458c8013070a14dc34d810507560c241eb82330c3e1ed432b8b5d092a37747804309899a2142082d0850209048615480c7000233d400281210cf61a4c68442a9800a2d3c063400584ae068400980c7056612747af86c707ce14dc1eb8cdd08e2056c3c9901f061629c46408167079e1dc4481870d0a5a0e5c2a680051ace0db43ad85730dfd095e00980c70a7a3a6c12b82a919ea124c1e18b1908e213e411186850d060c2435790350b290f0e00982a919ea101424942a9818e2d3c12bc471002614f436f86c70616088e19d87a7198106561eb80a31e0603f20a0c3d71711004e29e80c7002645fc12b41218a6e11c425b83df055208fa082c471070a056c624818120fa39a47bc822306a2082c2dd86a08027031c29e8e4f0a7a014c20a81fd1d36031c3708b191b1214f437086c709aa0f9c2888471056612741eb84f919ba0f3c3b8870d002606840ad8c81000a041416083c2802719cc73981951b7e004c0908c810196314c01080af02811056145829713a90f0e14b86090642249a160c39312510afe26688ee836b145408240f18a26145447540c7903206d406384d508e213e4029853d01e2095c3018523071a1b3433a866f0ad903c606384d508e20f5c27c8a7103221c02063c0c7057e212a063c053057e144416080c7036a03c43018523071a1b3462186750cde151c11f87950ec2168c20a86851b9a0f0a2d1c5111886151c3ca876107261bbc69c87f2857f06d415f8053018e11a429b8603071a148c36686750cde2c1c11f83df08e229fc2b68b0109822a1434282b08583031c0da853700a6130c16086030a460e3436686750cde08fc1ef901f0adb08fc1ef8b070a6e29fc37d80611cc10b0602980c701e20afe29e82578db6034e2348cea818f06d402980d3057e031c238853d0db614442d784d71cd219fc12b84690a961e2c38c856c857f034c0da8edf05821c12069c0d3036a168c063c6030a460e3436686750cde08fc58383df08b20afc84282b10cb20cdc0638489197610ec65842bf83b20afa2d1c0d308e214f436d85110b5e135c73487070cfe095a160c4cd0d29034e26181d900ae11c429b87070926060480f83df07c2168c29b84c30e0e124c0c0901f07c20f7c2388e69036a14f436d86490a7a1b6c38381b51dbe382406985e9099a213c4ed8ae881a714dc26184930302407c1ef84711cd21a242b186570a22193c22880d3068e0d4c13085a7092e04cc266884f058220e2380c3370e011c1e38381b48c93297c34180f308a208fc81a81590c923f9c86447079dbe10b2382c4cd10891c0623480c719691bfe69c88408df70e343018623144e365c22c869f806e38d22d7d085066e031c660456d93c62664476423389b608ca078cc430a22202c3fd883d10ae214423085490f161e543b080f08787202c1cb83c2885b0a2c4ac43c38fd21fec1ea883c8547281444889e311da133c4ef40fd87ae14dc151818f01e603f20dac537093a11c47af86fb09ae1b1c1f383d71cda13e40bd818716362c6467a8cdd079e1dc46d681b50786342432b8e5f0b5e148c2878439010a03e41e2842c87871a7c19a8cc0836b0f9c2b683c3199e3a5c6c58c1d036a32022d1c5230b46143a37ec0331d5d1bee238853d08421b1c26a830b87ae33741f382e91cda13e41858e8f195d168e29184370872375c0ac8494879f0f4471483cf00a232bc2d18c651fc2341237cc3950ddd1bc622484aa8dc70db43fc46c7909a33aa359c6b30d8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8140db41258a2202ac448886d093a04944508891015621b41198215043a221a119c52d0a921e543b086f8843b0a148bf887e842b2244055886d0a5a15243ca8761072a14f436f86ef0f26221a092c3970a5a15243c48d6703e61e543b0878b0f96448406d81d50d5a0dbc35e829904d21d5c32a82b50249079606a826f03c9083e4f98799133d03361c2833b01e902d608e8ce5046a3292055c0ab016a012c1629085043a144c05a804b0156033410782150eba1f2c87a85f5105108561428214843b02d4066820f10ad02d605580ed14be02d406689d71102382412d40b5819a14f405a41e598de11641358db11a3102d60768a5f0db604f405a40ab8156273a09ac5bd0f3217d427587d0816b31c41358d1a81570aa4066853d01da297c36d80a70a7a1b6c508889100a227d4476854b0f161c643e5879b1ed635e455e80b5015604d433486650bda08742e040cd819a0794119804b058b0be441942338a7203b41e98a5f1c12220416288d8819b033402581e5050a08ca118c28510f9033629c83d303ca033411882c7045f0a1446740cd81da297c29c83d303ca0334268854b0f2a1d8411742c7872a0b161b6824e819b21941ca8515058a180c4458321019a45fc054833704be3dbc70542c58a7a1b7c44583210f260cdc69842ad83a627d44d689e3073208dc1bb8ff883cb0794154415d8a4e1b7c81c8aa10b120572154c20f1095079629c83d311da22440f284d10a961e2c38c827f953226b20f2c1e5112209fc4768c4b13c509fe8bf856e84b70dbc127c4d106563592119c28b105108c6142887e845f0e5445e836d164d029e05385ae83cb4074002414b8236047c074809481fb40c408d40a78a72052c05380c101760c140c781f8814f14e40a580fd06ba063c18280a682bb031c30540fd870e05740f2401387ae03b407e8b410025083e025820f009624fa116c9bd0bde26fa10fc21f139a0a544c5421f851e0a1c4d44215904e1f6c529881e814f35b41a980a706c1083e1aa89ce84070a5c4128291131d06f65e3876880eb394c03a419b83ae43ca03cc23b00f104b6132812d0b99065629b8db101962bf207ac7cb01e905ee26887e882d30dfc152821f1bca38c40c9856b1f4d0516018802f19123ed2069c80b01a60e74419414194ee3bc418084bc8097012c40c40f5a046167a06bcf5708be08c2069c4831015032e6d89160818f1ad484d40af88ce215203bc6b12072149c03b409b917a261c3cd80af1179014e07c805280ef01dc139404b8096034a047c3031d19022e26a83ea80f308a4047816906c9012e025808b000a2ee403c408b800a012c0a080790a7a026c1bf8d9b208a08ec1d080cb0a6e022c3118c131b562dac26081bd096d022e07d837f0a6e366c822823b0742032c36b86b1147a051404586c30a1e11346098b6b01ae05ec346409b9c861d9c2dc8ee10dd5024e3b3822904fd022e11d837f075501e602581fd000a366c1d0823b06fe14f40a0807901261b5c04586b1147a164c17b82fd05562fe460986270c4a09cc10740938c46031c07a8e42811714f4002804b028201e41eb81fd074208ec36b8a3d08e214dc04d80fb1b82130432e87b50116304a03cc0050096050429b8057012601e20a0c265049e04b62f48b828127366c11d837f05f6066c17b82fd1d1a11446094079809600146cd83a106fe14f403c82a9135e0ce203cc005009601e402b81fd1b360e8411d837f0a7a1b5c4268b01045a0d940498b47059e0b4416386c3212a096a049c37f00ae0e8411d836501f6370429b80cb0a46113c3468d83012501e602b853d00f21b5c3118e4301f60d8a03cc37f074208ec0eb836503fa366c84785271b424174162822f00f2024c37887b2818f0f5c29b83a104760dfc3118e411e36390c60980c70a0a03ec1b2808f1b82022c32e868c812714dc1d0823b06fe032c287809b01f611345fc80931825026e29b8e430ece189c87c8eb50981024e2f3808a811f0ab411584e6811737045f384c080f314dc04d80cb0cba04b434483df097101c60c38a4480c70b3c12d40618d62148c725405986b204c4718404b812600141bf83c30096018402c823300f2023c87f8de904be142c32384d503290186002804b0786024c1bf853d135e44cc285806080970f0c04980050a7a012c038805907ae14dc1bf8a9d0116136c70b8e4d1e3e398412d874b15960ccc6cc84bd06a21c0c03182e080e30f0c0258059000a0dfc29e8079011e43fc6f4802f04be096c285835905ca018e36086d680970f0c031800501260f9c1eb9133013e012c1eb8a9d09b637a42178e5b01f20502025c49d08d244cc1238b0119a23044652804b07a211bc7458771051e0ba46e28875064601c465a83b106720854159820280c714dc829908500c50f8e26a8cde8407080c64d43c381260f5c002841518821bac1e18f350e062912188c3d71ea2041421342338a6e0dfc54e82330c863c7a0a0c41f0b0a37d40a04093800a141c368884d000a141c36885d5012613e41889133182233844be8e4d07f601946684311800a141c04984f906fe44cc28583e30621141e234853d000a024c27c86d7135e0dfc283850b87462a7484283390765018e53b8dd500c63982049c00506fe1bac04b8c41005a024c007805b00be3c047668bbd21a5141e6b185110a92) (ReplayFast.packedGroup 6 0x1d540308f350336368421980a9088a17a405b848d19bd018600b82c70a961e2c38c8005108e1ac4288816900c223f444f893b13be2a640b589eb137a27f4719867914b60cb41cf814e82d31ac4288888105920d9c46c839f13be2704719867914b60cb40a7c5e90c0a053c0b1826502d10bae45689df1249031e4718a991345018600b8523058e2c0403080c705d633942268fa918be0d0e1358ca485d718bc319826d19c6338465e8ca4859b171c137863e858f11842338a1483233fcc4e04017800a0e0c00b86d10322130c29184711b5e39b42fc82eb077a0ab62e5865083231444166846903220ab440582c710650ab60028017032208243688511055a220449082c911b214b455b8a8f13810ab62888dbd0da20e0c15688ad10da0ae438d87150f262914492816706522bba0c8c017000a0fe4423804b019e064442383f90da2012c18184d518b10b3600b80050da233aa15cc91d153222b20c8c4c303210486288859b0685005e00b8121044711a40574121802e012c28880050242130c0bd819109a2088a0c8c4711cda291429183830d6207641d1818b032201840638439048a063c1b283c5057243ec16684908243005c025812110662754167c2951321048600b82cf009614441a1812110aa0a24414434385b2202a167c54b0f161c6400b804b0a2200141fc834305b2264483788d8858b0b3c44042ad87ae0e7415690b301aa3c0200bc005108e144400b84671276275444f84d10589005e1eb80050a220d542938ab51e6a368405d83570986005c2024357908e0d744ac4355800a211c1aa83d70a6e14441b383610986101480f80d502ce07c41ab436793aa24844c888d906c714b42ad43618a220d761628357923a0a2449d4355800a211c1eb851108e2291426a8e6d02ce101477280d501d207c414e886d12420184268844d1a290b161ce82c486871fec414817b14690c0e3a08a9685b30a1c14789bc859f0b2446c8ab713be270215cc52305710b264e3816b12410b0668c826b18dd087e1cd84b483d70e240f54203843e040410140758ad201d20a0c1411d7d095e31d825685330b641644217872e0b0205cc38d01710816025897e80c7366c11d83a10b9a0dfc0314125872e1a3a055c52f16d9022e1c686030d99014633786750409004e1b682f6800b02ac230805110ee004c0458125000a0aa449a852d05f2285a002c511055224d429682f706d626cc00284d10a5a151c3c686f30e2a0bdc1b6836906ce41cc06a816b0a7a085a092c877024a014400982a910ee144405584690532012c62182f706d620a2154c395072e248214cc87700a20cac26883d701161444154852d21662d1417b854701aa059c1b3878d082a050c16782990de6190c33f8bbf0d990aa643b80130116014405382091159029e195851107aa2a4c492917f1239022e055846708c2285402880ab08ce004c04588770a221344162893a81170e541cb891e802f03a46db401390ee02ac234846100a214f404580170db60aa407680a70026297c6be84611b0e0cac1d7875d142e15ec4784017811621dc055846908c2014400b830310a10c461b586e8860703b420e8a5f1afa0cac28888f107aa2a4c4f2917f1365005e04588770156004c00b4301872a20ca00bc04b015611a48b7401388d2134426a8013002d022e055846708c228540558469015e03b452f81431d12022a17cc51305f10bf6289836f0dd10bee1b582f685f30dbc17bc4d10af1065628a836d0dd10146055805108c22812092c53d02490146028853d1122049636d84d50249005e29b83d701da115c21c8e3914be0f9c6a090a1032a063c68e801701123a6461b42358efe0dec251878a84130e3c29381d7018e08d41c7906b15060822167c53706ad0ab68598b4501aa059c14c405181560ab42308511140a273c4988051058f0e745a2816714890ab60558469109602ac2308a0501da297c20e82cf058e224429c81d907ae10540a18e390686178c30f82d1066e273c47689f500a226b41918a990e2e0ab426a8b7085a30e2484386c8859f02ac163846108d2212c50284d500250b1e0558467141d0b165a290b302ce035418842b590ca2a6443f42998a6e0f5c0a18e3905d61302055c0ab12b108ce2f790f4824b134467a410586da35740d290a4815714440828395024a02ac11982150a5a15243ca876106560a644c3423381560494082839504b6244429691210b36152406a87891ace376414282330553012c8b742338a921e543b08c8b0f1a1bcc38a853d09a2093c1b3836d042e26741fe88ce842f180c11989dd11ba06dc06286630ed20464130825f02660eec1ac8353042d08ce11988bc84b70a344c2421584b624f20b2c28d12750416288853d020a1b6c6754105824a08541ce80ab090603542cd816502090a8e293838f1b422d84050806082cb41b42a4878d0e2a1e2c38c884b02ca26b454c88ed03ae149c1c780c7041208d630f90eb1bae190c05b420983ae149c06386b108b210f41ef820882cb01448bf89e318960ca447680c50ed204640998164846706dc33b8671040b2c1c53f4105815641b42a487891ace049410a8dd913ea0e740f98167090603543c686f3141e04141028289135908165078a050b8e134429e86df0f26278c10282a2820b0f5c7a88104842b02ac49842058652)) (q (ReplayFast.packedGroup 6 0x4820b4ca9b02d2151a053c929115a24c41c980a68327064c002427b84fe23b20c9c0ef0c46047408d83e320d6194a0a1c38711da0d3c46e4121867a21bc660406d9222001413d83a116ee0c64036812120ba368409980bb02862f1c07384d10a5a14442a3878d0e2a06cc037811c82870e8419c8b76824314f4002827b024215f2036c00504f6144429683a116ee0c64238852507a63cd4114819301ce04cc24d83e1098601b42a3806f1ba5048600283a104f62ddc07786231e0e050c08e827d07ee3cd2031c23b00c604821f1c0ef02850f4e1c08e3b1c8e256a191c7990efa2672031c0c500c50b660778623209d0b3e3c4878b1ace1c646ec80c684f709ec0028323059e0b641e8c93b08ce38ac1e1c78b0e320ae21decbfb15310b661d0837f047624f435884d11276119c1e182d8859f22f413d82cf0a5a144426885470f161c6454c894c859f14b400283a10a220dfc11d83bd059e1ac4268854706ce0f0e8538bf509f617a4302826516a62d7481880e70e510b3e00283bd0a22134416743bd89fe0ef40778ac6877b14b454789ec877724d4077862302850ec654c8387137e1b4455b43ab86f614442a94387959a2a644ce43678f121e2c6b387191bb20d8656689dc86bb19b4316899d06f618b426885110efe05ac3c587190f9607846bc81330cc6296c4d1435b84de13fc46e41a78bde069a1aac0a900c509ee35b80050a7a0c8c36b902120020df435b860d1a0217bc2fa827b0cda232a191c005058a0e84077862321160b5e08d811d005a0342162c3a10476418a156c5f311f509ae2fa8a228363233c14387fa83231e6c54c89be82430e040628a31220a3e6a028c46108d2208a00bcb07055900160c8805108d220cc0c88121048e014423480170a22001429b8857068633bc31687c90fa61fec6b3875904d60b5c4054191802e00140c88005024201442308017130e211c28887990f921f4c6b3875903622444135c52d073a07d40f9854701aa059c13541b1926a1dfc44a412180a211a409081b1002e00140c8c84713ae2484440851106aa1dfc164878b0f96416c0c84235a0d2447a0d8c1b100a2119c00b80051446211c2338235220626f211ac467113e24ec11a88fc8363014400b800508c214440d88847058a285c4df88a1127a2ad4268839d2166035420a42c5914223fc49e84d10a5a0b3c7c18a8f02ce27b41628ab6836314440d8887f09a2211c48e816b0efe268c3c58ff30f96416c4ce41b1908e440c0d8853f09a20d5c89a8865073a29142bd81671e6106c6230835b10da24d4456866d07ae15ec49287130f7a11c426a8a451cda059c33f8ff312520c8c0d886a900de170c217435b88c21444296839d1f0642cc2a3816701aa1e2c3e5857b20b623c413788dd0286290455b80a30c3e386209ac51102690486025882880a30484028804b002e0d545a480d68243014402580050a6e0d6c16b812086b70144288835b02f6166c1ab435b80a2012c00b85110a961e2c3e5835b0b36063a1adc54b0f161f2c028804b002e0d0e42b8799105102c605888a4831f24f43cc891c82d3134443440d793ae1e644c840cb81ea2362028c16912b2001400b805101ae0d0c261835b06ae0e8c29c87a101be07ec675818f0112047c238849f01961914030435ba10a0d5e268886c86870f8c02840d78686035c1aac4d111010d0e06b852d03de0bae28885490f161f2c4eb888105921df40c840d78a2214b42a487891ace0e7424181f301aa059c06b826b8986428206bc5110a5a15243c48d67073a07cc0b3848301aa337c08e841b010609ac06b8ca485b30bac436408f927a249486b893a80a333ac89a8005002e023c16c80511552152c3c587cb0a22211c0c5c343127901460028017011e0b642a5878b0f9601441aa83a30a721e840fd818b060a261c3cc88bd129a082c6c643558a961e2c3e58719115a24f415c8abd0f3636342208dc7198901462a5878b0f96144424a82c106fe142c02883438efa249216cc51103de0b64164888085b314440f2c39d090602d60f2861301690b3e450816b13fd09be471816b10c902d606a80b4811f44d40029085002e14442a5878b0f9609bc1678ff308ee0e7c5bb839d1f06120c0b38537011d0b3e0028017059e3fcc2a5878b0f96421421b8050859f09bc2a5878b0f9600140b480170a223e0c0b382c5092a0b3c47f89df13d90b3e3e5905b12c5023e0478342858b0e7c19682a51e920bbc02e80a285831f2c38c82c111fe1e6446742c19532312c4ce426f8a961e2c3e58005002e3fcc4eb905b1381023e53b808e82d305a4675419b8f9622b449e8225127505a600b835a829f0b04137826d18cd034e65a869719c102d613580b480c333941368ca480a321ac49189df1155005e00b9135000a018400b805108c21b440a790c10da214444788895126a05ac29689f7151e2adc4f2405180c20014368814f01a60014030854b0f161c6436883830a2243042918dbd0d920ae41ce848301aa0142069c00500c21b44069814f8a4e2a845af8f3481a7001403086d10a2243041624061802e44d4030804b01a6215416c89d481a7005c030884d0a96012c002814f01a6048618180cf188d034e3c786f5009614441fc812110a220a406985f30599053e167883280c3005c00286b10a220b1c2a5878b0a46) (ReplayFast.packedGroup 6 0x144462a818b0992151c3c5878d0f961c540c7816d1c7a06ba0c5cc55074228a4031819b0f161f2c4db87991439035e0538511000a035c84184d10a8e1e2c3c687cb0e2a062c5059103135a1e64508905d054604cc52b89f48547368405d905d078e36da0c5c511000a063406bc0a7000a211c2888c55054613242a3878b0f96440c06b868b05d60b2206bc511073e3fcc514818b0582035a151cc552206066c3c4878b1ace1f2c4db89371bb21e644fc8a4d1439066e288854711260f4c0a1c0e90335029e0538005028623b4423851111ee22b426490b706b60f0447f4143814e1444002814303b20ea407582a3210613442a3878b0e322b3413d89e3047636d4579838516ba1872151c8470287029c288800518aa0a8c26885470f161c64566827b13c645fc0a142a3800a31541518577216e1e2c38c8a990f961444162818f070e26fc2f882ce8547001485b8c550a220b1426885470f161c6454c891906ba26d20c6c931139e0b0450540cd86a22a02053c511000a033405382ad218223b2053c0cd0a22001405390c1210613442a3878b0e322b3413d917f13c5029e2888c55031a13442a3878b0e320b2416882c1014e36f415c418d98aa144426885470f161c6454c818d0546273c160893085471adc2888dbd076106365058dbd136d0336002818d0d16033447b806711c50336002818d0d16144406682a31ab61e2c38c8067018d033628882f905f6356c3c587cb108e2844066869c85f7211c50542f98d16144426882c905a20bae16082db80ce24a2168c9f902d624da0c6c005031a0b4428882a31ab61e2c38c827b1fe60e1a151ca1d0c5a26da0c6c00505460634168c8f711da23fc1e08ff311b906361d381d90a22211c5058a111ab60f043c589e31b1a0a941c2803b041606341b242a38a22001415182ad91ee236416088ac8547001462a8511055a24f41ab8931151e151c1bf892505461e2a156c00518aa144415684d10a8e1e2c2bd8a1d13ae0b061ce8606855b001462a85110a921e246b384d1055a282c88389ce855b144462a85490f161c64566837f05d60e7430389e7143a0a8e19680f4832741746d080bb03250a66099867914b501b6168864322cd001600281fd00d9094e1498a22842b0c7c549420986de3ee20dbc53d21b9066e041811c832736dc0cd80e7154202dc32182ac80db01b443b410588d216f2070c6c119cd01b608280e100da012c0aec985052a2532082c06d10310386036810500da012c07087fd000a03843c587cb00da42dc025818e81c301b407081d700960a8c0ae417b874a388a0aec06d02ba0384025851115521e543b0878b0f960bec34e415d8f1a1bcc070806d000a0e040c9846902ba149c36886c9076a198c18c817b0c461aac2e186508327001485b87891ace14b46ec806d0096064c4ff85bd1345064e288878b0f963fcc191898682bb1e2c3e5804b0685038603680e1020b04142968c4308d20572082c5110a8e1524234817a81c301b4025878b0e320ae43ca87610f161c643c48d6700da012c070854d020a1fec090c291119d038603680e10f161c64025827a81c301b400290b701c21e2c3e5804b08d20d0a070c06d000a42dc296878b00960b3c7f982c080db00140c9806d01c20a640ae40e1836e0822036c2530f2a1d8403680e10326048410b8c8b124a085414cc467127508561fe82170429094e03680e10326048400287950ec2085c645892501de14dc31190371e0e41ac21c8a7a80db01b40c989308413152c26783ba81c303840c9820908ce0572104c005127605740dbc461077505761ab854a81bb0e940eb838b047603146cb80dd0b2640d430e8e0c81c31e2c3e58193024201b4002853d01c208240ae40e1831e0e940eb838b047603145188d9707a2094c07080e70556057c00a41938a2214b45ed819302420a6429687891ace37644fe87950ec21e2c3e5806d0a220be41cb82330526322c0db89a107fa264a0dbc78b0f9614b43c48d671bb227f428882330f2a1d84002853d071608ec0628a311b2e25a4293834f05b606da1a7c397191614b46b38dd913b90be614c878900da14b46b38dd913e9083e2968511041d0a661a7853d000a01b409081930532057429683970f12359c0fa80d507a2144417c4299832604840368299000a14f40aec1d701de2b1c0ae4299824201b4002834f0f161f2c14c41bd807601e20dcc6b103ae0e3c1d282a506ca09041218527045608a48b39087037a2f1c2ff81b885f70e5c645852d05f6267217cc2f705f20f861b589be87a30e940eb838b0476031456a859304ff0374394420f8f121e2c13f8d670f960b4c6ec80c5041d0ab61d2827d211608a46db4299874a075c508869d0f3226b411d8a6f053228c205cc0c5017109fe3c4878b1ace1f2c6ec89f30efa27620cdcdb70cea19bc07382290c3a09f20a1c71911da28445668d9d070a278a090c1210326050c1e8416991820a4c46d4143824201b429e81930a221b7c1a7878b0f2a1c643b081430f261e2c38c860d1a0208b454c82ac824301b40c9812104fe14f436f842102d21e4c0cd41698eba1e2c0b4906d125234e445641698a2205a213fc52d0a7a1b7c210834f0f2609fa1a7c52d0a222f6a13fc7890f16359c3e58dd913fa238c11289fe82430014036853d1d36064c36f8b191b12))) (q (q (ReplayFast.packedGroup 6 0x27b2053c6171dbe27f204dc21719162492047c97f08d228bc3c4874d0a220cac70484c90a561ba4145834114da271a03cc06d002600144bf8469145e1e2c3e585110156002c047851112220a5c4c2807901ba17a487a8986811f002c554806d000a004c4bf851108d202ac51787950ec2023c04d800a811f24941548c8a8027002c03680050026029c554808f018a13dc28880eb0a56132437481fd042d03ae2cc89f9075e1d6c6b38a650b91023e06284f70a223824047852b09921ba2062c36b06d22672047ce0913f226dc4f389d305420dac0478617046e13b2053c511014e0314553897f108614ac264831f0a8e1ba43c483410e9a29b2053c0c509ee029a062c3910726382410b8843047602e2053c511014e14ac26486e906de0da44f6901d1079029e881885280930a144a64013800a01b400580130a22029c29584c90a8e1e243c58d670f9628dc40c80c50092031448e818f0526064c49d40c5a212445a053c01310a626dc053910903fd029e053836b0a220bda047c36b0a22164417b40139552004c288852b0992151c3c48d67146e1e2c3e580c5011e206206ec60300f1023e06e901d07a203ac04740c58026144429584c90a8e1e543b09103107a0c04645401390a60314053812700260b4c4f341278b2207fc07583d0814f442462a401386d20c9428886e9099e029c509400b80da0014005846912fe28bc3c587191c8a22f2005c06d0a220014009800b024e23dc47188cf0a56132418f83930621049e1b681270aee1e2c3ca87190ec23aa406341278b3227e410a89b6801722f40368005002625fc288852b0992151c3c48d67146e1e2c38c82b906da0e1c54c8d5d03c60a9441481330152049c35883890cf238cc1728b35208e17847f5800b023203ac122412780da0db4288852b0992151c3c5871903c602a46ae813315320eb41c387891ace28dc15c87cb0a7a26fc2bd8233224e1afc4de8663024e264436d8a6315460a9409d82e4824f14ac0af40138a22049c09a815d0a5613242a387890f2a359c3a68761146e05b400987fb115a2364471823b075203ac18f839302de09e4863821b05e5004e2a3878b0e320e141b681e30152063400983910726382410b8843047603ac0ec8e3316ba09fa0c6c36d0a8e1e2c1c2818d072638246ce89fe831b151c3ca87610f160ebc18f80f713fd05b629584c90a8e1e243a6839502be0d041b68a6d11c5057e1ca82f682bb144409a88f70b3227e41b6831f218e1d743af87190eaa1d646ae813302be057450e415fa2fe286c2338a9b0a96130c221415d863e0db4863875d0af6093a09ac4f7026a14ac26485470f161c640ae839306c2238a0aec5470f2a1d8464586e906da237209ac5990269049e093897f0a2214ac26485470f12359c51b815d054a0eb429e891112b23a6c559415d872a004c45e413593ce0f5447b40f78f960dbc35f86e90bd20c6460188b2814f1494062838b014d01b6036897281af04d44c540bf90422a643fa407984760e9c1c581d71b2e09745bc80bf00f20d9413c80f70359026e1c582ec80db01b406b8aa90135035e40c815f02ba026c002897f01ae066a0b5d08f0bb241720afc09b0a2205ac0af800512fe13241c082e7035d057e002897f073e13fc2bf815e82d7001404d897f0a22066c293816d0d1617f416d852b0992151c3c6871502d627741948b9b031905b629386b1073e17dc4bf85110a5613242a387891ace24440b6815e835f24440b5896a8337258c1e0898682db05b45684191855e210a0b6c0d50125026e0028819013606440b6819b08d20ef44db89bd0aee43143c4878b137e1d3438c86790ec62ce419f8341026629b452d80c682db11a40b6819b91fa0a544674191860611a409388bd17f63e740c8416d8a222fec1c3409b8a22206410284c908d214ac2a2878b0e321e243a6809b117a1d8c19f834114da25aa04dc09b0a22206410284c908d214ac2a2878b0e32001409388bd05322ce2093c53d0941026e2888819040a1324234852b0a8a1e2c38c809a81af13243688b6280db01b406b8973108e001462a83810a2214f4093846712fe13242a1878d0e2a05b48008e2d06321b5c82e813312220636264866682db14444bf815f92220b044ac412798aa0e0429e8a1b12761324093816d200238b42a383190f1a404436b404981d60122093c93b0582275206bc06d01ae049c29584c9108e23b4507857708ce1e2c5a187cb13c608942b78a10824f035c00282fa81af01b4288800518aa035c2648547024e1e243c588ed126206345078d670e321f2c568816b044a09ec06a89f5158e2842093cc55024e057c0c5c2af1251057e28884c90a8e1e2c38c8607058209bc1678367067e0b241aa81e2824f14f47f984a081af31542888a1b141623dc49b8a9b0f121e2c6b387191bb22b344fc8ff313cd02e607585e50b69029e0af81ed029a029c6db8e311cad029e0748083023101b606b81fd0a22001405380d7024e420c26885470f161f2c3c48d6703ae282c05c8931135a181c0b58ad10f320e444fa80d51422149c1c7818b054a06e4121827d0c4201b20c5c5110a8e1e2c3e589ad0f3228440b6878d0e2a278c19490088173037405c820f1261049e0c580eb0cfa16d42798f350f5e049c4ad805b80b604720c5c3a116ee0c64514838100c6) (ReplayFast.packedGroup 6 0x26e04d8a1b04a22aa416e809b051a14b450388e70ade28240d3c37b1f71026e12882dd01362aa416981a7051a0be426184cd000a0c06175897885f314b447e851520e6151c06a878b0e322eac48441a784a2069c50688e905f2130c26884cd111a0bac50042f986f6144c1ce852d168a42cc2a3878b0e320374170c1a10015069e29682e1098623b400284cd05d6119c0d38a0285d711c429b83d7011a10a41e280530872038c22b42e18a7a1b8420b800485bb0394128816582ca24c2169c01d00090b46168828d050a246a168c92d0512245a165c4cd1be5094606589c084370e14165876c81af36641a8833306fa42a2065c2eb01ae0ccc1be82f90a260394490852d0196056c1288f5b1b320d441c882dd05c20bdc10586631892135c10d81cb1eda059c2f486b903e50946199815b06fa3f1c6cc82f706a2135c0afd0ad1aed032e17582f901ae057c82a82050a26356c3c5833306fa032a0afc0e505d60be406b89210a5a144c82a815f103622fc1bd846920ea1d8a0afc62d20aa248429681050fe10506263897e81af039417582f9124214b406b839706de15cc6b3854d03ea059c06a82d10986131c2668a5d02b60b4c181830102be0944046814106321e5c46b415f899a0dbc28982eb034223544e280dd1b223cea0a0cbcd02b60944046814102bd0c0e0ad832f04a22742180c2eb06de0e5c180862d131a262404683210f2d0c0646888bf06424442169c20522310b4617c836f0a5a0e5c2b98d670a9a07d428982eb0342151c3c5871901ba297446c40d781ca0bac17c89210a5a0c0426184c7099a0b444e4815b1892035c469862d0756262c6b38205011a0b4c197818704a10b4e4e18ebf073607cc0fa816701aa057e1ee815e81af111c169882b040a02a423480d68603039417582f9124214b428981a10a8e1e2c38c87cb14ba234c1bd8d790cc60c041c28df113860e6c5a280dd21650c06316898a81bb013406e81e08137081404d42f985d6275c00e8e5505ed0b4626389ca81fb05cc34c40e581fa039416889cf153a0bbe6ba82f685a30bac07ec0fd108e0bba07ec2f900960b4407e82051aea019e345806713b90be617c80fd10790be618082d105de2a7407e897f05f211a4295907713390c06177905505a10be614388c085df03f407289e285a303f4173428f88d63d2a013c811128a25bc013897081fb03f40728fc112e505b6340884281fb03f40b6417d801622420b6c00b02d903f607e80e50016211c44840fd81ca002c00285150fd2224444d84690a5615243c587191f2a0bbc7ce800b0fd20a3c44f40e581fa03944e04177899a065207ec0e505a203f407282e681fb03b42ee817702fa03f4142894081cb0b4407282eb05f2443417bc68b0002271c34089d283f336cc3c540e581ca0b4207bca9910f5039607282f705f24434345800112fe1a0414689fc81cb0bdc17c81f901ca0a1410188ce81cb07e41ca910d0d1600041428301070a03dc30180e5015228b4190896a81ef1a2c0008515072a25fc29584c70d02356c4ff80f70f150c064db868113450be61d382a5065e1ee217bc00b10ed0bce142828d13750bbe00588a083f335fc82480c1017607e2176d0751c890b46168895885d7002c44042d185160b4441e42e78016221a168c28b05a2443c8bf82db851a2152168caa90516215c288839505a2443c10283850a56356c263878b05fa1f2c19091270a4203da168c28b059f002c3f442cb81ea1e2a164c36f07c10b16150839906e21d3a0c1d06502aa060a0dfc087037e3d4a15cc00d0012067a156cce307ea335a155c069032d0a8e6718cf707fe3322041c0890106005214cc50d0bb909fe0f5801484f30bbc186426f8d622b1c6c480e70539098e3488000847b03bc312827c83ef16c422c40b78c0a19d405b40e584be09841058353047a18640fd81f709fa03940a3805882af148c337808a827b312409e8081206104f605e8c4901f204f40ab903083f3186427a84f303f607e41a880e5060a2e94098424f8da229d2122d0ad038d090e3118be8847302340438eae82930aac0a48f76846f0e0c73383b283a302340e8423384563b1a118c671094d08961958402841f3ae418b4203841e021c10140b9847602e210fc0e90029060e0c181c6843702f481880f90102073a10ac0ef1725083e46385dd06a605dc0be91390c31080e2ee80ed02ee05f40af41d189c2074205ccced075202e2100c081002907fe15290ae82af03a487b4147828e055c00a41ed82ce3c2a0f5c23d1cad07661908a928373136c85041af85c61b0413141ad886a18542f582390bb5066e190821e8327082c00a418fa0623dd408f418d831a08c4446418d851a0a2443c416d955221920b0c2a505c9057e818811882bb18d467c413b85963e2a09ac38d0c0a160c36641278baa3382075c23b074a190206ec12314b103161c9819481571a0429440a787361a0436540178706148c82b86c90bfe17e433780171bad026e101882e811f0a940b081eb05a501e64d58fb9135101b61948836802709040bd400b80da004c00582911299002e0368013000a25fc0058079011e2aa411d8469145e1e543b0878b0e921e243a685110156075c27b829701360ea40538a3d053e03144ee839314d9031629383690c2e27f451382010115029e05389dd14a6)) (q (ReplayFast.packedGroup 6 0x2fc36d80cf015a0d52001c1070016056c02384c30046006c0fe811106fa0ccc2428bb30cc6133405f80028223229c316892e820f011c011801b01ee041a087c5130a2a2332083c00b098e13344bf89a5189202fe04280cf0c35011e5548047004607f408380f70a2214b42a3878b0e3202fa083c8090fd618b43ff40479552008c0fe804701ef411400540c983fa2472023c0f1019214b402381050a5a151c3c587191f2a2312064c917114e41b483c40b1814a42b2023c8eb20f226aa011caa900461fb440b862d1019009e3318bb28047008c0da812080470eb40fe853d019e02c436d8c528037002c00d801d15520324261801b0016009c1998319008e14b40ad81c902ce03d41a180f10016056c0e481670a7a1b6c0678c1d0046314c06a810f03e103d689f8124808f002c0fe8047004d032600d800b004e0ccc29e84228037009c0fe897f0036131c0058281066625fc19783190192011a069cb230e4e1e0c16140c98a56034c0648810808f0ccc3fe401b8566002c013833312fe0cbc133853d0db61a2c60e8001098e068467a897b0386324c6408123008e129400d8cdd1b5632bc17885a90e76089a069c52b0a220e5c5a286e902e6034a06bc1730249034e1b58942818f1b441da40a5854a1bb40098146804f002c6bb81fd0016009c052801d02b638cc33c81c705c60ae482340a5804e031c0fe800b01ae054c82490b5014a071c0cf84b109b600042ea80d281af009c06384c303fa002c26b897f0a5614442a387890f16359c3e58187164625a44b389430f0222ca013c00b1caa0e9406384c303fa14f4013837d076d009e29e86e1183a1ff42968511004e41cc083881505262032063c4c303fa429c06380d701461e4a06bc00b0a7a1b6c660890701ae071c0b38511168a0e6c4b540d782b6002a063d0a700163954063401383ba004a063c00b03fe0a941d284c303fa14f436d8c1d02b6135c27080d7038e31540cc8ccf02ce33741f786010a8e1e246b380c681af12240d840c7921615344b6408f928a250c69c88ae8017023c1598099018e14f4005826f09fe1b6c27f8e9b1695002e00580f6818f0acc04c808f0a7a031c27f8e9b025a3622063c08f040a002c0be408f811e002c26380051135023e00280f518aa002c15980c7011e14442a3878b0f96075406b8aa900160442047c0c7011e08da063c0f51552031a11bc00501ea315400585110a8e1e2c38c82b482230444450889110ca08761cb834081af144419682a506fa14b42a3878b0f96228443f8de31502198c06b413d91be04f44cf41d590d61e6443340f7800a05f444d40c78a22001462a854700161e243c58d670e32075407b8b23018d03de00280f710bd075642c8a9910cd073e773811c830f24340c3890083632a8c24582e2834f430c3c5418d8062450a0bec49d0d1638fc000413d86ee14540f040f5856607f404cc0991fe603d2088c5130a2a218a07ac00b009209440728aa910da219428a84c7073a2d140b9888a814f2c8c0b98d670f12402c6ad84e90a82029a04cc25100920264005817d01ca21b407a821d114103d61b785130d5a07541ca852b098e251c6ad82fd20e62d14331878b063209a406d81710e320d1452c829f01af2eb442d4099809214ac24e8251013215bc00580d7072a2aa41468861113a225c10d40d78a5622344478aa9034e217204cc04904a203942b780990319026e28a8d5a81332aa404c851305e603c204cc2c105a1012604c809b00920df407280d7040a3e7407a83330646044462a83b3143a0d441c8893711ee2a04392878b03e607d42a3816701aa130c0e7811b0396020405e8ba481eb026c09e40d78132026c02480f5049e28744db80d70c5a23da07ac049013602647ce81b1001603d443d41b181362aa447b40f58c5a226204cc049013614f409e833301321b5c199823681370124002827f01ea29d47e3809b000a0ccc1be82d3076503d6072825101ea3e74190804b0a220c5c414804b0a220c5c0d8815f8c5a215a07ac00506660df407a8a751f8e36641a8815f0137312405180870102026a0afc15f000903d67ce804b01ea0c8682a800481a7213406942d386a2057a13fc049000a14f413f415f89ae056c0af4201810e080213fc01d1c2906e61ed81ce830f0efc4874049809225fa09ec00b113503d649e891d0c5a22b204dc13d04fd0126169833f04a2001404d8321003a01241028511073a0d3c26184cd06ae03d41978187054a0e14238815b2086124a07ac36d0a2214b41ad83ab01ea359c2a481f50a9a15ec06a81670eba06e479d89f686b70bac50b4357899a130c17588f0869f0e742968547130e03d445e433f800a007428884d705a60944190831706860d3c175833f099a28121aac4cd11c90d3e00e8a108687012c3fa88490c5a20821a0c37b0a5a42cc5a285471b52037219fc39d0a5a06848598b450a8e1e2c38c88ed06f60372192c0a30ae90c8e5398204862f11a42cd42d381ca094418b82d3000a0c8488a820509ae0c8c26682eb126903d61c2836f0f161e5451c80f486470e544568d630437065418c821a85a70b4c49e432194ba001218bc0e5000a0944169831709ae14f417586db125613342308d48862f012c3a988068623056c26b8bd48607144c28a88aa85f32cac2a641118a26044216ec0870029) (ReplayFast.packedGroup 6 0x23c04380b3a21227e2055c3271525021e04781fd010e02ac4ff89a3138e430414489fc815742041e3817f0662037c0a482dd0211021e0478087221227d2043c0ab0a56023c059908119da0f1c0bf80df0292056400a80870212072418c84c3032a29841ca878b228e2642059c51513462d6c6ad40ab811e123c88488e2811f02c488682fb072602c4001808f063602ac8868a93136d02c6174849d055d02ae247910d11ed023e0728c5713cd008e263802280f71a044714023863a02aa00dc939052624ba001c023011e0acc00180e500f6006c18180490196356c3c58719050a4574159800301ca006c45682b300160ccc1be80030092039403d801b0606356c3c58d99019a24f2047c2b30006039400d891c80f70acc00180e50036002c72a8049093a062a00dc2b300060124263801a80472974005401b8016297400d85150a26008c47f401b801629741598003009214ac2a3878b0e32032c1ce8b4502e242cc06d80d90036008c00581a100f60a14476865b148e367a03dc2b30016068446785fb03c2291c0f1401b8566000c02484c70566002c82a80230006012424e807b0a2614547e3801a80f70acc005833306fa000c065839d02b62d140b3824506a20eca011c2b30006012403d84c7004501ee159800b14ba01ec72a80030196012424e851503860a1405388c280470acc0058a5d00f6395400180cb073a012429581a12166151c5a280d90f121e2c0b98d670e32008c14288df027a367c05981988047002c52e8e550046230a03dc00b0a7a3e741998a7d06a20432013c07b1345008e15980030092032c1ce8515168a05cc4d1401d898e0d02001c003001607f452e88ad0046007400181fd0c5a243a00ec1fd0006009c0058e55003a02c448c84ef122a131c29580c480f30a4440540278006002c0fe90451261008e06480038006002c52e88bc8037238405388f48007023c1cb82b3001629740d0851506da006c0018e550046002c0018e55130d000e00d808f06da14541cb82b3001629740d08003017e008e0d8802709860d02001c003011e006c1b683970016056c33c8e3301e2011a00dc079011e002c52e801b1caa0cbc063401b80f2023c1b68515072e0acc0058a5d0a5a068400d80c701a60c6410e916301ea130c3ad802701b9006e047836d072e000c011800b02b619e4719801b01e3130c5d98497063208e43cb40d381ee26d203cc00b062201e205fc0bf228e1d7205fcd3912d1023e0058a5d208a01e472a831101e2023c46288eb11ce16b46ad408f80f202fc316800b208a3954508407980060b64011c00b011e0cbc0118a5d00f23954069810f02830a4c45c410f8566002c52e80790046023c72a832f01a644fc29681a10a2a0a4c08785470986050401381b08283356c50c410fa27e1e2c38c81b11305034e45780c7821e44fc1cb852d0566002c0ad81a1018e151c2618bb30cc6034c35e8027033e1f22069cd5b1369031e087913f0f121e2c6b387190a9a05f44a5408f804601e4159800b14ba06840ba913f011e05043ad875d1ace1c643e580d3018e0a4c59188f281a70a4c0d889fb03362862047c0230566002c52e8175227e0e5c03c90450a5a0684087894b028e023c069854d0986009c0be8d5b119105f61cb852d01ba15ca0a0c293117234e44b340d38a5a023c2a385151186034c464402380f2002c52e90450282395407889ad0046061c3cc87d30dee2a646ad88e68047002c82281411caa26b43c587cb0045050603c800b14ba41140be81c30a2a05d40a0862d030d070e46f80a711cd05d629e8175001506660fa81f3009a048c51240798566002c52e81a109ae00741888079227e06641298293004e22e40d8c513072e14b428d819f81ba1062013c00b02b61c64390875d0faa458c8938319004d066689f894b03622522047c7950ec2023a03cc2b300162974822801d01e214b40d0807903320de43cc87c90fa6359c37b81b113e223a41cd819e836314b47dc419f83e603766b380dd03e90666475855b141901e629688c513560dec03c41879ab628220a0c7890f1605046b387cb030e0efc4f88b23140d061e504817313e505f64cf80a7134d05d68228e4e828f359c3ad913f0ae6233469c89a0828314b43c4878b1ace1f2c2a681f3073627c44f988df0f02267a083c469105103de05389a0807700ec7ac402381ee008a063c8e1077e27f205fc0f7135901ee4fe884300f6238a011ca0f077e284200dc52d0a2a151c3ca87610f161c643c48d670016006c1c480bf135a15346ae8bd90a6a059c09983190046268a05fc52d0a2a151c3c587190f12359c005801b034212744d690730a9a35744848535009a048c010809d02ea1b9c38840b1842e076449440ad852624ea023c5150a5a2d6c2a34023854a0e943188d8104660c3200dc3890666031a001c00b0036000c35883890046056c71986791fd60b8c89882e5038a0d4415384971dce00cc5fc4023854a0cbc05840039552000c023801b001602b44bf8c490046133405f884e8047006c005815b0046011c00180ad12fe0d0c19984c31766198c0fe8107028214b462485111bc61f4c3ac8549017e33ba0a0c8090c5a1faa056c4c7008d000e554800b008e008c00d8107000614b4056837d0666121408280bf057e04462349076815b002c29e81411892)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc05840178da2005a028c01f09c2001c82a8023011a01365c9811f00a20cc4026401f817618b4043808f0176145400380cd0a5a007c069917b0a8d034e3c587191b3e09243688a16803f023c05d8003003e130c0234087811e02ec28a80cd0a5a000c04380d305960ddc38c87cb1b3e093435f40d3811e1454003852d099a151c3c587191b3e09243688986817702ec00340879cc63fc410c821104263da400f80870012157c55c40cd811e03344be89850a5a0a3c4c340cd800e023c00183830a46175481d80bb06ee258c4be85150a5a133400d85470f1a1bcc06485c71309032664e82b7057902ee82a88bc811f008c48840799a8a045a038c8cf020e0322007c00f1c59014604681b914d101360468b93023e027c06880350072072472d82b8801f0d2c007401b8a5a069c2a3400f81de3ffa003c973000e01e4296801b0a22023c026897f001e034c2a4846900a201c440f400f86d214441cb852d063618dc007404d86d21444026408f8036043a007c511072e14b418d8617024a1d6c3af81671ace1d640fa854901aa4284028400780f2006c003800f01761444001819d0a5a03343af87590a92151c23084c3011e0422066c20d0177000c0ce83970a5a266c2b98d6702aa079c2a681670176265c05384c713260bf4056831912b602040c1408f811a05540e881c9063203d203cc0df003701e4296851100360334148800301ba0dac10683970eb6359c2a68167148a023a06ec291107901e6066802300f102ee0aa84d708e207a40f381cb03920d2405d8081037d033600d800702aa135c56b81e7007202ec0e680f904a902ae29580aa809b131c1cb80dc80370a44001801b12fe033402685111ab5006e4bf8023000e35840f483470696006c62a80030a220e5c0aa810d0f3203c43e984c301fd04361cb8d6106d627b4055c4c71585006e055853d0db6183468085f5003503c63cc85f50f922ba46b3831905f102ae1429063124101363ca8761072e1bbc41e400f9ac2001e003804d001e008c498851504f614b438c878b0a9211a4425400f809a1454003800e809b23b4003c00701aa02ac078852d072e07d43928719153202ac078852d000e03541cb81f51ace1d6c0da804d00061bbc40e40f1804624740118079009b001c026852d01aa0e5c0fa8d670eb603bc07886ef021d03c61cb82850dde0942026c0df004602ac00380ef009a000c489828504a102b60bc81488157001c06a8003015602b4296839703ea359c3ad80f106d60a4485283270fe502ae00380ad0a5a03541cb81f51ace1d6c00180ef015603c637788c081570a1446c40078046000c00380ab01e2145408689171042265429680b388d202ca086c023000e02ac07889310a5a044442540f191da02ae05580f1036a008c89440f1800e2062058c52d01610336011880a8157048400387fa811f0c245614007800e23b428a800f804641b413d87190f1615242a384610986281417580f0800f001c01182a9001e13841758c55021a023c1428003133a03344db408f93220944011804d855202aa007c00700460aa4007852d021a023c142810f009a26ca087c0031339043611788d8801f001c0119116800f001c5c982430c460b5c22c800f087216fc3ec410992ba26c207ac1670249033626380cc811f14b401182a904a22744026c32702ed001e003804d0a5a023c47489a90a2a2a6438c878b0a8e152426180f4820b0b342e38441082212941e6855d0d4503de7aa80751c7103d62308a0105d6131c503408f811e01340038363135903c62638a0a813b13f4284910a811f001c476404d804624c4003c04d000e131c2618a1b099a0c02003c09d0342023c28a8007072e14b40c28a9a800f14b42338a9b22421e243c58d670e32001c2a6409d8046027401182931239037e011891c815b008c456404d8a22013429685470f2a1d843c58719072e2d1483981a10dde001a026c023009a0276056891a809b008c23383c30a95008626b82ea800f013400181691aba24240108123027e027400340dd8a5a2b0a06bc31b01ad034e1cb8184819b0c9c0ca40c58e322eac2e2408f828222ba043c0411fda1aca013c4c719bd008e0118027153a25fa013c02312fe135c23881810936000c83f80f302b2421419a81ca8047008c6b0808700061444013899d020e0332013c0231ac2023c043906503d20d243e3834702aa415400181fd1d26039401c802719de13845578473093d009e1488026811f008c82a80871052212c14280c4804f14ac5f68a108047021c0118107004e14ac5f980870a76009c0e98003107a034c1d18d7503fa07ec4218167011d034e4258a99050a1c64419875d1776185c42140278046021c23487fa8047009c011852b010e032628a8003105202cc4ce4027919e008e29580230a2a2df2011c0c90746009c0018a290045032604380c90ff503362958beb137d008e46e88ff004635d447140c9852223b2063c3c110ad009e2958027018e41546b080c9052a041451140c98a7a1b74306822d1a01031e043885510520a24062c1fd106502fe00180bf13d6156c4ce40bf817e26f41119076817f145423680b383521522058c8550ab620a2013c0b10a56021c6ba8026811f20cc4148399054214ac18e84c70d020b1417a84f10ea1021e886808f016607f407283c1221a) (ReplayFast.packedGroup 6 0xc1c003401d9422224416a80068037023400d801d1241006e00d801d008d006e00d8021003a22b400e8007040a144c35b84c70782356c064892501961e2a00dc007003a006c405893d051636f44984021803a0084023c2e110d90086010801d20aa0a2c4984021901600760248021000e081402985a1000e0814010801d04a20f04418401d808e00841ce8007040a068442b801d0ff5011e010804700a2014e12883c113ad011e0288047000e000c01080530a02359c3c4800700060154443877f13d9015600380a50582144c14389be80a700840638098808f011c82a85a100e2008417080ba808f00842d080490716215c4258053128e029c3318df11085008600d802100aa011c1028085010d011e0438dbd000e011a043c83311b206d44e740858da200142ce405580aa001c02440558042006c1028dbd22fe0e7402a85011ace1e24145809b11d901563fd884b014620f2028c00512fd00860108049000e4154102808704a2273c288808a8043168400d8049000e4154102917f109620f4288802080930b8444085a10fd1006e488801b00a2168442a801b00a20124069800b009214b402a88571f720dec1b787fb20aa212a02ac00b1caa210c057817300a9006e00d85a104a20b8429689d511022a6c3c587950e321d844cc88d904a202fc82a89ce80a70f0441e401b90660b3c0038511073a02f40028853014e131c6ad90b3168a1e243c5878f0f1a20f405788551086035406d80d9035a1c643bc86f50de60cc482a87fb06e6006c0f1813701520414056885109c2021402940bd90960b6c4194099817a1f7a009c385065e004c04c82a51eb21bb40c940d38a0211b46b38789201503366dd8006800b00140258006818b081400340bb81761f7a00ec3c10a260072042c189010902f6401883b0a260b0205dc3c10fcd02e6295889a816b1a044fa40ab8c46090c0778ba2814b0f04450408d85c2005c43b404785c2131c432804710fd022e1b480aa80430da40104017816a085400b40538a2a006c0f68b4480430e540554017816a001c0108251002e014c02489e7009a02e40524053873a02ec28a84c7216603545c940178042001c00b89108043001c0108da5011602d405d8515011a02f402680a5001a014c50d82f708ce079205ec08d0042001c05a804d108e029449b80b9801a014a046c0bb06e6001c0108da5016a023428a849d098e02e400d82f702660e74270902d168902e600380211b4a127434584c7011602d4423893b12521a0423384e11a8d008604580b50a7a1b7c06280bd04a202e402480cd00422782066c28d13d502e604380bb03de14540d08d5b0f2a1d8405c80cd0f26278a05ec0c5010e02d406980bd0042282a05ec0bb016a023405e40d3818a021c05d808b0a7a1b7c05a84c70146283c27084671a9103160628251000e005c045816481470dcc28a80aa811702d404680bb0a2a001c051852d011636f408f811d015203540698251073a07d48598725098e1c64024879b13d9034e2e287170e42359c3ea81f51b2a0e744eb40cd8a2a131c1a08a108117028c04580cd010e02ec069804912c5034e28a81a1098e034a066c08b0146021c05d80b5011a02f450880210782282a045c0b5000e180c2918157011619d411f8b071f8902f619387aa814702d4003808d0176033405e811f0152037400b80a31249037628a85c50e321c843c587d51ab6365450e8a9d127902f606680bb000e031400b82511262249402484c7127a14ac05e40cd800e36f400380b5011a031400b83251249031600380b5040624c4003820301760dcc28a82a90156008449b40bd872a086a05ac97d016a175416390ed130902e605f825b04a102d64be80070172001c10180c51b7a02f412880071b4a02ec28a84cd019a0e74859846101690336003893d124a118419981f90a9502f605d8515099a02f429685470f161c643e585c51b2a02a411a89d6818b03140668007040602ec28a81a1099a032404380d38682261a064c925019214ac02440cd818a001c301838d040602ec28a84cd122214b40438b452166151c0b380d50f161e5438c8761019a38cc4f140cd86da42944848d39063202a4130811906b20d4c4b5808104f1031600382030176145426680cd0a5a021c2a390b30f16035406240cd899a24c42ac80be81970ccc6d940c9926224f449282a9043502fe15486ee817b001c10189108177001c45e8aed2235028e0518a74817308ec31180ef20c60e9482740b1809a087a029c47900a502965e281432061026619780a4811f0d6409d40278716009a043c39712a101de0ed80ea80e30acc04c404985660122028c2b30195013605e81ea804f075c03b401781720392003c017000e008c82a8051000e41540118027011a13840264027802e008c48e8511004e26cc29684610a921e2c3e5877d021d009e00b89bf002e001c82a8023004e014648e852d00e1009e0038017010e014427082eb136e26f42338026810f0e0c29186d1216e3d6c364866f0cea3ab45838caf21563412028c0171366023c00b800720aa14442918087058e0142043c9b30a5a0e0c00184c50a8e1e2c3c687190de626f42e388cf133a313c81d85d5019101464db84cd0975007e2ea8cd4802f023c29680bb0222005c028815f0175005e0288007011e02ec00f80170a5a)) (q (ReplayFast.packedGroup 6 0x17a43028265002e027403780b5003a00148148f4301061ac40028533013237847a1848712fa02e405d84490b8e331c66a83e919c102ee4be85c702ba338205ac005013a17a413280b9205202643588f43018902c6227811c8153175405740a5989a02d204ec005013239943588099000a40a429980b90c0a1b0400f40839e5207dc2e7401f8bd2099424c80830a0a02c400f408181021dba00bc0050132399405280b1002e001481486050172026435886c10932141404e40a5802e02e404c806f0d82020e23a849880df4144002401fa21603da00bc6b1000a026481480b904b217a413280c710ee02f409980a90a6640fc0269027071a378482880bf09861b04001851903be1c7438d877b0e2a02940378abb0366020c4be8487086602ec22283ff07d2005c818805f003d005e5e6801681070c64041886f02520b7a052c1330a32077c38e877b04ca14cc08e80b10256143c22784330176111462680a4818f00946f081c1018b04742ea80b1228a02ba05fd109053210c205ec0b9000a2a3436085548177146414d81de813b027407b40b9871a00147a180279d5e009c1e440b7801200344bb819680970ab402540b5981a0fd466140b382da214a057c42b0d6625f2056c49903562d92053c0e119c5028e26f8876813740fc002409386920d1c774405b9ad60f22027c04f1ae2024a00bc32913d5001e003823b002d001e02d90130742005c1a583b3000e2aa419c405b802e090402d406399ca33641fa8c1880b703bc16b4017800e0e8407781ce801f158c34340078136001c0078017066221dc33688bc802f00146cd83a10772001c00b894c800f003c1d080050772001c33f83d917a22ddc03188770632016c04d80a30a6219ac02a86bb0f9e1bcc35285c7014b18444be40a38cd6015435d87cf0de61a9c265897e813700141d083b9130d016e00283a116ee0c645e8887707b2003c1dc80070cfe260c1ba866b0a2e1af43e786f30d4e130c26582830a62286a007cff312c5001e0028f43000e0cc4077811b023a194c073805b001d026628f8004804700c408f400f800e0cc47f9904101ce0262003c00f1c5a0d241bf83a5061e09dc00383a516ee14cc08e811b05ae00b405084571492396200bc8bd0c5a261a003ce2d07060dfc1d28b770046001c316801681330e9410740938b4a3baa048c51d1c9502363c98679035e021c19d408b867a021e1c28160810b323c0428c1680a72b040294085834631f203ec97f0d0225aa03dc4dd1b8d009e2c7810a800723a44798101000621dc809802680070014001885511fa409c03d905d0266089449d407b92760b245db400390aa442403d89fd11fa05bc18f81a109961a041c78855211e127434583ad1552391c4f58337060a1e1c64a8c6b0e9a40943dd8d2f1a4e000c354407b875a1b6403bcd7b000901c605a8a0a80cf325c69481a51905015611685f304d5014e55f8a2b03462b6a028ce391e0a3d52025cc29185e0fa4616404984ae09d431a863d1aad011e02c834904b901161a48f188007000c048403b800629aa013c003143d008e0018a2080431b647fe86d6803b027c08a90d28037112c2554017800623e2009d0130009002e818811e800f000c4dc40059302000e00d81fd000a002c00e801b00060e1400380271b3a1e2c0228a60800f001c28a800500160074295801700364114009880b126211a41764013800a002c00b8003025a001c28a80050006002c00d90450a7a005c00e823b070a0acc74d80231b1206d40294007800a002c00e80030042006c47f88ad000e029c47140078d6201dc0094005811a001c00282e6800f001401d801d000e012c1bf8f5b00cd00ee002803b008e13444434047808a00ee00282e70076001400e8a610f161c6441e8e4513c500ee01088dd000b001401d8045898e007201dc08d007600161708021000900ee013801d14c21e2c38c89991031009e45e802185c221dc010801b000e011448840218042144400d8007003a009c01d805112d500ee1c581d70091009e023801d0a56009c01d805113fe08244fe403b808e006c003838b03ae015403881531b120cbc01d4071852e27aa02ac39701160072013c047075a0074003801b0a7a009c02a8cd308d203f44ee40558a560da414b80d713f9011e003838b03ae006c023805500931094311804880ab007482a805393ea014623480fc809308ec1d2859319e208ac0de903504b9011e023801d0a56001c1c5801b009211a45078a110a9217bc2c087890f16278c6b387cb02a62c8c6f784e313e901260db8006808f0074003801b20aa02dc234804701fa27d2013c007084a149c358823b0a7a0e9403b804702a2157c07d802701261b7a023c4250a4e08ec1c581d7074a01dc2c98a3d02a2189411480fb00f9008604680208047006c41e880b02f6029c4214021819a1fa200ec007002e081200dc2e10042127400e801b05de2202010c01d00360084080820500462202010c01d0042005c4404021803a03143ee401d85c2006c072801d00420016288808d000a21943f480b9016500860468007040a1444002801b004235d400d808d000e081400280e50d16356c000878b00f61c644cc40219aea064200ec01d003603940468005078225fa00ec01b019a02343f4828b0a7600741d18ff502d607ec07988a10c32) (ReplayFast.packedGroup 6 0x15c14e800d002a0064009812b089e122c0544013802203a400c800d0026038c00a829d01e6015c00d807b0152008e23a844e803711d40238f768033045412f807b007d0036006818e802703a414e80e301e6004402b8d6f002a04bc22780130baa440c0088049015e01ec2449007020a27ac43b80c9027222e2009c11504be3e3403d80628023002c00d805b0022044c0788111150e018a008c00b0036016c2f4801700222a1c73a845d00ea0c2a008c05b0016005c082809719a2304404081268017191c00580631dfe1bf408984e48017004c2f482650036016c0798057095e01a40058eaf08fa00342278cfa8017016c079801b01f2004c2578057002202dc73f800a8023016c079801b00d203e45438ec1002612bc011845d0c86191c07b80110031008e2b3814d00fd006600c807d0139004654385bf1d82439c00880bf103100462578a870b7e36e406d82ab1bd644cc00889e9101d006e02d80a300b6038402b805b01e600a407b864701f2190c01181a1005e04042f482650c56018c03580ab00160c5402f8e7d0b2e3b04123804d0036113c4f482f705d21cd41108ca519520224651401b800211fc23a8481002a00c403e808b0625002e2f48265023a03a4227801b08ea002c760402f8342008c2f4802904ca190c07c864701ee016c08380f300ae018c017807101c225fc03589e904fa025c375808680e300a4323802300b6018c032805701e617a413281a1089e12cc23f800100e2025c05e4071834201c40538cc680e302240468097182900be03181fb005e0ea41d380710165021e400882b07e220c2017cf1707be006a011c5e90052099407c864701ee016c08380f300ae122c03d858b1dfe1bf408981e7020a0384244847d226621dc4bf850f0bbe183c06480b3010e008c3fd887102720354401883707e220ea014c05b0052033c37e8113002e00bc64640d585fe07ea067c0290222018a017c0d5182233142458c790346028a014c02901e2005c18585b10b7617a403a402980b6041c07985e900ae00a430686c5022e00ba053c691199501d6053826319c100be306802f03ae357c0818b6101ae3c32017c0170baa033c6708c47005e1d0442a402980b6041443b8119002e01d412385d500b617a436c86c104e604840148315193601ec05e4029814e33846468571024225fc035831502de32940148c10824312b411883cf0561006e032801a8233016c07985e900ae045a03ac05b01e617a402b8075022f099408c811702390466074801a80eb046402d80e1002e01ac1f280650ece01d40a786eb101d046602d811781c20c52089c0dd1d5d044632385d4821f3c74089811c80b703ec072400580b60012051c0a30009007e00f8004821b3874002409181220012003c007000901ee03d8004821740bc00241099cd60012083c54f0009041626f800481ff136400240fd8a66001207dc51d000903e6367800481ef1b5400240f58aae0012079c551000903c623d800306150276078809d1866022461d409d813a02346a740f19a7630ac0208d3681d7037405740e789ba0012072cde100090386269800481bf1f340048f0e81bb00cc06e408f94ee2e5c22c4017802e023c42a40dd8072047a059c68b0166000206dc6e521c2065a063c0c71861036606c8c2080db3484691806d18490366688806d1a25031e0638d3481af112424340d5982201b4668404384da010a069cc0d00e6330a066c08d182d032e0448c14819331e463d8041180d031e036808d1a7d00ae64d84bf0056309a05dc0bb1435016e209848b00b60f9205ec0bd182103166a18d3d150e3262031c063018a331c0288cd4818b02240378cc280c73344662806319c1030e1a38eb6817f07f42168972817b338404e8cc480e31a2c17b8001051601c205dc68113f901e62db845100f20f9205cc02f10a902d60078f36814b256c0f3409d880e25f2047c46512f90236200897c81130ffc4be4083881625f2040c3fb12f901ce1fa897c80df0fcc4be406d87de25f2031c3ed12f901461f4897c808b103c4be4041881a25f201ec40912f900be2e3897c804f0264229402580e625f200dc01b07c9008e195806c803f00cc01340038006030c011801f000a40cc81f886f04160092011c01f0632000c00280c3206640fc0a2886e803f000c061801f005e047a00fc0030186007c019811e803f00141c68003018640a481f90330046097c02280990082022400f833d031a1b0473240238186008a00fc97d0baa007a012c025007a0232012c1630081007e6588cb507fe32e200bc46312f9000e001811b000a000c04c8017023e378407485330c223b2a00bc00520a2005c3608605013202e429990290d62007a00bc003017200fa001c0050a661844002809900063784074829d022a0e3400b810b01721ac4012804b88fe113a012c97d000a02641c68daf021640a40808247015e012c09a8f291f5a16cc052806318222a44652400380de00141c680170216013404c8de1023a000c0129017010208040dd808f00a204c2001c00500de005c05c8533207e409c81480830c2221dc4be85d50006027415140038b860a8c31c800318f20ffc63b400393d604e47358002813b331c21d8ce0810700141c680170cf2042a01dccb318ba00ec65a406f800a02641c6801720be042a00bc005204e))) (q (q (ReplayFast.packedGroup 5 0x11f41e480150a1e02840148f0f000221dc001811d08b23bd4003833d0a0600ec033400380ee039c001400181ce01dc00880570032041407080fb0036009c244847d0916371c06e8f0f002a143c05080050052000400f8003822a11340018012800303dc00040299552401c068400190ee0cf42818000803f041407380770022009c08e80dd012a01741e4801b1b8e0054002856108b2157c00386d90c52030c00f40078ac2157c0038628800b11f4073805701f6001405840278036039c03b81050052009c08a809500be00c45a085d48063025402f8062804f039c03b801101c20474018810f08a2000c013403181ce00ba014c01b01ce0384060802d0052043c017c0d300a20234607402981ce01dc0088009001a0384075800300f2009e32680128037039c082814b01ba006c03b4023867a140c036400181ba3c3c1e4800f000232e403786911a49008608a810c803b007460b807319c5007666b801d004203346174021803a0234671401d803a00845f28b950b0a42ea010ccc901fa008400e8b0b0046024458580df01f6352c287808308fa3552011cdc7004200742258449021201ac06f8d4b01063554244848b1a1a31cc6ab8d1f1ab2321c15d8d73040d008600e8c29187216141e480fb00121f3407080e4803b00746148021186a00f46174021804212bc2458085014500860358c23149e2c2c6e3848b183e302407d848908fa03f42278c3f0a1e301410384490e56013c61e401d808200740108023004e01ac6e3848b01f6122423e8c850346010402283cb16162f2c68b8c9b1aa6031422782070b6e31b43958d511ae209c2013c021095e122c0424023808201146a14021808201140518d42803b0104699400580be00cc0024019820e01da00ac1d7069a0d7c84e825d1a89000e0018099023e047404f80150916120424680af00ca02b200ac0e1020a047c08e809f00060264358905d01a2351406e80eb07ca1144011855f0aca16ec085804b013602dc305809d004e012474180930175001679c80048027004c22c811d00be041c22d811b014200b400a8f5500220064068801d10ee03fc0e081bb07ca04c489780590abe0d245da401d823a046c016845900be068404a40198026116408e805f020e116c08d80a1005a00540a68020802703a407180130032007408285d500c60374014802101a100a604a811e803b004c0798057003a113c02a82648047014c43b401d8032004c07980570a12008c07484a901da038c0088015020a029443b8db90052007402a80848053037400dc011007d006600980e91d96038c074811f006a00540a680d08027038c07480f30022) (ReplayFast.packedGroup 4 0x39c000810510ee000c002c0251031000e08280e70002025c515800108fa122c03b810701ce015c004800301ce01dc0008105012e0014005801d000e10fc600400981f6075c0f385670a1e00e480c40038072000a003c10501ce000404b8c10800b039c0828001012e21dc00b8c110baa009405c8ce0800711f407d8f2d0a1d000608280e101ce01dc00880010006043c035800508a203bc024864d00c22552002c11d0236017c329400381ce00142ea800300c5001600180e700ee004401f8003000a001c01080ae800f039c03b8019000a376c22a400580ee03dc001800101ce00440828877000a001c01190cb067a140c08a802d1f2e326c6908d2b1a1e31a42d58d22800f038407380fb000a02d403b8ddb014214140018001002220b40038009001a00b401b80ad003a031c64d85831cf2092c2d9823d21560362003caa900ee376c050862b00220404068800719361c7c5a0808f022a007401580c700860362003c0a11552034412380771bb6004408085870ba616cc5a08115003a031c06c8a911821001600180e700c5000e00080e700ee004402b810510ee006407080fb091211f42458dc701ba3c3c1e4814b002a143c0508029000603dc19e8503001e34b41318cb88007039c03b8011020a03740a584890916371c02b80fb0032)) (q (ReplayFast.packedGroup 2 0x4140738001012e000c606800700ee03dc60885d50195001e07381050002025c00180fd181a002c55480070baa0022005c33d10de302a003c10501ce000404b8003181a001c004cc15011202f2003c10501ce000404b8c11000604140738001012e038407d802f01ea1f3432386e5007d001600288768007) (ReplayFast.packedGroup 0 0xb6000408280e7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28343 : (runProg 6 (evenMask 217) (s28343,get4 s28343 0) p28343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u38 := (R (R (R (R (R Z5389 u20 20) u63 63) u84 84) u102 102) u127 127)
  have good : Claims4 f s28343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4770,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5713,Z883,Z883⟩,⟨Z1831,(R (R Z6716 u16 16) u80 80),Z1831,Z1831⟩,Z2773⟩,⟨⟨Z172,(R (R Z4978 u63 63) u127 127),Z172,Z172⟩,⟨(R Z1199 u88 88),Z6074,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2166 106),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u60 Z3009 60)⟩,⟨⟨Z353,(R (R Z5193 u20 20) u84 84),Z353,Z353⟩,⟨Z1394,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3357⟩,⟨⟨Z545,(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),Z545,Z545⟩,⟨(R u93 Z1529 93),Z6528,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2549 113),Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4802,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5868 u63 63) u127 127),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1859,(R Z6810 u104 104),Z1859,Z1859⟩,Z2820⟩,⟨⟨(R u65 Z227 65),(R (R Z5056 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z6118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2198,Z2198⟩,(R u60 Z3072 60)⟩,⟨⟨Z406,(R (R Z5234 u63 63) u127 127),Z406,Z406⟩,⟨(R u60 Z1420 60),Z6360,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2359 109),(R Z7689 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3458⟩,⟨⟨Z565,Z5452,Z565,Z565⟩,⟨(R u93 Z1581 93),Z6564,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2586 49),Z3795⟩⟩,⟨⟨⟨Z87,Z4847,Z87,Z87⟩,⟨(R u93 Z1082 93),Z5996,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z1943 38),(R (R Z6886 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2867⟩,⟨⟨Z284,Z5089,Z284,Z284⟩,⟨Z1330,Z6178,Z1330,Z1330⟩,⟨Z2241,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2241,Z2241⟩,Z3195⟩,⟨⟨(R Z484 u42 42),(R (R Z5314 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u29 Z1469 29),(R Z6398 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2446,(R Z7781 u64 64),Z2446,Z2446⟩,Z3545⟩,⟨⟨Z606,(R (R Z5520 u63 63) u127 127),Z606,Z606⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6600 u64 64),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2626,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4917,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z6034,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u38 Z2041 38),(R (R Z7078 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2942⟩,⟨⟨Z329,Z5136,Z329,Z329⟩,⟨Z1356,Z6242,Z1356,Z1356⟩,⟨(R u106 Z2283 106),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u106 Z2283 106),(R u106 Z2283 106)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u106 Z504 106),(R (R Z5350 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1497 93),Z6442,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2507 113),Z3619⟩,⟨⟨(R Z694 u16 16),Z5602,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1809 103),Z6644,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2714 113),Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u17 17),Z5741,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1835,Z6759,Z1835,Z1835⟩,Z2782⟩,⟨⟨Z180,Z4991,Z180,Z180⟩,⟨(R u24 Z1205 24),Z6084,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2176 106),(R (R Z7296 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z360,(R (R Z5197 u20 20) u84 84),Z360,Z360⟩,⟨Z1405,(R (R Z6328 u16 16) u80 80),Z1405,Z1405⟩,⟨(R u109 Z2324 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3384⟩,⟨⟨Z550,Z5419,Z550,Z550⟩,⟨(R u93 Z1533 93),(R Z6538 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2553 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4812 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,Z5958,Z979,Z979⟩,⟨(R Z1866 u104 104),Z6843,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z247,Z5063,Z247,Z247⟩,⟨(R u93 Z1287 93),(R Z6138 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R (R Z7417 u16 16) u80 80),Z2217,Z2217⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5257 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1429 60),Z6368,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,(R Z7706 u104 104),Z2382,Z2382⟩,Z3467⟩,⟨⟨Z579,Z5460,Z579,Z579⟩,⟨(R u93 Z1593 93),Z6574,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2590 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1107 24),Z6004,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2015 103),(R (R Z6939 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2887 u104 104)⟩,⟨⟨Z294,Z5096,Z294,Z294⟩,⟨Z1341,Z6192,Z1341,Z1341⟩,⟨Z2249,(R (R Z7448 u16 16) u80 80),Z2249,Z2249⟩,Z3207⟩,⟨⟨(R u106 Z489 106),(R (R Z5323 u20 20) u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1485 93),Z6416,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7802 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R Z613 u80 80),Z5532,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6608 u104 104),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R Z2651 u20 20),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4933,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1151 24),(R (R Z6044 u16 16) u80 80),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u38 Z2045 38),(R Z7120 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u103 Z333 103),Z5144,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1360,(R Z6262 u104 104),Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3320⟩,⟨⟨Z513,(R (R Z5361 u20 20) u84 84),Z513,Z513⟩,⟨(R u29 Z1501 29),Z6496,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3635⟩,⟨⟨(R Z720 u80 80),Z5648,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1819,Z6660,Z1819,Z1819⟩,Z2734,(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4788 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5752 u63 63) u127 127),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1839,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1839,Z1839⟩,(R Z2786 u102 102)⟩,⟨⟨Z189,(R (R Z5011 u63 63) u127 127),Z189,Z189⟩,⟨(R u24 Z1215 24),Z6092,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u106 Z2183 106),(R (R Z7305 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u24 Z369 24),(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1409,(R (R Z6336 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z7589 u104 104),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3424⟩,⟨⟨Z557,(R (R Z5430 u63 63) u127 127),Z557,Z557⟩,⟨Z1553,Z6546,Z1553,Z1553⟩,(R u113 Z2557 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5976,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1870 u104 104),(R Z6859 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2846⟩,⟨⟨(R u38 Z263 38),(R (R Z5075 u20 20) u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1304 u81 81),Z6148,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2225,(R (R Z7434 u16 16) u80 80),Z2225,Z2225⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z455,(R (R Z5267 u63 63) u127 127),Z455,Z455⟩,⟨Z1445,Z6382,Z1445,Z1445⟩,⟨(R u109 Z2409 109),(R (R Z7711 u64 64) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3495⟩,⟨⟨(R Z590 u16 16),Z5471,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1639,Z6584,Z1639,Z1639⟩,(R u113 Z2604 113),Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4867 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,Z6014,Z1127,Z1127⟩,⟨(R u103 Z2022 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R Z298 u102 102),Z5103,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1345,(R Z6202 u104 104),Z1345,Z1345⟩,⟨(R u60 Z2261 60),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3305⟩,⟨⟨Z496,(R (R Z5329 u20 20) u84 84),Z496,Z496⟩,⟨(R u93 Z1489 93),Z6424,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,(R Z7808 u104 104),Z2473,Z2473⟩,Z3578⟩,⟨⟨(R Z617 u80 80),(R (R Z5550 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6618 u104 104),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R (R Z2676 u84 84) u124 124),Z3877⟩⟩,⟨⟨⟨Z152,(R (R Z4941 u20 20) u84 84),Z152,Z152⟩,⟨Z1167,Z6052,Z1167,Z1167⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7151 u64 64) u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2979⟩,⟨⟨Z340,(R (R Z5156 u63 63) u127 127),Z340,Z340⟩,⟨Z1380,(R (R Z6296 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u45 Z2307 45),(R (R Z7471 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3328⟩,⟨⟨Z525,(R (R Z5371 u20 20) u84 84),Z525,Z525⟩,⟨(R u29 Z1505 29),Z6507,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2524 49),Z3644⟩,⟨⟨(R Z746 u16 16),Z5659,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1823,Z6680,Z1823,Z1823⟩,Z2749,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4798 u20 20) u63 63) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u81 81),Z5858,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1852,(R (R Z6789 u16 16) u80 80),Z1852,Z1852⟩,(R Z2810 u39 39)⟩,⟨⟨(R Z193 u84 84),Z5045,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z6106,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u106 Z2187 106),(R Z7372 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5216,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1413,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1413,Z1413⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7608 u104 104),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3452⟩,⟨⟨Z561,Z5439,Z561,Z561⟩,⟨(R u29 Z1564 29),Z6556,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1057 29),Z5988,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6869,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u24 Z2853 24)⟩,⟨⟨Z268,(R (R Z5084 u20 20) u84 84),Z268,Z268⟩,⟨Z1322,Z6158,Z1322,Z1322⟩,⟨Z2237,(R (R Z7438 u16 16) u80 80),Z2237,Z2237⟩,(R Z3179 u64 64)⟩,⟨⟨Z471,Z5308,Z471,Z471⟩,⟨(R (R Z1463 u84 84) u124 124),Z6390,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7747 u64 64) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3501⟩,⟨⟨Z599,(R (R Z5502 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1656 u80 80) u88 88),Z6592,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2614 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4904,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,Z6022,Z1140,Z1140⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7021 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z314,(R (R Z5114 u63 63) u127 127),Z314,Z314⟩,⟨Z1350,Z6224,Z1350,Z1350⟩,⟨Z2275,(R (R Z7457 u16 16) u80 80),Z2275,Z2275⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u106 Z500 106),(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1493 93),Z6434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z7834,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5587,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 Z1797 103),(R (R Z6626 u64 64) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2682 49),(R (R Z4735 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4955,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1195 u88 88),Z6066,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u103 Z344 103),(R (R Z5186 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1389,(R (R Z6310 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u109 Z2316 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3339⟩,⟨⟨Z541,(R (R Z5378 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 Z1509 29),Z6518,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2529 49),Z3656⟩,⟨⟨(R Z772 u80 80),(R (R Z5697 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1827,Z6694,Z1827,Z1827⟩,Z2762,Z4766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4771,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z5715,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1832,(R (R Z6733 u16 16) u80 80),Z1832,Z1832⟩,Z2775⟩,⟨⟨Z174,Z4979,Z174,Z174⟩,⟨Z1200,Z6078,Z1200,Z1200⟩,⟨(R u106 Z2173 106),(R Z7266 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3041⟩,⟨⟨Z354,(R (R Z5194 u20 20) u84 84),Z354,Z354⟩,⟨Z1395,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3359⟩,⟨⟨Z546,(R (R Z5413 u20 20) u84 84),Z546,Z546⟩,⟨(R u93 Z1530 93),(R Z6530 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2550 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5871 u63 63) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1860,Z6813,Z1860,Z1860⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z232 65),(R (R Z5057 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u17 17),Z6130,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2199,(R (R Z7413 u16 16) u80 80),Z2199,Z2199⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z5245,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1423 60),Z6362,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7697 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3460⟩,⟨⟨Z567,(R (R Z5453 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1582 93),(R Z6566 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2587 49),Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4848 u63 63) u127 127),Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z5998 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z1945 38),(R (R Z6933 u16 16) u80 80),(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z2868⟩,⟨⟨Z285,Z5090,Z285,Z285⟩,⟨Z1335,Z6180,Z1335,Z1335⟩,⟨Z2242,(R (R Z7444 u16 16) u80 80),Z2242,Z2242⟩,Z3198⟩,⟨⟨(R Z485 u42 42),(R (R Z5315 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u29 Z1473 29),Z6408,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2456 u64 64),(R Z7798 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3546⟩,⟨⟨Z607,Z5521,Z607,Z607⟩,⟨(R u106 Z1752 106),(R Z6602 u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2628,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4919,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z6036,Z1146,Z1146⟩,⟨(R u38 Z2042 38),(R (R Z7080 u16 16) u80 80),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2946⟩,⟨⟨(R u103 Z330 103),(R (R Z5137 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1357,Z6254,Z1357,Z1357⟩,⟨Z2286,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2286,Z2286⟩,Z3317⟩,⟨⟨(R u106 Z505 106),(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1498 93),Z6444,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R Z695 u16 16),(R (R Z5607 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1810 103),Z6648,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2719 113),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4783 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5742 u63 63) u127 127),Z926,Z926⟩,⟨Z1836,(R (R Z6782 u16 16) u80 80),Z1836,Z1836⟩,(R Z2783 u102 102)⟩,⟨⟨Z182,(R (R Z5001 u63 63) u127 127),Z182,Z182⟩,⟨(R u24 Z1209 24),Z6086,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u106 Z2177 106),(R (R Z7298 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u24 Z363 24),(R (R Z5198 u20 20) u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1406,(R (R Z6330 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨Z551,Z5420,Z551,Z551⟩,⟨(R u93 Z1534 93),(R Z6540 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2554 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4815,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R Z5970 u16 16) u80 80),Z980,Z980⟩,⟨(R Z1867 u104 104),Z6846,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2840⟩,⟨⟨(R u38 Z256 38),Z5071,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u93 Z1292 93),(R Z6140 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,(R (R Z7419 u16 16) u80 80),Z2220,Z2220⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z441 65),Z5258,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1432 60),Z6374,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2383 45),(R Z7707 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩,⟨⟨Z580,Z5462,Z580,Z580⟩,⟨(R Z1604 u127 127),Z6576,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2591 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4858 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),Z6006,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2016 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z295 u102 102),Z5098,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1342,Z6194,Z1342,Z1342⟩,⟨(R u60 Z2252 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3208⟩,⟨⟨Z491,(R (R Z5325 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1486 93),(R Z6418 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7803 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R Z614 u80 80),Z5536,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1765,(R Z6612 u104 104),Z1765,Z1765⟩,Z2660,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4935,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1154 24),Z6046,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2047,Z7126,Z2047,Z2047⟩,(R u60 Z2959 60)⟩,⟨⟨Z334,Z5146,Z334,Z334⟩,⟨Z1363,(R Z6264 u104 104),Z1363,Z1363⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3323⟩,⟨⟨Z518,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127),Z518,Z518⟩,⟨(R u29 Z1502 29),Z6498,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3639⟩,⟨⟨(R Z721 u80 80),(R (R Z5649 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1820,Z6664,Z1820,Z1820⟩,(R u38 Z2737 38),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4789 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5778 u63 63) u127 127),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1846,(R (R Z6786 u16 16) u80 80),Z1846,Z1846⟩,Z2787⟩,⟨⟨(R Z190 u84 84),Z5015,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1216 24),Z6094,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u106 Z2184 106),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u24 Z372 24),Z5209,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1410,(R (R Z6340 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R Z7597 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3433⟩,⟨⟨Z558,Z5431,Z558,Z558⟩,⟨(R u29 Z1554 29),Z6548,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2558 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4825 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5978,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1871,(R Z6861 u104 104),Z1871,Z1871⟩,(R u24 Z2847 24)⟩,⟨⟨Z264,(R (R Z5076 u20 20) u84 84),Z264,Z264⟩,⟨Z1307,Z6152,Z1307,Z1307⟩,⟨Z2229,(R (R Z7435 u16 16) u80 80),Z2229,Z2229⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z459,Z5275,Z459,Z459⟩,⟨Z1451,Z6384,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7743 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3496⟩,⟨⟨(R Z591 u16 16),(R (R Z5472 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6586,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2605 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4893 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,Z6016,Z1128,Z1128⟩,⟨(R u103 Z2023 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z299 u102 102),Z5104,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1347,(R Z6204 u104 104),Z1347,Z1347⟩,⟨(R u106 Z2269 106),(R (R Z7454 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3306⟩,⟨⟨Z497,(R (R Z5330 u20 20) u84 84),Z497,Z497⟩,⟨(R u93 Z1490 93),Z6426,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7809 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5576 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6620 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R (R Z2678 u84 84) u124 124),Z3878⟩⟩,⟨⟨⟨Z159,(R (R Z4942 u20 20) u84 84),Z159,Z159⟩,⟨Z1190,Z6058,Z1190,Z1190⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7158,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u103 Z341 103),Z5179,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1381,(R (R Z6298 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩,⟨⟨Z531,(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127),Z531,Z531⟩,⟨(R u29 Z1506 29),Z6508,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49),Z3645⟩,⟨⟨(R Z747 u16 16),Z5661,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1824,(R Z6688 u64 64),Z1824,Z1824⟩,(R u38 Z2750 38),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5859 u63 63) u127 127),Z936,Z936⟩,⟨Z1853,(R (R Z6791 u16 16) u80 80),Z1853,Z1853⟩,(R u103 Z2816 103)⟩,⟨⟨Z194,(R (R Z5046 u63 63) u127 127),Z194,Z194⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z6110 u16 16) u80 80),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u106 Z2188 106),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5218,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1414,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2339 45),(R (R Z7611 u64 64) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3454⟩,⟨⟨Z562,Z5441,Z562,Z562⟩,⟨(R u29 Z1565 29),Z6558,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2577 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5990,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1936 38),Z6872,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u24 Z2856 24)⟩,⟨⟨Z275,(R (R Z5086 u20 20) u84 84),Z275,Z275⟩,⟨Z1323,Z6162,Z1323,Z1323⟩,⟨Z2238,(R (R Z7439 u16 16) u80 80),Z2238,Z2238⟩,(R Z3180 u64 64)⟩,⟨⟨Z476,(R (R Z5309 u63 63) u127 127),Z476,Z476⟩,⟨(R (R Z1464 u84 84) u124 124),Z6392,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7757,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3503⟩,⟨⟨Z600,Z5504,Z600,Z600⟩,⟨(R (R Z1657 u80 80) u88 88),Z6594,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2615 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4905 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z6024,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7069 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z317,Z5123,Z317,Z317⟩,⟨Z1353,(R (R Z6234 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2277,(R (R Z7459 u16 16) u80 80),Z2277,Z2277⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u106 Z501 106),(R (R Z5341 u20 20) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1494 93),Z6436,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2491 49),Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5588,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 Z1798 103),(R (R Z6628 u64 64) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2705,Z4736⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4960,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1196 u88 88),Z6068,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u103 Z345 103),Z5188,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1390,(R (R Z6312 u16 16) u80 80),Z1390,Z1390⟩,⟨(R u109 Z2317 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨Z542,(R (R Z5380 u20 20) u84 84),Z542,Z542⟩,⟨(R u29 Z1510 29),Z6520,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2530 49),Z3672⟩,⟨⟨(R Z773 u80 80),Z5703,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1828,Z6696,Z1828,Z1828⟩,Z2764,(R (R Z4767 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4772,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5716 u63 63) u127 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1833,Z6743,Z1833,Z1833⟩,Z2778⟩,⟨⟨Z176,Z4980,Z176,Z176⟩,⟨(R u24 Z1203 24),Z6080,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2174 106),(R Z7267 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3045⟩,⟨⟨(R u24 Z356 24),(R (R Z5195 u20 20) u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1396,(R (R Z6324 u16 16) u80 80),Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩,⟨⟨Z547,(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),Z547,Z547⟩,⟨(R u93 Z1531 93),Z6534,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5954,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1864,(R Z6831 u104 104),Z1864,Z1864⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z233 65),Z5058,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z6134,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2209,Z2209⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z5246 u63 63) u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1425,Z6364,Z1425,Z1425⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7702,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3462⟩,⟨⟨Z568,Z5454,Z568,Z568⟩,⟨(R u93 Z1590 93),(R Z6570 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2588 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4849,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),(R Z6000 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u38 Z1948 38),(R (R Z6936 u16 16) u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2871⟩,⟨⟨Z287,Z5091,Z287,Z287⟩,⟨Z1336,Z6182,Z1336,Z1336⟩,⟨Z2247,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2247,Z2247⟩,Z3199⟩,⟨⟨Z486,(R (R Z5316 u20 20) u84 84),Z486,Z486⟩,⟨(R u29 Z1483 29),Z6410,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2457 u16 16),(R Z7799 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3547⟩,⟨⟨Z611,Z5522,Z611,Z611⟩,⟨(R u106 Z1753 106),(R Z6604 u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u60 Z2633 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4920 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z6038,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u38 Z2043 38),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u60 Z2947 60)⟩,⟨⟨Z331,Z5138,Z331,Z331⟩,⟨Z1358,Z6258,Z1358,Z1358⟩,⟨(R Z2293 u124 124),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3318⟩,⟨⟨Z506,(R (R Z5357 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 Z1499 93),(R Z6446 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2511 113),Z3632⟩,⟨⟨(R Z718 u80 80),(R (R Z5616 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1815 u97 97),Z6656,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2720 113),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4784 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5748,Z927,Z927⟩,⟨Z1837,(R (R Z6783 u16 16) u80 80),Z1837,Z1837⟩,(R Z2784 u102 102)⟩,⟨⟨Z185,Z5008,Z185,Z185⟩,⟨(R u24 Z1210 24),Z6088,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 Z2178 106),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u24 Z365 24),(R (R Z5204 u20 20) u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1407,(R (R Z6332 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2326 109),Z7552,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3413⟩,⟨⟨Z555,Z5421,Z555,Z555⟩,⟨(R u93 Z1535 93),Z6542,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2555 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5972 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1868,Z6851,Z1868,Z1868⟩,Z2841⟩,⟨⟨Z261,(R (R Z5072 u63 63) u127 127),Z261,Z261⟩,⟨(R u93 Z1293 93),Z6142,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,(R (R Z7421 u16 16) u80 80),Z2223,Z2223⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z446 65),Z5264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z6378,Z1440,Z1440⟩,⟨(R u45 Z2386 45),(R Z7709 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3489⟩,⟨⟨Z585,(R (R Z5463 u63 63) u127 127),Z585,Z585⟩,⟨Z1606,Z6578,Z1606,Z1606⟩,(R u113 Z2602 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1111 24),Z6008,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2019 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z296 u102 102),Z5100,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1343,Z6198,Z1343,Z1343⟩,⟨(R u60 Z2259 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3209⟩,⟨⟨(R u106 Z492 106),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1487 93),(R Z6420 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7804 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3572⟩,⟨⟨Z615,Z5538,Z615,Z615⟩,⟨Z1773,(R Z6614 u104 104),Z1773,Z1773⟩,Z2666,Z3875⟩⟩,⟨⟨⟨Z139,(R (R Z4936 u63 63) u127 127),Z139,Z139⟩,⟨(R u24 Z1155 24),Z6048,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2050,(R Z7147 u104 104),Z2050,Z2050⟩,(R u60 Z2961 60)⟩,⟨⟨(R u103 Z335 103),(R (R Z5147 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1368,Z6278,Z1368,Z1368⟩,⟨(R u45 Z2304 45),(R (R Z7468 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3325⟩,⟨⟨Z519,(R (R Z5363 u20 20) u84 84),Z519,Z519⟩,⟨(R u29 Z1503 29),Z6500,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2522,Z3641⟩,⟨⟨Z722,(R (R Z5652 u63 63) u127 127),Z722,Z722⟩,⟨Z1821,Z6668,Z1821,Z1821⟩,(R u38 Z2742 38),(R (R Z4752 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4795 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5785 u63 63) u127 127),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1847,(R (R Z6787 u16 16) u80 80),Z1847,Z1847⟩,Z2791⟩,⟨⟨(R Z191 u84 84),(R (R Z5020 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1217 24),Z6096,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u106 Z2185 106),Z7351,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z380,Z5210,Z380,Z380⟩,⟨Z1411,(R (R Z6342 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u45 Z2333 45),(R Z7605 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3434⟩,⟨⟨Z559,Z5432,Z559,Z559⟩,⟨(R u29 Z1555 29),Z6552,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2574,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u81 81),Z5980,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6864,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,(R u24 Z2850 24)⟩,⟨⟨(R u38 Z265 38),(R (R Z5077 u20 20) u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1311,Z6154,Z1311,Z1311⟩,⟨Z2235,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2235,Z2235⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z460,(R (R Z5276 u63 63) u127 127),Z460,Z460⟩,⟨(R (R Z1461 u84 84) u124 124),Z6386,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2412 109),(R Z7744 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3498⟩,⟨⟨Z593,Z5497,Z593,Z593⟩,⟨(R Z1654 u88 88),Z6588,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2612 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4900 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1131,Z6018,Z1131,Z1131⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6951 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z300,Z5105,Z300,Z300⟩,⟨Z1348,Z6216,Z1348,Z1348⟩,⟨(R u106 Z2270 106),(R (R Z7455 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3310⟩,⟨⟨(R u106 Z498 106),(R (R Z5336 u20 20) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1491 93),Z6428,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),Z7818,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3591⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5583 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1789 u33 33),(R Z6622 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z2679 u84 84) u124 124),Z3879⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4948 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1192,Z6060,Z1192,Z1192⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u103 Z342 103),Z5181,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,(R (R Z6300 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3335⟩,⟨⟨Z536,(R (R Z5376 u20 20) u84 84),Z536,Z536⟩,⟨(R u29 Z1507 29),Z6512,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z3649⟩,⟨⟨(R Z748 u16 16),(R (R Z5662 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1825,Z6690,Z1825,Z1825⟩,(R u38 Z2754 38),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z953,(R (R Z5862 u63 63) u127 127),Z953,Z953⟩,⟨Z1854,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1854,Z1854⟩,Z2817⟩,⟨⟨(R u1 Z195 1),Z5052,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z6114,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2189,(R (R Z7405 u16 16) u80 80),Z2189,Z2189⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5221 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z6350,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7617 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3455⟩,⟨⟨Z563,(R (R Z5442 u63 63) u127 127),Z563,Z563⟩,⟨(R u29 Z1567 29),Z6560,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2578 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4837 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z5992,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1937 38),Z6874,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u24 Z2859 24)⟩,⟨⟨Z276,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),Z276,Z276⟩,⟨Z1327,Z6170,Z1327,Z1327⟩,⟨Z2239,(R (R Z7441 u16 16) u80 80),Z2239,Z2239⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z482 u42 42),(R (R Z5312 u63 63) u127 127),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6394,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2435,(R Z7771 u104 104),Z2435,Z2435⟩,Z3505⟩,⟨⟨Z601,(R (R Z5505 u63 63) u127 127),Z601,Z601⟩,⟨(R (R Z1658 u80 80) u88 88),Z6596,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2616 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4910,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),(R Z6026 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7071 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z5126 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,(R (R Z6236 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u106 Z2279 106),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3314 u127 127)⟩,⟨⟨Z502,(R (R Z5342 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1495 93),Z6438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5597 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,Z6632,Z1800,Z1800⟩,(R u113 Z2708 113),Z4737⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4962,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1197 u88 88),(R Z6070 u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2164 106),(R (R Z7197 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z5189 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1391,(R (R Z6314 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨Z543,(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127),Z543,Z543⟩,⟨(R u93 Z1527 93),Z6522,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2531 49),Z3675⟩,⟨⟨(R Z774 u80 80),(R (R Z5704 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1829,(R Z6698 u64 64),Z1829,Z1829⟩,Z2769,(R (R Z4768 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4773,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z907 u17 17) u20 20),Z5739,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1834,(R (R Z6749 u16 16) u80 80),Z1834,Z1834⟩,(R Z2781 u102 102)⟩,⟨⟨Z178,(R (R Z4990 u63 63) u127 127),Z178,Z178⟩,⟨(R u24 Z1204 24),Z6082,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 Z2175 106),Z7278,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u24 Z359 24),(R (R Z5196 u20 20) u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1402,(R (R Z6326 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u109 Z2323 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩,⟨⟨Z548,(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127),Z548,Z548⟩,⟨(R u93 Z1532 93),Z6536,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2552 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z962 u17 17),Z5956,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1865 u104 104),(R Z6840 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z244,Z5062,Z244,Z244⟩,⟨(R u93 Z1286 93),Z6136,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R (R Z7416 u16 16) u80 80),Z2212,Z2212⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z5254,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z6366,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2365 109),Z7703,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3463⟩,⟨⟨Z574,Z5458,Z574,Z574⟩,⟨(R u93 Z1591 93),(R Z6572 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2589 49),Z3801⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4855,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z6002,Z1095,Z1095⟩,⟨(R u38 Z1949 38),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2877⟩,⟨⟨Z290,Z5092,Z290,Z290⟩,⟨Z1337,Z6184,Z1337,Z1337⟩,⟨(R u60 Z2248 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3206⟩,⟨⟨Z488,(R (R Z5317 u20 20) u84 84),Z488,Z488⟩,⟨(R u93 Z1484 93),Z6414,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7801 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3555⟩,⟨⟨(R Z612 u80 80),(R (R Z5531 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1754,(R Z6606 u104 104),Z1754,Z1754⟩,(R u60 Z2645 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4922,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R Z6042 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u38 Z2044 38),(R Z7099 u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u60 Z2950 60)⟩,⟨⟨Z332,Z5142,Z332,Z332⟩,⟨Z1359,Z6260,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩,⟨⟨Z512,(R (R Z5359 u20 20) u84 84),Z512,Z512⟩,⟨Z1500,Z6494,Z1500,Z1500⟩,(R u113 Z2512 113),Z3633⟩,⟨⟨(R Z719 u80 80),(R (R Z5642 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1818,Z6658,Z1818,Z1818⟩,Z2731,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4785 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R (R Z5749 u63 63) u127 127),Z928,Z928⟩,⟨Z1838,(R (R Z6784 u16 16) u80 80),Z1838,Z1838⟩,(R Z2785 u102 102)⟩,⟨⟨(R Z188 u84 84),Z5010,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1211 24),Z6090,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u106 Z2182 106),(R (R Z7302 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z366,(R (R Z5206 u20 20) u84 84),Z366,Z366⟩,⟨Z1408,(R (R Z6334 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 Z2328 109),(R Z7580 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3417⟩,⟨⟨Z556,Z5427,Z556,Z556⟩,⟨(R u93 Z1536 93),Z6544,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2556 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5974,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1869 u104 104),(R Z6858 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u24 Z2844 24)⟩,⟨⟨(R u38 Z262 38),(R (R Z5073 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u93 Z1299 93),Z6146,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2224,Z2224⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z447 65),Z5266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1442,Z6380,Z1442,Z1442⟩,⟨(R u45 Z2395 45),(R Z7710 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3491⟩,⟨⟨(R Z588 u16 16),Z5469,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6580,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2603 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6012,Z1114,Z1114⟩,⟨(R u103 Z2021 103),(R (R Z6942 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R Z297 u102 102),(R (R Z5101 u63 63) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1344,Z6200,Z1344,Z1344⟩,⟨Z2260,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2260,Z2260⟩,Z3304⟩,⟨⟨(R u106 Z495 106),(R (R Z5327 u20 20) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1488 93),Z6422,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,(R Z7806 u104 104),Z2467,Z2467⟩,Z3574⟩,⟨⟨(R Z616 u80 80),(R (R Z5541 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6616 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R Z2675 u124 124),Z3876⟩⟩,⟨⟨⟨Z141,(R (R Z4939 u20 20) u84 84),Z141,Z141⟩,⟨(R u24 Z1158 24),Z6050,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2055 u39 39),(R Z7148 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u103 Z336 103),Z5155,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1369,(R (R Z6294 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u45 Z2305 45),(R (R Z7470 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3327⟩,⟨⟨Z522,(R (R Z5369 u20 20) u84 84),Z522,Z522⟩,⟨(R u29 Z1504 29),(R Z6504 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2523 49),Z3642⟩,⟨⟨Z724,Z5653,Z724,Z724⟩,⟨Z1822,Z6676,Z1822,Z1822⟩,(R u38 Z2748 38),Z4753⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4797 u20 20) u84 84),Z35,Z35⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5788 u63 63) u127 127),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1848,(R (R Z6788 u16 16) u80 80),Z1848,Z1848⟩,(R Z2809 u63 63)⟩,⟨⟨(R Z192 u84 84),Z5043,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1221 24),(R Z6098 u64 64),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u106 Z2186 106),(R Z7371 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5211,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1412,(R (R Z6344 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7607 u104 104),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3451⟩,⟨⟨Z560,Z5437,Z560,Z560⟩,⟨(R u29 Z1556 29),Z6554,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2575,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6868 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2852⟩,⟨⟨(R u38 Z267 38),(R (R Z5083 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1321,Z6156,Z1321,Z1321⟩,⟨Z2236,(R (R Z7437 u16 16) u80 80),Z2236,Z2236⟩,Z3158⟩,⟨⟨Z465,(R (R Z5302 u63 63) u127 127),Z465,Z465⟩,⟨(R Z1462 u124 124),Z6388,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7746 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3500⟩,⟨⟨Z594,(R (R Z5498 u63 63) u127 127),Z594,Z594⟩,⟨(R Z1655 u80 80),Z6590,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2613 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4903 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z6020,Z1139,Z1139⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7015 u64 64) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z308,Z5109,Z308,Z308⟩,⟨Z1349,Z6218,Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R (R Z7456 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z5338 u20 20) u84 84),Z499,Z499⟩,⟨(R u93 Z1492 93),Z6432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7833,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5586 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 Z1796 103),(R Z6624 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2680 u84 84) u124 124),Z3881⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z4951 u20 20) u63 63) u84 84) u127 127),Z163,Z163⟩,⟨Z1193,Z6062,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2990⟩,⟨⟨Z343,(R (R Z5182 u63 63) u127 127),Z343,Z343⟩,⟨Z1388,(R (R Z6308 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u109 Z2315 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩,⟨⟨Z539,(R (R Z5377 u20 20) u84 84),Z539,Z539⟩,⟨(R u29 Z1508 29),Z6516,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2528 49),Z3651⟩,⟨⟨(R Z771 u80 80),(R (R Z5671 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1826,Z6692,Z1826,Z1826⟩,Z2756,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R (R Z5865 u63 63) u127 127),Z954,Z954⟩,⟨Z1858,Z6801,Z1858,Z1858⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z5053 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z6116,Z1254,Z1254⟩,⟨Z2197,(R (R Z7409 u16 16) u80 80),Z2197,Z2197⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5231,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1419,Z6352,Z1419,Z1419⟩,⟨(R u109 Z2358 109),Z7618,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3456⟩,⟨⟨Z564,Z5443,Z564,Z564⟩,⟨(R u93 Z1580 93),Z6562,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4838,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5994,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1940 38),Z6875,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R Z2861 u64 64)⟩,⟨⟨Z281,Z5088,Z281,Z281⟩,⟨Z1329,(R (R Z6174 u16 16) u80 80),Z1329,Z1329⟩,⟨Z2240,(R (R Z7442 u16 16) u80 80),Z2240,Z2240⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z483 u42 42),(R (R Z5313 u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u29 Z1468 29),Z6396,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2440,(R Z7772 u104 104),Z2440,Z2440⟩,Z3506⟩,⟨⟨Z605,(R (R Z5508 u63 63) u127 127),Z605,Z605⟩,⟨Z1712,(R Z6598 u64 64),Z1712,Z1712⟩,(R u113 Z2617 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4915,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z6030,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z328,Z5127,Z328,Z328⟩,⟨Z1355,Z6238,Z1355,Z1355⟩,⟨(R u106 Z2281 106),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u106 Z503 106),(R (R Z5348 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1496 93),Z6440,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2506 113),Z3618⟩,⟨⟨(R Z693 u16 16),Z5598,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u103 Z1808 103),Z6638,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2713 113),Z4738⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4965 u63 63) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1198 u88 88),(R Z6072 u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z7200 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2999⟩,⟨⟨Z347,(R (R Z5192 u63 63) u127 127),Z347,Z347⟩,⟨Z1393,(R (R Z6316 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u109 Z2319 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3353⟩,⟨⟨Z544,(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),Z544,Z544⟩,⟨(R u93 Z1528 93),Z6524,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2532 49),Z3689⟩,⟨⟨Z776,(R (R Z5707 u63 63) u127 127),Z776,Z776⟩,⟨Z1830,Z6704,Z1830,Z1830⟩,Z2771,Z4769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28343 ok28343)
