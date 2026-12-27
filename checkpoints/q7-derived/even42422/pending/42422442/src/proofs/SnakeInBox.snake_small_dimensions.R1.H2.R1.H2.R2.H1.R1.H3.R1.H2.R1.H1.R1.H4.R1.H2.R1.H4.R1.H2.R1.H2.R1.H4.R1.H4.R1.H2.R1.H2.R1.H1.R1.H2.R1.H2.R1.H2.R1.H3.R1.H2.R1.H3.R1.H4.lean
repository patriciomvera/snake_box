import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s27728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 7896026202248525037592) (lf 1335331) (lf 1335331)) (node (lf 1564855) (lf 130854232637496) (lf 1564855) (lf 1564855)) (lf 7315726437)) (node (node (lf 1188963496369373188) (lf 864774695835664408) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3154468875) (lf 8264961094718503436332) (lf 3154468875) (lf 3154468875)) (lf 14564237449) (lf 131407344877742)) (node (node (lf 783713206245908614) (lf 954862082686615587) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686289) (lf 1008922871206674510) (lf 11879686289) (lf 11879686289)) (lf 16309182611) (lf 3113076)) (node (node (lf 118207768879251) (lf 7822194185559232315408) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 101165002326036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101272277) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 774706002561171486) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695665) (lf 134154378182736) (lf 141300197695665) (lf 141300197695665)) (lf 15369543845)) (node (node (lf 1187977) (lf 819744752982736926) (lf 1187977) (lf 1187977)) (node (lf 130304007577771) (lf 8264952088618760306734) (lf 130304007577771) (lf 130304007577771)) (lf 1663115) (lf 16577880275)) (node (node (lf 936845489248256140) (lf 105564055650368) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929043885775664726162) (lf 17181311131) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134704738771093) (lf 3187075)) (node (node (lf 7896026205551489900678) (lf 7084369458605781860368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 91269531746326) (lf 4362543159) (lf 4362543159)) (lf 1663131) (lf 3309875))) (node (node (node (lf 11074183301) (lf 774698303698001936) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 8264952079822667284510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459221260487139394) (lf 17181818990) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16577781959)) (node (node (lf 3020005381) (lf 810742494416699427) (lf 3020005381) (lf 3020005381)) (node (lf 8707709976289488437388) (lf 7084369478396991160372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 990906280788394124) (lf 134706483601589)) (node (node (lf 5704458261) (lf 123158389325902) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025331) (lf 91268860657676) (lf 134702591025331) (lf 134702591025331)) (lf 103367511432038939215052822) (lf 3211529)) (node (node (lf 84122774184073) (lf 6420178589958019465240) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 129753378816036) (lf 864792845495992472) (lf 864792845495992472)) (lf 14967038111) (lf 3506497))) (node (node (node (lf 10134560903) (lf 711652306357305368) (lf 10134560903) (lf 10134560903)) (node (lf 11879620745) (lf 6641611587432091074604) (lf 11879620745) (lf 11879620745)) (node (lf 15503909063) (lf 1062977067220303976) (lf 15503909063) (lf 15503909063)) (lf 7315742765)) (node (node (lf 43432789794827) (lf 810743601377476654) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384971431) (lf 7822284278442500816950) (lf 131403384971431) (lf 131403384971431)) (lf 6510223439) (lf 7986913385)) (node (node (lf 7822230218758660702340) (lf 7895891089861657165840) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 101164599672846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287348821) (lf 3277079)) (node (node (lf 2326548) (lf 6641611576436974796824) (lf 2326548) (lf 2326548)) (node (lf 12953559213) (lf 13154779204) (lf 12953559213) (lf 12953559213)) (lf 843877) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7896071238244798824472) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 108864805060676) (lf 1581121) (lf 1581121)) (lf 7315693637)) (node (node (lf 9731907719) (lf 954852741401444376) (lf 9731907719) (lf 9731907719)) (node (lf 11611234443) (lf 8265006130714777223212) (lf 11611234443) (lf 11611234443)) (lf 15638077577) (lf 7315726417)) (node (node (lf 44531361898509) (lf 963869287243235380) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 10403037198) (lf 1466419) (lf 1466419)) (lf 64327403610133) (lf 17249001663)) (node (node (lf 100615582834823) (lf 6715398548333900709904) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 130851816718356) (lf 135801968320663) (lf 135801968320663)) (lf 1008925627905638552) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 6641611579735509680158) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 129756868477016) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7047274535)) (node (node (lf 2885787659) (lf 864777994370547742) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 7896026214343152943150) (lf 97318390243469) (lf 97318390243469)) (lf 13624713357) (lf 2007157)) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 1153002877594271752) (lf 29140480991253) (lf 29140480991253)) (lf 8117540287063797563540) (lf 3260675)) (node (node (lf 31337759301653) (lf 8264961079325340647440) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 114359276273686) (lf 3825639449) (lf 3825639449)) (lf 1810645) (lf 3359031))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 1105927) (lf 1105927)) (node (lf 12282290311) (lf 7896026205547059920926) (lf 12282290311) (lf 12282290311)) (node (lf 1745093) (lf 828759099465728036) (lf 1745093) (lf 1745093)) (lf 860263)) (node (node (lf 11610988683) (lf 94568939372588) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 8264961099116549947444) (lf 61026049777679) (lf 61026049777679)) (lf 1062970472298741900) (lf 134706416484532)) (node (node (lf 5704687637) (lf 1008922871206674499) (lf 5704687637) (lf 5704687637)) (node (lf 103916265447589) (lf 108861046964236) (lf 103916265447589) (lf 103916265447589)) (lf 135804250415303) (lf 3358987)) (node (node (lf 119309428007063) (lf 711652309242986520) (lf 119309428007063) (lf 119309428007063)) (node (lf 172627486720042) (lf 11812519974) (lf 172627486720042) (lf 172627486720042)) (lf 1585320401457315920) (lf 3195205))) (node (node (node (lf 11208351879) (lf 774702703288090648) (lf 11208351879) (lf 11208351879)) (node (lf 12416589961) (lf 7822203208151649861676) (lf 12416589961) (lf 12416589961)) (node (lf 14564253893) (lf 140753327489132) (lf 14564253893) (lf 14564253893)) (lf 15906726061)) (node (node (lf 81605370723237347941498886) (lf 954858789453594670) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 963870381587415094) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1513262256791076880) (lf 7986815033)) (node (node (lf 30238650343447) (lf 6641539514444890226704) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 127552879132686) (lf 1499191) (lf 1499191)) (lf 53332287348761) (lf 3440925)) (node (node (lf 1288063580368977934) (lf 7822203197156533583896) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592311) (lf 15570698344) (lf 4362592311) (lf 4362592311)) (lf 1990885) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 1008889885857792024) (lf 1466531) (lf 1466531)) (node (lf 21475369022) (lf 134153572876356) (lf 21475369022) (lf 21475369022)) (lf 6778560549)) (node (node (lf 84122371432581) (lf 963853888912908312) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 7896161321232462676012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1044949476048404616) (lf 202317522337872)) (node (node (lf 1225023080250851340) (lf 1008913530995081268) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7717937171) (lf 13154607172) (lf 7717937171) (lf 7717937171)) (lf 12544308436063486509076) (lf 16577847487)) (node (node (lf 118208171532435) (lf 7895990169053459496976) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 9002749779680795328532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827037) (lf 3375405))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7822203200455068467230) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 134155988795496) (lf 581699) (lf 581699)) (lf 6912794663)) (node (node (lf 11476787339) (lf 954852741804097566) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 7896071250339426730030) (lf 130304007577741) (lf 130304007577741)) (lf 15906611409) (lf 7852679221)) (node (node (lf 14161207443) (lf 116559171977294) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 130851011411976) (lf 64325255864357) (lf 64325255864357)) (lf 9003002018649834291348) (lf 3350935)) (node (node (lf 48932092846103) (lf 8265006115321614434320) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 135249997512726) (lf 101717107974297) (lf 101717107974297)) (lf 6510338079) (lf 3391803))) (node (node (node (lf 4764803079) (lf 954842291477176336) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 7896071241543333707806) (lf 12416508069) (lf 12416508069)) (node (lf 14295801989) (lf 140749837828152) (lf 14295801989) (lf 14295801989)) (lf 7449976939)) (node (node (lf 11610988677) (lf 954870334929666092) (lf 11610988677) (lf 11610988677)) (node (lf 11142328850567594852366) (lf 8265006135112823734324) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 44535523106831) (lf 7986896983)) (node (node (lf 117110136283283) (lf 5829855753602429288464) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 134149814779916) (lf 134702591025317) (lf 134702591025317)) (lf 135804116066455) (lf 3244303)) (node (node (lf 7969822186296669536392) (lf 6420241640352802766872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548443) (lf 118758396592166) (lf 1548443) (lf 1548443)) (lf 141302345490649) (lf 3211591))) (node (node (node (lf 13356032135) (lf 810731499300347928) (lf 13356032135) (lf 13356032135)) (node (lf 828759099600830600) (lf 7084360466799689891884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15638077639) (lf 1153051260133146692) (lf 15638077639) (lf 15638077639)) (lf 7449960527)) (node (node (lf 96216999387271) (lf 1008901984982138926) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 8265105215404137693238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101206673) (lf 7047159865)) (node (node (lf 47830836371475) (lf 7822131135164449013776) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 17181032462) (lf 30239992635415) (lf 30239992635415)) (lf 5973385241) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 7084360455804573614104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 16510222454) (lf 4228309023) (lf 4228309023)) (lf 1990887) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 6420241643651337650206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744817) (lf 129755660517446) (lf 141300197744817) (lf 141300197744817)) (lf 16443613413)) (node (node (lf 10268778629) (lf 783715955963707422) (lf 10268778629) (lf 10268778629)) (node (lf 1351104630041640972) (lf 7084360467899201519662) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1663051) (lf 13651122103080490516530)) (node (node (lf 114910844559503) (lf 954863182198366262) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308936883) (lf 15838961772) (lf 16308936883) (lf 16308936883)) (lf 117112149942421) (lf 135255903944894)) (node (node (lf 6715326495144419672198) (lf 810727102998806544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 9002893894868871446548) (lf 35737953558581) (lf 35737953558581)) (lf 1827027) (lf 3408175))) (node (node (node (lf 9463472261) (lf 734170311808974864) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 7084360459103108497438) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 134156257230956) (lf 1630403) (lf 1630403)) (lf 15638257831)) (node (node (lf 1140957195) (lf 1008893184392585246) (lf 1140957195) (lf 1140957195)) (node (lf 8707709976289488486564) (lf 1008901980485697582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832672909) (lf 7852564533)) (node (node (lf 3556941843) (lf 117653516173379) (lf 3556941843) (lf 3556941843)) (node (lf 11363716797751741530148) (lf 1153040260990173192) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 103367511432038939215151174) (lf 3514795)) (node (node (lf 48932092846089) (lf 7896161305839299887120) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526453) (lf 1107982275423682582) (lf 12953526453) (lf 12953526453)) (lf 15101321431) (lf 3375425))) (node (node (node (lf 2617434119) (lf 963849490866397200) (lf 2617434119) (lf 2617434119)) (node (lf 15637815463) (lf 1008893184392675358) (lf 15637815463) (lf 15637815463)) (node (lf 56630687948871) (lf 1062963873080770640) (lf 56630687948871) (lf 56630687948871)) (lf 16040943787)) (node (node (lf 25840603766799) (lf 1008900885470511148) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 7896161325630509187124) (lf 131403519221927) (lf 131403519221927)) (lf 100949364581849158054887438) (lf 16577781975)) (node (node (lf 117110136283269) (lf 6715299469142098378768) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 1153051256375050252) (lf 134702859460757) (lf 134702859460757)) (lf 9076770979996205891734) (lf 3178773)) (node (node (lf 1269907) (lf 774702704026288152) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 134151559610406) (lf 1466523) (lf 1466523)) (lf 9445746397716005191888) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 819744752580083736) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044936280432230536) (lf 8264952087519248678956) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 15637995657) (lf 7449731119)) (node (node (lf 6420178585566483398790) (lf 864790088797028387) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460911) (lf 7896161332227578953792) (lf 12953460911) (lf 12953460911)) (lf 16309199059) (lf 1693418338057388088)) (node (node (lf 84023517438318590189256710) (lf 6641602564839673528336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 1153049057485979662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 119311441764505) (lf 3490079)) (node (node (lf 999886538786652302) (lf 8264952076524132401176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 114361557975096) (lf 12953575583) (lf 12953575583)) (lf 1990851) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 8264961083723387158552) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 134152767569976) (lf 12819226783) (lf 12819226783)) (lf 7047258181)) (node (node (lf 1188963496839159814) (lf 83568118489112) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7181033515) (lf 864785691690139692) (lf 7181033515) (lf 7181033515)) (lf 15637979273) (lf 7449976937)) (node (node (lf 783713206178758790) (lf 954862087988478004) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766673) (lf 1008923970718318670) (lf 106114751766673) (lf 106114751766673)) (lf 8929188018558074372242) (lf 3113068)) (node (node (lf 87421443301511) (lf 7895981161854204739600) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 108861583835156) (lf 101717107957911) (lf 101717107957911)) (lf 123709622493337) (lf 3326245))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 7822194193255813709854) (lf 15369347237) (lf 15369347237)) (node (lf 869299194305118384) (lf 135253889826896) (lf 869299194305118384) (lf 869299194305118384)) (lf 9003074085041038983332)) (node (node (lf 1253513) (lf 819741998096760862) (lf 1253513) (lf 1253513)) (node (lf 95119232770189) (lf 7084369475098456277038) (lf 95119232770189) (lf 95119232770189)) (lf 15906513099) (lf 16577880243)) (node (node (lf 936845489248256136) (lf 105558351306816) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 76974940848136) (lf 1482805) (lf 1482805)) (lf 121510330671253) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 819734302253563920) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 11812388886) (lf 3825655833) (lf 3825655833)) (lf 999920077649821850) (lf 3375413))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 7084369466302363254814) (lf 12282355879) (lf 12282355879)) (node (lf 1459212463387459588) (lf 135256305746036) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16577781927)) (node (node (lf 9887652990688889487364) (lf 810742501865848876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 819754093462863924) (lf 1433647) (lf 1433647)) (lf 1062963874826322060) (lf 134705544077493)) (node (node (lf 46732801155093) (lf 963886879429279828) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 11812306956) (lf 99517816152213) (lf 99517816152213)) (lf 103367511432038389123694614) (lf 3227913)) (node (node (lf 101715094462613) (lf 6641539518842936737816) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 130852890460196) (lf 516147) (lf 516147)) (lf 1826975) (lf 3522881))) (node (node (node (lf 11208302727) (lf 734173610880778264) (lf 11208302727) (lf 11208302727)) (node (lf 15637815461) (lf 6715398563727063498796) (lf 15637815461) (lf 15637815461)) (node (lf 14430036103) (lf 1071984266475061352) (lf 14430036103) (lf 14430036103)) (lf 893029)) (node (node (lf 25840603750407) (lf 819750800632234030) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971407) (lf 7896071254737473241142) (lf 131403384971407) (lf 131403384971407)) (lf 53331750412305) (lf 7986913369)) (node (node (lf 954862087049461892) (lf 8264825971336519286800) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 108861181181966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401685) (lf 3424537)) (node (node (lf 2326540) (lf 6715398552731947221016) (lf 2326540) (lf 2326540)) (node (lf 12685058221) (lf 13288996934) (lf 12685058221) (lf 12685058221)) (lf 106994141370981130044981282) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 114362363281476) (lf 175926223028280) (lf 175926223028280)) (lf 7315693605)) (node (node (lf 10268778631) (lf 954846689523949592) (lf 10268778631) (lf 10268778631)) (node (lf 15772000427) (lf 954857684640317484) (lf 15772000427) (lf 15772000427)) (lf 15638143113) (lf 202317522370664)) (node (node (lf 44531361898505) (lf 1008905279020367907) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 10403102742) (lf 3691421747) (lf 3691421747)) (lf 64327135043605) (lf 17248936159)) (node (node (lf 118207768879239) (lf 7084333429808762830864) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 134150351650836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778323) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 6715398556030482104350) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 134154915053656) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7449927751)) (node (node (lf 9814001136676590682123) (lf 89620801503262) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 130304007577765) (lf 8264961095818015064110) (lf 130304007577765) (lf 130304007577765)) (lf 15906463885) (lf 958579)) (node (node (lf 10134659219) (lf 1008911876090257472) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 11812274184) (lf 64324987412517) (lf 64324987412517)) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 48929945346069) (lf 864770298527350800) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 118757322850326) (lf 4362543129) (lf 4362543129)) (lf 1826911) (lf 3408183))) (node (node (node (lf 1006706695) (lf 864780748316999696) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 8264961087021922041886) (lf 100617059360903) (lf 100617059360903)) (node (lf 1876165) (lf 140749300858916) (lf 1876165) (lf 1876165)) (lf 860261)) (node (node (lf 95117487743109) (lf 954857684640038947) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142112669538808283150) (lf 864790089736650804) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 61028331806795) (lf 1103514964915290292)) (node (node (lf 83418980840614172431630340) (lf 1008922877850550356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 118756651761676) (lf 103916265447573) (lf 103916265447573)) (lf 119311441649815) (lf 3178765)) (node (node (lf 828746454143238280) (lf 7822131139562495524888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 101166210285606) (lf 1564861) (lf 1564861)) (lf 193520556818520) (lf 3293509))) (node (node (node (lf 13355835527) (lf 783709901133471768) (lf 13355835527) (lf 13355835527)) (node (lf 15637881009) (lf 7895990184446622285868) (lf 15637881009) (lf 15637881009)) (node (lf 15637995717) (lf 140753864360052) (lf 15637995717) (lf 15637995717)) (lf 15906676909)) (node (node (lf 87420906365067) (lf 954858784151855150) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 1008906378532208694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1843409) (lf 7852597337)) (node (node (lf 47830836387863) (lf 6715326490739862650896) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796967) (lf 129751902421006) (lf 31339772796967) (lf 31339772796967)) (lf 5973401625) (lf 3473693)) (node (node (lf 1288081172555022350) (lf 7895990173451506008088) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592303) (lf 15839133804) (lf 4362592303) (lf 4362592303)) (lf 1876163) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 135253084520516) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733)) (node (node (lf 9731907717) (lf 1008889885857701912) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (lf 1044953874094915720) (lf 202317388120144)) (node (node (lf 1225023080250851336) (lf 864791194952532022) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 92487031301390908245950482) (lf 13959913552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 119311307530437) (lf 140753999085758)) (node (node (lf 100615985488007) (lf 8264925050528321617936) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 1098975076034707476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810643) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 7895990176750040891422) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 135255500439656) (lf 614467) (lf 614467)) (lf 16040927463)) (node (node (lf 13624270987) (lf 954849988058832926) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 8265006131814288850990) (lf 130304812884133) (lf 130304812884133)) (lf 14832771213) (lf 958565)) (node (node (lf 7748434236364146507923) (lf 116553870327875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 135249057988616) (lf 64325255864341) (lf 64325255864341)) (lf 1761367) (lf 3416479)) (node (node (lf 31337759285257) (lf 954842291477528592) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 17181098006) (lf 12953526455) (lf 12953526455)) (lf 6376054863) (lf 3473723))) (node (node (node (lf 1543626759) (lf 954842291477438480) (lf 1543626759) (lf 1543626759)) (node (lf 15637733541) (lf 8265006123018195828766) (lf 15637733541) (lf 15637733541)) (node (lf 15369674949) (lf 140750643134532) (lf 15369674949) (lf 15369674949)) (lf 16040960235)) (node (node (lf 774698310208405636) (lf 963864884028997667) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142328850567594819598) (lf 954862082686828596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 61028331806735) (lf 7986667575)) (node (node (lf 99516071190661) (lf 6346364587667236257808) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 135249326424076) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061571270) (lf 3408145)) (node (node (lf 972878684850667656) (lf 6641602569237720039448) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564851) (lf 127554489745446) (lf 1564851) (lf 1564851)) (lf 141302345490641) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936280432230564) (lf 810742496161595436) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027382921) (lf 1153055658985029712) (lf 14027382921) (lf 14027382921)) (lf 7449960495)) (node (node (lf 96217938927759) (lf 1008901980485607470) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 954868679756595264) (lf 11879702701) (lf 11879702701)) (lf 1728595) (lf 1693418338862825560)) (node (node (lf 30238650327047) (lf 7895918111459421437968) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633258023) (lf 140749300678670) (lf 65424633258023) (lf 65424633258023)) (lf 6510288921) (lf 3408159)) (node (node (lf 105014031999119) (lf 810731501045317656) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 2097328) (lf 4228243487) (lf 4228243487)) (lf 1892515) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 6641602572536254922782) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557171377) (lf 135253218738246) (lf 106115557171377) (lf 106115557171377)) (lf 15906676901)) (node (node (lf 1122437) (lf 810734797835231262) (lf 1122437) (lf 1122437)) (node (lf 1351139264859291684) (lf 810743595673223214) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 7181295691) (lf 16577896691)) (node (node (lf 792713258540826760) (lf 1008906378532118582) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 16510050422) (lf 12282388627) (lf 12282388627)) (lf 134705007239381) (lf 17248821441)) (node (node (lf 7895918115861830975622) (lf 7822230214356251344912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 9002902902068126203924) (lf 31339772813337) (lf 31339772813337)) (lf 1827019) (lf 3457327))) (node (node (node (lf 10000343173) (lf 684626312694005776) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 810734799580200990) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663171) (lf 135255768875116) (lf 1663171) (lf 1663171)) (lf 16577847527)) (node (node (lf 3020005387) (lf 1008913529518686238) (lf 3020005387) (lf 3020005387)) (node (lf 8707655931444491223180) (lf 7896161322331974303790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15906414733) (lf 7852433461)) (node (node (lf 5704425491) (lf 117660831105102) (lf 5704425491) (lf 5704425491)) (node (lf 11363716797751741530132) (lf 81373255860236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 103366625961301253300994070) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 8265096187314162008080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 1153040261929697302) (lf 106115288703129) (lf 106115288703129)) (lf 1843423) (lf 3408193))) (node (node (node (lf 4764917767) (lf 1008895936393117712) (lf 4764917767) (lf 4764917767)) (node (lf 15637880999) (lf 7896161313535881281566) (lf 15637880999) (lf 15637880999)) (node (lf 47834057990151) (lf 1071971072335528016) (lf 47834057990151) (lf 47834057990151)) (lf 1071986469458493610)) (node (node (lf 43432789811215) (lf 1008900880973979692) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458762415) (lf 8265096207105371308084) (lf 131404458762415) (lf 131404458762415)) (lf 100949364644900102929465358) (lf 16577781943)) (node (node (lf 810731505810817156) (lf 7084234350616960499728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 82472901722126) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061472918) (lf 3227925)) (node (node (lf 1269899) (lf 7822194189957278826520) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 135251071254566) (lf 1400987) (lf 1400987)) (lf 1013431976714764496) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 819738699561877528) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 7084369473998944649260) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 14564335813) (lf 61030076637231)) (node (node (lf 711647915559436422) (lf 864790095440904244) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879702673) (lf 8265096213702441074752) (lf 11879702673) (lf 11879702673)) (lf 14295916691) (lf 1693417238545760312)) (node (node (lf 84023517546404981246148614) (lf 6715389541134645952528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1153051256509267982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101272279) (lf 3522847)) (node (node (lf 999903581552459926) (lf 7084369463003828371480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 118759604551736) (lf 1581247) (lf 1581247)) (lf 1990819) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 864774696573861912) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 135252279214136) (lf 1564847) (lf 1564847)) (lf 7047258149)) (node (node (lf 1188963496839159812) (lf 83568118751256) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 90068884478223274941366282) (lf 7822284272944942678060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15638143185) (lf 7449976913)) (node (node (lf 1187857) (lf 954862082686738484) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8265105231896812109908) (lf 12953460881) (lf 12953460881)) (lf 1744981) (lf 25502318700)) (node (node (lf 100615985504407) (lf 8264916043329066860560) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 118757188632596) (lf 135802102669463) (lf 135802102669463)) (lf 14564368537) (lf 3162407))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 7895981169550786134046) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 17181573200) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449944167)) (node (node (lf 1138699) (lf 864777994168983582) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 819750794927980590) (lf 130303739125925) (lf 130303739125925)) (lf 14027415693) (lf 16309182643)) (node (node (lf 936845489248239752) (lf 954868679756505152) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 78074452492296) (lf 31339638579237) (lf 31339638579237)) (lf 134704470204565) (lf 3219847)) (node (node (lf 1253401) (lf 7822239221555506102288) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 101165136543766) (lf 35737953542169) (lf 35737953542169)) (lf 15101305045) (lf 3424565))) (node (node (node (lf 13221798021) (lf 783715955024183312) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 819741998834958366) (lf 11745419399) (lf 11745419399)) (node (lf 1459221259480481796) (lf 17181868148) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15503777959)) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 7822239241346715402292) (lf 25841409253391) (lf 25841409253391)) (lf 1062970472298791052) (lf 134706416615636)) (node (node (lf 3556941829) (lf 963886874261880899) (lf 3556941829) (lf 3556941829)) (node (lf 134702322573477) (lf 101164465455116) (lf 134702322573477) (lf 134702322573477)) (lf 119311441748119) (lf 3293449)) (node (node (lf 101715094462601) (lf 6715326495137909162008) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 135250937036836) (lf 516139) (lf 516139)) (lf 1843297) (lf 3547567))) (node (node (node (lf 13355786375) (lf 711652308504789016) (lf 13355786375) (lf 13355786375)) (node (lf 12416491657) (lf 7084333445201925619756) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575395639430) (lf 140753059053672) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 892973)) (node (node (lf 43432789794823) (lf 864786796906020910) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384938639) (lf 8265006136212335362102) (lf 131403384938639) (lf 131403384938639)) (lf 5436465169) (lf 7986913337)) (node (node (lf 954862087250813060) (lf 6346391609265000529936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 114358739402766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48934106603545) (lf 3375389)) (node (node (lf 19059081228) (lf 7084333434206809341976) (lf 19059081228) (lf 19059081228)) (node (lf 105565801316524) (lf 13960085584) (lf 105565801316524) (lf 105565801316524)) (lf 1892581) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 954846689524039704) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 129755526299716) (lf 175926223028280) (lf 175926223028280)) (lf 7852564549)) (node (node (lf 10268778631) (lf 954870333587488792) (lf 10268778631) (lf 10268778631)) (node (lf 11745452171) (lf 963864884029276204) (lf 11745452171) (lf 11745452171)) (lf 1044953874766020804) (lf 1657385143260479568)) (node (node (lf 44531361882121) (lf 1008905283517022260) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691405331) (lf 1441947) (lf 3691405331) (lf 3691405331)) (lf 12544308436063486623812) (lf 17248936127)) (node (node (lf 118209782161559) (lf 783705505234534416) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 135249863294996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 680011) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 7084333437505344225310) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620096901296) (lf 135254426697816) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7449927719)) (node (node (lf 9597722763) (lf 86866653634590) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 864786791201767470) (lf 103915728511117) (lf 103915728511117)) (lf 15906513093) (lf 7852679221)) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 101164197019656) (lf 64324987412501) (lf 64324987412501)) (lf 9002984002601856041108) (lf 3318163)) (node (node (lf 31337759301641) (lf 7822284257551779889168) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 129752439291926) (lf 106115288719541) (lf 106115288719541)) (lf 6510338135) (lf 3424567))) (node (node (node (lf 1543577607) (lf 89619861979152) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 864777995108745246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613957) (lf 1062950678941237304) (lf 1613957) (lf 1613957)) (lf 1908967)) (node (node (lf 9731940485) (lf 954857689941966892) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852390) (lf 7822284277342989189172) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 44535523139599) (lf 134705476960436)) (node (node (lf 99516071190675) (lf 1008923970718318659) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859493557) (lf 127552744914956) (lf 134702859493557) (lf 134702859493557)) (lf 135804250415255) (lf 3244301)) (node (node (lf 972861642219094152) (lf 7895918115857467949080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548467) (lf 108862791794726) (lf 1548467) (lf 1548467)) (lf 193520556818512) (lf 3342661))) (node (node (node (lf 11208417415) (lf 783715955561054232) (lf 11208417415) (lf 11208417415)) (node (lf 15637815433) (lf 8264925065921484406828) (lf 15637815433) (lf 15637815433)) (node (lf 13356277897) (lf 1153040264211398712) (lf 13356277897) (lf 13356277897)) (lf 130307833233580)) (node (node (lf 96216999387275) (lf 963865983540641827) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 7896161326730020814902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1712273) (lf 7852597305)) (node (node (lf 47832447000599) (lf 7084261372214724771856) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 130851414065166) (lf 31339772698647) (lf 31339772698647)) (lf 6510288981) (lf 3490077)) (node (node (lf 1288081174635470870) (lf 8264925054926368129048) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 15973351534) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 8265096191712208519192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 21475369016) (lf 17181474884) (lf 21475369016) (lf 21475369016)) (lf 16443580645)) (node (node (lf 9731907717) (lf 1008913529116033048) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (lf 1044953874766020744) (lf 1990771)) (node (node (lf 97316511015053) (lf 100060793167926) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405043) (lf 14496784472) (lf 12282405043) (lf 12282405043)) (lf 134704738771155) (lf 140753998954686)) (node (node (lf 118208171532423) (lf 6715425569931664982032) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 9002839851673342902292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810635) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8264925058224903012382) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 17181769832) (lf 680003) (lf 680003)) (lf 16577798375)) (node (node (lf 7453250302387237781643) (lf 963857187447791646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 954858784151945262) (lf 130304812884109) (lf 130304812884109)) (lf 15906513037) (lf 958549)) (node (node (lf 1220629) (lf 116561319460942) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 17180983304) (lf 64324987297813) (lf 64324987297813)) (lf 48934106488855) (lf 3449251)) (node (node (lf 48929945329673) (lf 963849490866487312) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 828759098526203926) (lf 106115288719513) (lf 106115288719513)) (lf 6376054815) (lf 3522875))) (node (node (node (lf 2617368583) (lf 954870333050617872) (lf 2617368583) (lf 2617368583)) (node (lf 12416589991) (lf 954849988058923038) (lf 12416589991) (lf 12416589991)) (node (lf 14295801989) (lf 140750777352262) (lf 14295801989) (lf 14295801989)) (lf 15906726091)) (node (node (lf 1171471) (lf 963864889196724268) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 963869282075787316) (lf 131403519221931) (lf 131403519221931)) (lf 100949364644900102929465414) (lf 16577880279)) (node (node (lf 117108257235077) (lf 6420151563962208682000) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 17181016076) (lf 103915996881045) (lf 103915996881045)) (lf 8191327264458147414166) (lf 3457297)) (node (node (lf 972878684850651272) (lf 6715389545532692463640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 129753513033766) (lf 1564843) (lf 1564843)) (lf 141302345474257) (lf 3244363))) (node (node (node (lf 1122313) (lf 810731500307120152) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 7822230229749414133804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638143175) (lf 1153055660864077932) (lf 15638143175) (lf 15638143175)) (lf 7449927759)) (node (node (lf 96217938911371) (lf 819754091852234787) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 963875879145553984) (lf 106114751783085) (lf 106114751783085)) (lf 5839167571) (lf 1693418338862825528)) (node (node (lf 47830836371463) (lf 8264852992934283558928) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633159703) (lf 1153022669206519822) (lf 65424633159703) (lf 65424633159703)) (lf 123709622509781) (lf 3440927)) (node (node (lf 122606218043535) (lf 7822230218754297856024) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 107764488110136) (lf 12953575607) (lf 12953575607)) (lf 1990891) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 6715389548831227346974) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 17181491270) (lf 141300197728441) (lf 141300197728441)) (lf 16443547845)) (node (node (lf 10268844169) (lf 810737553727979550) (lf 10268844169) (lf 10268844169)) (node (lf 1351139264859291660) (lf 7822230230848925761582) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 12175328513094792527882) (lf 16443662547)) (node (node (lf 936828446616682632) (lf 1008913531129298998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 2097307) (lf 16308953267) (lf 16308953267)) (lf 134704738771141) (lf 17248813248)) (node (node (lf 7896026205551489900690) (lf 7896017190651223769104) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 9002947938064399990804) (lf 3825655861) (lf 3825655861)) (lf 1728715) (lf 3506479))) (node (node (node (lf 10000375941) (lf 734173610343907344) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7822230222052832739358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 17181802604) (lf 1728707) (lf 1728707)) (lf 16040911047)) (node (node (lf 1140957189) (lf 783720896249823267) (lf 1140957189) (lf 1140957189)) (node (lf 8707709976289488486540) (lf 8265096203806836424750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15906611341) (lf 7852564533)) (node (node (lf 1677893637) (lf 123156241842254) (lf 1677893637) (lf 1677893637)) (node (lf 11363716797751741415444) (lf 7231790286609372577804) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 103367511432038939215151126) (lf 3383707)) (node (node (lf 84628054252196339615170568) (lf 8265105194513416765456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622745) (lf 11812503588) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 3440961))) (node (node (node (lf 4765048839) (lf 1008885487811190800) (lf 4765048839) (lf 4765048839)) (node (lf 15637733513) (lf 8265096195010743402526) (lf 15637733513) (lf 15637733513)) (node (lf 12027736546106338197510) (lf 140751448440912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1941613)) (node (node (lf 43433863553039) (lf 1008913530458210348) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 8265105214304626065460) (lf 131403519221903) (lf 131403519221903)) (lf 100949364644900102929432590) (lf 16577650871)) (node (node (lf 954846693886673028) (lf 684626313432203280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 90169483231246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798001593970114710) (lf 3277077)) (node (node (lf 19059081228) (lf 7895981166252251250712) (lf 19059081228) (lf 19059081228)) (node (lf 855787295240175770) (lf 17181229094) (lf 855787295240175770) (lf 855787295240175770)) (lf 1153045214564942040) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 864774695634100248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7822239236948668891180) (lf 1400875) (lf 1400875)) (lf 15638077637) (lf 16040943791)) (node (node (lf 783705509597364358) (lf 98961281417251) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783057) (lf 8265105220901695832128) (lf 106114751783057) (lf 106114751783057)) (lf 16309215443) (lf 25502318700)) (node (node (lf 87421443301523) (lf 7084324422609508073488) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104703966975552176150) (lf 1153052356020912142) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 123709622509721) (lf 3178789)) (node (node (lf 999903581552459918) (lf 819738700300075032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 127555697705016) (lf 12819292335) (lf 12819292335)) (lf 8929278100447367282850) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 1564831) (lf 17181376568) (lf 1564831) (lf 1564831)) (lf 7852630117)) (node (node (lf 9731907719) (lf 107212584894488) (lf 9731907719) (lf 9731907719)) (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (lf 14564335753) (lf 7449944145)) (node (node (lf 9346855575561) (lf 954870335466537012) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446912544912) (lf 10403020812) (lf 864788446912544912) (lf 864788446912544912)) (lf 48933972254741) (lf 17249001711)) (node (node (lf 118208171548823) (lf 6641611572038928285712) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 129752305074196) (lf 135801968418967) (lf 135801968418967)) (lf 15101272217) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 8264916051025648255006) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 127557845188696) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274567)) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 7822239238048180518958) (lf 130303739125901) (lf 130303739125901)) (lf 15906463941) (lf 1108019665060905138)) (node (node (lf 1543675923) (lf 1008911876090232867) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 9002677715489687502856) (lf 64325255864371) (lf 64325255864371)) (lf 9003002018649834406084) (lf 3227907)) (node (node (lf 13745439023113) (lf 7896026197850478526480) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 108861718052886) (lf 4362543157) (lf 4362543157)) (lf 1843421) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 810737552788455440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 7822239229252087496734) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 17181884534) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1908841)) (node (node (lf 9731940491) (lf 864785697394393132) (lf 9731940491) (lf 9731940491)) (node (lf 61026049810471) (lf 7896026217641687826484) (lf 61026049810471) (lf 61026049810471)) (lf 1062970471896088716) (lf 134706416615604)) (node (node (lf 5704425477) (lf 1008922875703066708) (lf 5704425477) (lf 5704425477)) (node (lf 134702322573461) (lf 107761535320076) (lf 134702322573461) (lf 134702322573461)) (lf 122610110881943) (lf 3326217)) (node (node (lf 119307280507017) (lf 7084261376612771282968) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 17181212708) (lf 417835) (lf 417835)) (lf 1585320401457315920) (lf 3178821))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 10134610055) (lf 10134610055)) (node (lf 15637880997) (lf 783720898397323308) (lf 15637880997) (lf 15637880997)) (node (lf 14027382981) (lf 1071986465498316908) (lf 14027382981) (lf 14027382981)) (lf 7315693613)) (node (node (lf 43433863667727) (lf 95668451000366) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 954863182198456374) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510223377) (lf 7986815065)) (node (node (lf 1237015) (lf 6420178585559972954128) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 118756785979406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510288983) (lf 3391773)) (node (node (lf 1302559) (lf 783709903281045528) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 14496956504) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 963853888912998424) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 130855037943876) (lf 175926223028280) (lf 175926223028280)) (lf 7852564517)) (node (node (lf 1122439) (lf 963853888912646168) (lf 1122439) (lf 1122439)) (node (lf 15772016811) (lf 1008900880974069804) (lf 15772016811) (lf 15772016811)) (lf 972891882010476680) (lf 202317522370640)) (node (node (lf 1224988445433233416) (lf 1008905279020490804) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7717969971) (lf 12349300792) (lf 7717969971) (lf 7717969971)) (lf 12544308436063486623764) (lf 16577847519)) (node (node (lf 100615985488019) (lf 7822203192758487072784) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 17181081620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 190221820510282) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 783713201815928862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 17181638744) (lf 565315) (lf 565315)) (lf 7986798663)) (node (node (lf 11476770955) (lf 107212987547678) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 7822284274044454305838) (lf 130304812916909) (lf 130304812916909)) (lf 14027366541) (lf 7852679253)) (node (node (lf 12013723795) (lf 116553870327843) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 129751499767816) (lf 31339638464533) (lf 31339638464533)) (lf 9003002017000365523092) (lf 3326211)) (node (node (lf 48929945346057) (lf 7896071233846752313360) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639157) (lf 130851950936086) (lf 12416639157) (lf 12416639157)) (lf 6510338127) (lf 3359035))) (node (node (node (lf 2617319431) (lf 107212048023568) (lf 2617319431) (lf 2617319431)) (node (lf 11879637157) (lf 7822284265248361283614) (lf 11879637157) (lf 11879637157)) (node (lf 15369674949) (lf 1098979475960266808) (lf 15369674949) (lf 15369674949)) (lf 1908965)) (node (node (lf 11611021453) (lf 954857684640227372) (lf 11611021453) (lf 11611021453)) (node (lf 11142328842320922066958) (lf 7896071253637961613364) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 61028331806791) (lf 2023543)) (node (node (lf 117108257235091) (lf 1008923977362178134) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 129751768203276) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164759) (lf 3293453)) (node (node (lf 972878684850667668) (lf 8264852997332330070040) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548459) (lf 114360350015526) (lf 1548459) (lf 1548459)) (lf 193520556769360) (lf 3162439))) (node (node (node (lf 13355901063) (lf 783709902542848024) (lf 13355901063) (lf 13355901063)) (node (lf 15637880969) (lf 6715425585324827770924) (lf 15637880969) (lf 15637880969)) (node (lf 14564335815) (lf 1153055657374416952) (lf 14564335815) (lf 14564335815)) (lf 1957999)) (node (node (lf 87420906365063) (lf 963865988708352046) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715618958) (lf 8265096208204882935862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101206673) (lf 7852466233)) (node (node (lf 30238650327059) (lf 711647911196475408) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 135249460641806) (lf 65424767508519) (lf 65424767508519)) (lf 53332287332377) (lf 3522845)) (node (node (lf 1288081174635470862) (lf 6715425574329711493144) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228309039) (lf 16376004724) (lf 4228309039) (lf 4228309039)) (lf 1925351) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608674) (lf 8265105198911463276568) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197744825) (lf 127556637229126) (lf 141300197744825) (lf 141300197744825)) (lf 15638241445)) (node (node (lf 10268778629) (lf 774708756708950046) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 6715425586424339398702) (lf 59926403915789) (lf 59926403915789)) (lf 1044953874766004360) (lf 7718199347)) (node (node (lf 97316511015049) (lf 954863187500105782) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 15570526312) (lf 12148170899) (lf 12148170899)) (lf 134704470319301) (lf 140753462083774)) (node (node (lf 118209782210711) (lf 7084360451406527102992) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 1153022669609173012) (lf 1515577) (lf 1515577)) (lf 1810587) (lf 3359023))) (node (node (node (lf 4630814725) (lf 98966985793588) (lf 4630814725) (lf 4630814725)) (node (lf 56628003266567) (lf 6715425577628246376478) (lf 56628003266567) (lf 56628003266567)) (node (lf 1614019) (lf 130857722298476) (lf 1614019) (lf 1614019)) (lf 15638257863)) (node (node (lf 1155085) (lf 1008895937332641822) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 963865983540903982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15906611397) (lf 958517)) (node (node (lf 1677893651) (lf 117653516173347) (lf 1677893651) (lf 1677893651)) (node (lf 11363446580124630417428) (lf 140749300629512) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 65426780905495) (lf 3482023)) (node (node (lf 48932092846101) (lf 1008885487811280912) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639129) (lf 1062946279149895702) (lf 12416639129) (lf 12416639129)) (lf 6375989279) (lf 3350935))) (node (node (node (lf 4764852231) (lf 963849490866135056) (lf 4764852231) (lf 4764852231)) (node (lf 11879637129) (lf 963857187447881758) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 1044949474571255888) (lf 1630279) (lf 1630279)) (lf 16040943819)) (node (node (lf 25839664226311) (lf 1008900880973791267) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524477583) (lf 1008905279020580916) (lf 97318524477583) (lf 97318524477583)) (lf 100948774286038799349235726) (lf 16577880247)) (node (node (lf 117110136316053) (lf 6641512492847125954576) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 828759097855115276) (lf 134702859460773) (lf 134702859460773)) (lf 9076798002144061571222) (lf 3522833)) (node (node (lf 1302683) (lf 7084324427007554584600) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 130853024677926) (lf 1466539) (lf 1466539)) (lf 141302345441489) (lf 3359055))) (node (node (node (lf 13745036271623) (lf 819738698689306648) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279761125512) (lf 7896017206044386557996) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14564253833) (lf 7449927727)) (node (node (lf 96217938911367) (lf 819754099167117364) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526737) (lf 1008911876090347584) (lf 97318524526737) (lf 97318524526737)) (lf 14430150867) (lf 1693418338862694456)) (node (node (lf 47832447049751) (lf 6420241635954756255760) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 1153035863346249742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564384981) (lf 3473695)) (node (node (lf 855771350710796430) (lf 7896017195049270280216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 108863999754296) (lf 12953575599) (lf 12953575599)) (lf 1925283) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 7084324430306089467934) (lf 12148121765) (lf 12148121765)) (node (lf 141300197728433) (lf 127557308317776) (lf 141300197728433) (lf 141300197728433)) (lf 16443547813)) (node (node (lf 10268844169) (lf 810734798842003486) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292621) (lf 7896017207143898185774) (lf 97318390292621) (lf 97318390292621)) (lf 1925323) (lf 16443662515)) (node (node (lf 7674638247921714299016) (lf 105558351282211) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 101166882185272) (lf 16308920467) (lf 16308920467)) (lf 119311307415701) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 8264952072126085890064) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 1153040261795479572) (lf 35737953558553) (lf 35737953558553)) (lf 1728667) (lf 3277107))) (node (node (node (lf 11074117765) (lf 711647910458277904) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 7896017198347805163550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 135255903092846) (lf 1613893) (lf 1613893)) (lf 16040911015)) (node (node (lf 3020038157) (lf 783720904101576748) (lf 3020038157) (lf 3020038157)) (node (lf 8707709974640019669132) (lf 8265105211006091182126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1062970472298791108) (lf 7852433461)) (node (node (lf 3556974613) (lf 123151745400899) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740197) (lf 90169349013516) (lf 101716973740197) (lf 101716973740197)) (lf 103367511405016791359471638) (lf 3178761)) (node (node (lf 10330573028832560988168) (lf 6346391613663047041048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526425) (lf 101166076067876) (lf 12953526425) (lf 12953526425)) (lf 1827031) (lf 3473729))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 12416589989) (lf 8265105202209998159902) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504384708614) (lf 140751985311832) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 893035)) (node (node (lf 25840603750411) (lf 810743593928343587) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 864791189248278582) (lf 96218744414351) (lf 96218744414351)) (lf 1712209) (lf 1112522164304265398)) (node (node (lf 954862087250813074) (lf 7822104113566684741648) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 11812323342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3293461)) (node (node (lf 19059081228) (lf 8264916047727113371672) (lf 19059081228) (lf 19059081228)) (node (lf 12953559221) (lf 12349472824) (lf 12953559221) (lf 12953559221)) (lf 1153045214564942032) (lf 3424597))) (node (node (node (lf 1188959098322862084) (lf 864780748853870616) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154485291) (lf 7896026213243641315372) (lf 3154485291) (lf 3154485291)) (lf 15638143173) (lf 16040911023)) (node (node (lf 783713206245908618) (lf 98966985883700) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12953460909) (lf 963886874261880910) (lf 12953460909) (lf 12953460909)) (lf 14430134419) (lf 25502318700)) (node (node (lf 100615582834835) (lf 774698305979777040) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 11812372500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564384921) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 7822239225953552613400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 129754720993336) (lf 12819292319) (lf 12819292319)) (lf 1876069) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c383870d0a2e12f41e883db07b21c741a082b1056a108c155835d0a4a35f21a0c6470d9a14741a044bd896e12ec30c84bd08921b3225ec4bd0e3a176c23f8b16897b0f8c1ed8d2b056b0f841a88421056d0ac61f082f51ae61d8a150c6190cda0ad438682b11ae22c5415782a107ba1a7c36282ff09793606001877d10461c7a6bfc8350f5d2c5630c82b11ae21c3415a866d162a0a1c34085f10d8a35fc363421d84061f2c10e4d7f992a12f2399c8290e661fdc2e5481d87d6103a39ac735103935f636285f10d0135ee2178444967b00bc01b8b3c9af3208c3e74d718b2e16842604b1585621c3415a86190cda35c458a4d75840608626b8c61905660f7434f83450d8d2c5615b83e307c21b3425ec5810e390ac638582b50c3219b415884ab097a2c342d18d710a2a1b1215ac6190cda1c2c38682b503b20f442cb859f0b42176c260871d056203442118c950d9a14a434ec3bf02b50d0658d8b150dce2c5a15ac70d0e1618643368d75056212ac25e82a7056a176c2d183dd0e3a1a7421183410d8d35d6386870b0c3219b46ba85f10d3e35e42d385a90e3a1b341f083dd054232526bcc70d0e16176c38e83e11aef1a0414383dc9aeb186436286c70b520f8c2ed84c10e3a16742948353068e108c15083dc8a2f186425384b70e16168c34e85170d8935ce1a882b69ae31a742d14d6f865e1814019821a9adb0a1c05880f89ad704ac0ae4d69830e17040ff4d678b86101c38b4cb587fe32d25e7cbcf0b9535962d484490981358e2df86dd0e2935861f8816903d9357e1f980e703dd354e1f58410982f16b45e8c5cd179f10445e6c7fd0ffe1f020fdc1d703f510b62dd842c8e4b0a1c17a82ec885b1c6c1fd871682cb172c28481e082bf057c0048164885710b41e5842a8e471d0400187250e45119603784648ec70bd46814551903e1d8a232c4390aa219042324b63880a1c62080c04d009e0144025804902022d8c5d38be3179a0b5c12c8c17179e190c60d86e904aa2fda5e7c259182e083412a824d17ee0e243748c1a9743181410c4101820a0134027804b009210e45e78b0b16b62e845d182d70c8a04042328d270b820ffc0fd4bcf821a013c025804917a22f945b28bcf05ae09646938255183e0e245fc86e918452f46082804f009601246a98bd108de09546b08d5f04b2358c5b44d6184aa11bc16b8d611ac72d9c3788b609aa710e45e486451aa5358616b825916d1357e6938645087204040cb84648ebf14842c4472d8e5a1d7a16fc0b105be03e26aec31d07b9356e2d484c49ab30c541c64d57802e066a6aac293060d2f462378bd1009211c45e984391aae11943208d549aaf11c45e985511aab1b9c5ed4d5388e211945f4846f0aa22f9c3738bf09aa313dc2d14d4f904a1dfa68bc69b0dbd1e0e09683dc8e631cc43c140b583b602d23b8cd170ee1353631e864505d11cee3bd85cd0e7620026a5c5b10b6e2a3a69ecd3d0ee1352616b82769a8f093431f86430e313516106824c9a8704bc0cc4d418256066269fc4eb0bb5135e2d784d70b9a1f5e3eb8d3d906a1fd269dc14f02aa008269cc5f50d8d34de2d485289a6b1904699c43908c934c668d85cc9a5f0efc6954d2d877e0f84695c2ff084534a621c864508c9349e1068645049934962d384eb09811d3640c874c9a4720d43eb475d90161d72690c69b0d891e9e39d87a69a3f20943e447e3906a1f8a68ec7670fed1e4e41587929a3732943fb4d198fc6345e41a88269a2b0be421247cb8f961fcc3c04d1387c233f2688c7a5103e1da2647c5e3191e1f1a687c6530cd9343617c8d009a171e9440f882c9a130a1c1744c31850e19ac11182b8984f309c37586ed17f5309e5fe86ef184d30ae6018c2b0de230c2683c2b707ba084c18483389a0b1ce44184811816e197467e47378e6e2042681c3e1084534061df842299270eec6494cff841e08441ee4cfd850e0af267dc4a10b4533e61f48cc499ef0e9c20a8cf58f7633ce3998829199533c61f48cb899df1eec3b3c82b0ecd33b665e840c8f1b0f8c14382f3043e33a425a82b88e431c843c6828499d70f045ef4ce9843e0f8c15b4ce7826207ea672c43b087a168a671c30b067533862b184f50a1d337e2d98cdd89ea14f266dc0d104520afa407c80f0d251fa63dc873d8e7a1fa42c74cd983c21c0409a86a90a5532fe3328cbe99af199414e4cd58cca334e2078cd1997a1c0a667c6650e05333618a8cc099971adc3804cc981b6328a663c6b7198b103c661ccbd0e01330614383e307b932fe1d386b7081a1bfc65ecca50f7532ee3328ca699730c2c1bd4cb7876e074a65ac1d7030a07ea659c77d0f0b208c3c24cb181ce19e45b64caf81b616dc65140ff81fe003c08047c38e761f0a401c7211006178a3cdc8130f351e5e41a8796995b04ac01041fd83ae07f2655c4f70a5532a61128276994f1a3c381880f901e3296415882899470fb4650c411193f07bc64ec7b9193720d43b847798ffe1de264cc0b70579325e21183cd071932561dc8c9387be108a648c3e30571323e4118802991b0fac645c411191302fc3e0876d83c61ce639c876c990f02fc642c1e302221d4e3b3882b0ea5320e2708c818b5e173263fc5f50bde075c0fd8187030a1b7a63ec5b107da07b263dc0a303a931e624f84be98ef0e7c209c3e90825) (q (ReplayFast.packedGroup 6 0x13c318808107a2117a710c1c11b1d32b60338cac847b18c411e4e1f88020ab26f6c0691bd9387630280290e821cfc6a787850fd6086c403827f1c390006040810100013876314804f100e08fc18583ef07930b443cd83c89c3716ec38a4e19807e0492306c50b0c19385e0158e089c2b1ebc3c8829c9afb35f411e4dcf8be2373a709c4d109791eae30887aa9c2317040fe4e0f8d3e0c8229cc7e50a71383632c8290869f00ac040416182560d3c0b04e0b85ae0212704c6031af5381e198860f043538163088d7a9c0718ac012810d099e12f232dc49f0cb5380618a838e9bff1c7c6fec74b018537ee1fa8c949bf300d4197821a99fb0f8c67e4181830204ca283c0370c22141c1978df78f9a1cc410d45078a0e111a6fac6111aea37ce3e584469be30f8421183d5057937be6a7839d0435209616e80848f5700dc223821b0a0a2092194c7410e7e353c3c2821b1aea08f411f832904fe0fbc3a487ab06f537760278ddc89931c7420b87188987130c2ca84c89b9318c402e87851b9208f26f6c2e50c7e35126cec5010d4604ca02dc05b1b3937ae1da84229bd30fd42124de78b961e3c3fb4dcb862a0d726a3c28f0bf933c63198dc0986310041ee4c2b8ece0782613c383033d2e8602c8dca962b0d4c29348358e7a1d92415c63d1a65208e20387518b8607f20a8c15102651836306844681d31d44074481f93320e9c4d547518ea21c9a40cc5290b3a130240bc5c303f120562cd85da9027128405a480b8f72103a404c62708b9201e314823c8fff329466747fd8b7a07f23f9c75d00051fc60278b148543194c15047ef841a351a3f6cc2718551fae1018ba0842f080c10b42158406085210dc203043511062178440888710bc22147db873233c2120c205048108e6102823888bf10c422f423d840a08f211dc20504751f161798c308ef71f143bd476f8f8a1dba3abc7c50ead1e7e3ff879e8f6f1ffc3fe472f8f6e1cba3a3c7b70e8d1cae3f9872a8e9f1fcc3a7475590261d523d2c81f0f491e3e415878e8e9320ac3a447b3906a1eca055c83501551ea641a87a88e53202c394449d903212723eac8190fb51c7e411871e8d33205c34c47b3902a1a622f1c8090bc51ec640385e28b1f1fc42c747a18fda163a3cfc7ef0b1d1e3e3f5858e893b1f5424e43c98f660f223a4c7b107910c4e3d083128e531e7c18942858f1e0a12055c7490155000e39480028e4f1c9c001471f8e3e000a395c72b00051cbe39780029bcb17d43364de38c620174268845c9b7301746dc46218416188210cc60b04311f7e21e87de9ae301746b84b3d80662cf26b4c1d71ad1357e2db8d5e8ec70fdc3b142df80d20b7a099c1d902650a461078290845f082c117432184220c82281c43d0a0507e60eb81f883ff075c0ff41f783ae07da6b1c4011ac5349e0388d269bc313dc2a942c182fa008215dc2bb079e0b02032c0651a6533361fe8ccc904b0c8c0b0478b8f6e1e2a3e4c4a10989111601a84310f0e20943e484448fbb20ac3ee4ddb99de102a6cec4311bb534a60388d288a47148c6ce4447885e111a11fc205047d372e10286291b95093616c824c9bbf18ec6e0424d80da08341c4824c9bbb009c0da80809bb714d422f47e78b1e1f9c40f87ec9bb301ac6994dd78b5214aa6eac5bb0bbd1ebe41a87af0791374e1f183649ba31a042fa86de9b9f17d4340453187f63252296c52d0b2614c26e6c5e70d01372e1b6823e9b930b0c07e4dc7897212a42d14dc58b7e1c5a402c825100a178a042c0ad022a03f2041c40507b9000604180010109370e217802b088d370632986809b7f090c3404dbd816e04926ddc7670ee51c2e38587c89b730814318823e9b6f101c2e187148ab7101c156c5c303f50a7e156829f07b9151e68f87d08a8b151c2a285a28ab315642cc855a9b6b15e46d9c4f70aad1d1604083938fe61d121c8c39107a60e4a6b7c2031add36c636283190d9136be1fd8c928ea320643a84b15840a08f458a80808ec3202c3b04367844a05641b1c367079a0d8a6d6c5b90bb536ae27586cc834306845c081b517f506860d981b9170906760d08011033936a66228bc7066a2e3a6d3c3ed0b622f3a6d2c12b02b51b362d285810bb51b2636685e90d91368e27585a709913686417879590261e526cfc27f05a11886310822e9b3b14642d14d9b89ca32ea414c2d1105220ac3cc4d99815a034a6cbc69b0d8d36562d38d938b76176a6c8c3fd0715363e095819a8433080c01782970431316e05680fc98b302b407c4c5798b2316c3418c569aff0f246bf882699cf075c67385a2849b190c126472587ee1c926c6c2ff07c20fec21447b587921f143da47ad903e1eb26c5c5bd0bb5362627c86a69b0f02b407d4d85841e0a2401044bd80a212f234ecc950d39360e1fb84229afb0b0c3404d73802617f26b8c63108bb10c422e4d2b8862017422f4b1f862a0f7258bc20d0c7e17f258ac7850e7d1f7e09885450a051f66096815a8f9f1adc35a899a8eff1dfc385c8250e81145e6bc87d8897b10c422e807f07a31f3c411873e86a3004400b80fa86830a1c17342b58a1a20b4158c81f0fbd0aae2e2871c8543186433682a1097612dc38587070e1a145c25e82ab0bb6147436686c50be20f441ed8b1b0dd20ac415b8351163d0ac617986808557186433682a10976) (ReplayFast.packedGroup 6 0x17f2795c4411e553d3e1d0824315913cae38e8f4f15a23cac5508d530f761d9c6528e3b15b63d842248f569e572b4456b84e51eb6191c7b08f2b105e20cc39b87c30d22104433783ed1ace2902795c6471c761c0456d86a90b5211242c28f2b0a4e1dac2cc87371eba3a8a7b0cad113f23d7e1d58c069ebb19bc3484f5b9eb60e841d58ac913f20bcc12180a304f13d6e1798c508d271c546db85ab0d25196e145865a88830e5c220865d191d3d663e1840e991f2b44638ccd108291a4e6648a4088831c742208aa115a20e5c20a87bb194a38ec56d84490ece1ee464d8f5715a20fac4fc83c10802358c56e8f231482170c6db8671870a07ea220cad1072e10543dd8ca51c762b6c22487bf0e6e243c4858ad709ca3d1c53c86650d1e1a4c37f8c710ce219d432586ab191e11027abc58503c21c0409a86a90a593d5610d8cb3047d3d4e2da81ee9ea30fb40f74f4f9e7229e27a6c0d91e9705a40f44f498cfa196a7a3c2f317e53d161ff83dc9e8705dc7a0c5b503d93cfe2ce84be9e5711240f08f2b026a12142964f3d844e09ea311c44b0c453cee6678d051d693ce63328c3c9e6f0f5c15f4eeb843e09ea773c04f1dd500be0178ee69e4316b47904e9788023a5a755c08b1d553b762da8edc800300940004e5387c6394a702c02f1c0937d601b8df4984f04bc613431384120c4a394c2090e510a1610382848e43081c390449d88661272798c2f31e61382e0348e0a847b017411e4e2180c2388279ac3f90ff9383e1a38e0e9e0f10e47834621808a1882799c3f91d8d3cc6202867f048e3422797c5830bb939363b38ca503c239343804f2d828207826c8c2431b213cae25f84c30b3a02dc297813503b93ca638e8d669e4f16b42e54f2587561052711c1ef1c46044a3f9c0a7005a1fca791c5b502d607b2790c56119b938961fe8e249e3f06141ff838a896f0f5c1e6821f05710dfe25384b70b450df61bf83c306f9383e0968e0e900f013c40347ab9a3e353c3d54f1d806e18442234f1b80c204ac0e0819e9e33019c0814f158c223c52306c611006e1832585c16916153c5e050884e9e2b00dc78a460d8c1a0cd46fb4d7d8c6201743c28d7c9ae700dc7024015802a35ca78acd7b0f9635d23a2cdf903661d143c044bd899e12f26fcc6111bf13c4e0a4814112ad34c6698870285af01a416b4f118dba0e52787c63f05b23702786c63f1b813c2e0c681ce85af076c0eb82d701f13c2631d8680962b149458a4f0783b2076c106807100413c1616e80fe9e0700140814f0180d2040a77fcc9d081d3bf60a08ab48fe71fcc0a545358c7a37021e8c1af0a6a0f4277dc6131a1d3be638584429def18d438c4d399a7219b277ac7ff0fed12f631584bc9d5f01047574ef38e823bc668f8e089ddf180c3e88d1f1af52c5e028845e962b0d6c0b1459f8ca62c5a2cbc1d90b2e167c0ae8b1502b53bb611482b69dd706e40404ee98e62178a3bfc77f00f53b9e10c878107260002772cd7b0e1601fa771c5b11d713b861f6840e9dbf10dc2634edd82d607aa76dc243076e09e276cc1571daf0ef40e847ad881e1eb43de4ed58cae168a0cac191032a0082769c4f70aee14a2757c35b1d5d3b4621b843b097d3b3e1ff85c1032e07ea766c497091e18dc6994ecb87fe06140fb4ec98b82061c0fc4ec78b82061c0fd4ec587fe064c0fb4ec39d6a34742e54ec189c616bc75fceb51a3a173275ecd3d0b9d3aee2e781110eaf1d5c4004eb983de3ade69e85ca9d6b02fc0f14eb389ea15942874eb18f761032757c61f045d3ab612282709d570edc124827085df16fc38a42eb85de0f541754ea989ea1cf2753c24307213a5e36e8e969d4b1b3c38a4ea3880a1c5a750cca51c75397606d8e5c9d370fec38d8e9a9d3f1ea43d14e9d8f2e0b2a686c3f71a193a6e1ef83bb084d3a6613f80e705a139de73b882c9d2f06341c74e958b761772749c7a50671393609a8e4c9d0b0fdc7424e1584fe3852748c3df084d375638d8dd48f231ebc3c8829a9d1f0b443bcc7790f393a3668583389c5716947154e8b879e0f2c1e6824305d21c1c1c64e8986160e7419c4e87905e1e547414e8585fa324a741c27f05393a0603a82769cff02741de81d49cfb158c35a86f69cf713d42b1853c9cf316ec38c4e778562143a125c24b1b2139d639587b09bd70fd46f54e73906638ea738c6b71cbd39be17f8e6d8766108a735c21f062e0d72734c3fb084539961f18e649ccf13bc2d385da818b032c0624e65862a087c1ae40c5818a00823f0c09d03a91e9e3d387e09cc71afc72b4e298dee38a43804e61819e049272fc30b1cad39761f885b502ee1b4c0f8837b0eeb1eb43ba413389f604ca72dc76f0fc120863e188209cb316dc07381f09c7b0f8417f8e3c9caf0cec3d2882d0e0134be1f083fb1a5d395632e87029ca7087c1af4e518e6e1a4271ac3e105ea38d2727c4f70aa939363548360902b20542624e4b906239263db85c69c8f16f465a4e458cca333c6d0829a9c5f100c7174e438ace173a720c0b704260ada71fc13f03c138f61fd871b085138ee35a87009c730fec2134e378562143271ac3f70851145628a85a29c6705b41bd4e3186161eba715c5b91c5538be07987fc9c5b0efc182842a9c5715d42ee4e298e6a20b2713c82d0e6a1bea712c24305cd388e3aa877687a3))) (q (q (ReplayFast.packedGroup 6 0xb2c168830d061e043c14e82990c5a08cc33d84cb0cce00a40558e749f4f03641f98f529f4b34143804fa388923b4a7cec1fd015a3d927c5c5c319693a761f58d5304fe3a743dc4f89821a06fa7b5c1fd01623d926b7c6c506c1330e362836296eb16dc6b04a5987560e84501494187ae0ba2388ccef082118762d48f6a88833274208434787da0eac77f8f2281f73e6422080fb0e3a0d1c6b3859914b2104438b87bb07a60f2c726459987d60fb451a43478e3a18746618347060e25042cc43478e222c741f18b75043e18ec7c184110f761d9c18c86df1ade028c2bf834706c63dce09a81e0868f0d1c0ea4d6f843e3e0c20887bb194a35ba7b6c19503f53d8632982b899871874388871d1ec20c1c66188330f86354c5368665128231a2661c94118d2330c3328a6d07d6354c71d87b91526326c05185851db2059c0c28a2701b207a24a0cd0f0bfe186c22589409ec30c5458e83e316eb0f741458f088c3b1c7458e8db70c3a2dd438a83d31eda3e0c20887bb1ebf0f8c7264d6f9ebe3d825bac5ab1ee603fc6518d6f16e918766db831508020e3431f861d1ee603fc1838b729ebb12847b24b7d8fde01a43a84a599ace16ac7b980ff19462df451a867914b138860b681ba988b02dc0f148bb84fa0f72312c66b0c4518761f18315080216461ee828b0d01141e10f836281f73e6422085910e3a03ec3278c450bca10143898ea30b7e17a436f83151ace187c361861d0486364413b80a31c42301c2c48b8f178e30542838c2e81f71c7475185bf0b56359c45d84050e263e74312863501f63e1c36f84110bea1a6c3dc866d19361664131825919920bc406a81ef180e35be1d08a4a81f7101438986351d4616fc6b382c3062a1b5c1218d9107b60ba41788c4117ba098c13680670c5a2f1c59a80fb0052005c3f881a50335189638e8f9d0c4a31166038c450dda30d2312cea30b7e16ac6b388bb080a1c4c35486250db63e1c20887b90f76326c65286ff0cca2a0454a8f8b144d189620287130d363a8c2df8b1d05861b7c1ed8369062a0f741ab83591882301c61a8bc7171e18946b782430efa2f743c2823a87b70f5c1e783db1a8d339e50b8177139d33261eb83cf06bd312e07a802091bb07ec673819e8e1f280c578816b149516462208f99080a1c742c8870f11ba17fc2258c4b19923d7430d861306c6250416e82d904ee023c05181fd1a82301c5ee8b7117660db47c44f5d844e193c3114cc9889617fc38e8405062a358c664861b0c260d8c4a082dd05b21d4413b8e211b21332638e8c3d0cca089c7ae4cc398d2314433283ab13bd312e22585ff0e1e101430f86c30c2a250416e82d904ee028c6258d630b12301c61a86f1185d2376387871d0cfa19fc3378f9d080a19b446e86d70b320b74625cc0716e207f41d08f888b3331a4628866507422a022c8c71d0cfa19fc3378f9d080a36dc38a85990b22166c6618cc911ba112c6258f8708221eec3df8ca50eaa1cdc72a84c7097e02dc26f81110d1e19947d0ca8f01b6289a625c31518960e32664c3190d4d330e2028db70cfa19fc3378f9d1986237430a8c07186a1ba46234cc38d520c64625838d1f0e314e661841098970b645f949419896314c6b980371bed237666485fd11ba366c4a04cc99e76236245dc8bb199216dc4a04cc99282332445d4f9f862e00827cec71d1e8d3d762258f5c9f370f8c6608cff063217f27ccc69508813cfe2d484491e7e149a747cd5f07e63a3a7cbc2cb06e207a27caceb51f2734143814f9187ba0a442d14f8f8d520d927c6c1571eb53d5e36d8f568523127c25082909f1705dc0f64d4799fe351c1ee4f8995d6036c5254f8787da0fa4525403f807e36627c1c3eb1f053e1675087ba97b333bc20a4bd397a62f6c3708bd89adb2d0c5f2810916bd31666b68c5919d13e0e1f48aaa9f0304345a14f7f815a33a27bec31907b93dee2f485e50dbd3de679b83649eef03fc7b98b709eeb0f7467f828b0bf93cae1f18f2a9ee73dcc55c80db14693dce06c80dd14b13dc677f8d609edf0a2407e4f6583f607f403380fc9cbb005c0cf4cb39a9e085a34accb30d2a203679d8a888d2b32cc34a865d0e3a397433483af077a2b945058ab307de2bdc27286790d1e203464d8f4d1ec6294a72ecb1d125224b41cb8405199a33045728af706120c64334866b0bfa19fc7518d670b7e294c72e8afc9643017c40b4695852632cc49589270e3a2c8455983af043e2b945f98c3d178e0954331865f042e3c545ee877d182a08d4401844908961a5435586c51889019624b8065091932ce1cb8cb30cba31c2659c71d1eca32cc7b6c30717e53dae22484be99670b0c5f9826904aa09ac12f8bdd187a2cd45e38c35100e19943318cb3042d3da605882909ecf036c2db81ee9ecb0e5c14984150f7632941de821f17e609a412a826b1ec22f7461e8b35178e30d40278663042e3c5434486290efa30546128d7908f6119c6178c1d0ad6117a7b1cdb71e12359a7b0c2931c7628542248f5d982a3c545e34b21880a0a1c1798b209eb711242c2852c96430f8c5908f2b85720cfe19f83dc991f170c20387188d2719fc2fe444188823cac32e8ad10e3a323c3498f4f9e7629e2349c65d0d262a846688d528d270e845648401121a24447ad8f4f05e63cc456b86131a121a4c3298f578dae) (ReplayFast.packedGroup 6 0x197414885a90a4602be26380af01a514460318fc485330444031851115662a2475a80bf04fe1dac3b7879510660a64109836302ae38ec57d451180c63f1466b806307f60f7c2118fc5022214441b183610426098418a81cb03aa2a040b3855f1d663ccc4118a9501aa2a3c369867909ca3dfc4138e809eff16cc69187e309b6163429e4eb395020fbc0b38fd318b607a43b98ca51d0338ec7ad8a928a2304d40ab8e73152504460888fb7097f018c191810501f62a221c7c315071d0e060a085710a210b1e2d484be82230b1c7bf8fb700c61aa44ef88db11ae3a0454784e50cf21c04653882f1062198c32f87550e6e1ce408881130d223cb40f080bd017204040d981b50c922a4c09a81370e5e38a42f185a908921b441c04e8180c603745474e7d828239ca5bec5c1032e07fa1c0ced315290dae33c8e8e858f1aa47cc80630d520f7c7da83f91d663ccc0d2832311b6235c54a8701104e20b4417883110661e5c3d487350eaa1cdc39c81e103c602f405c85c3196a2df40fd81fd1502059c06a86d307de0e0411982c70f6a0c341b5871f1cfa1d640a542c780c6075c13e82c707ba0d1454784e51d021a427dac6a900c63acc7db8fb49f730c5474b4fb78d523e6266bc27f017e3ad43b5879519ad3ed60318a2707e603643548fb48e471c8c0404fb58e02209c64d8d4b03dd3e667d28eb49eff1aa40318eb29edf0fe46494f5f9e762a0277bc76f16b53ace7d28fb498b703647db8a270ed602fc13f8795053131663198ef6977703740884b21850e0bcc15c468d87e21a32125c2131ebd06260c4824a849b0504759406380c61014126468d8eca326c5dd424d80c60c8c08283fb1f323ff403183fb1566101c52984010d19018e191810516423e6412682f300c52eee7b38af696430ee43b180628ebf0c541c540638ebe3ee4031406180c22c823b6c0b70ed92d6e4198704925b07ec03381fc8ebf0ee403146358d8a0d7a126c21f07c609347fb8e52849b0f5c25b8ff319d1018e7fe824d07c6018c31a824908462acc082900d043e0f8c18a835d1ca63ff4211892d1d9e2bf45ad8a0b0ebe15ac5f34b5b83ae0c545dd4063843e18d41f184231566018c13d86391a8a01a403681f72012294a031c3e308462b9410f8635156624a4496810500c6028c5058c5b14a6316406c816916b63f9c0cc4c5b9efe07dc62d8f6f19d13dfe7fc821f07c63f9c80585c11efe07f27fcc21f07c600ec01c8ff89eff06546c28f7e8c6b0f8c2118929125a087c138827320222b9418a838d0716394c1ae86351fce018434d8615007600842fe81db1f8d40461f184232022282c1d18bdea023087c807c0a304e140365298c59201303645af424d849a0bfc7dcc323020a1a527afc13506b939ce0f0876f1ce51d4e28185a2821f078c3a9810e98db14243f94c4b8dda1a4216fc34307b90b5e09a81d0849b0bfc7fe8ab3049a294c62580d907c60414636831505ae0f7438e82df16e10b5e16b8b0898db1a34559424d98963ff417f892d049a075c7f58e65062a09245ddc14d1f7109366258ffd05fe282c12b8feb062a3994729871d1b6e359c6b1824d15fa1d7c2b58c6d177606b459c468d8d1a2b92625cffd05fe2acc10f83e32012294c06c8c4b15ca0c541c6838b1ebe0d7436e8d8f0e3a019c5b84c4b9ffa312a804cffd05fe087c1f19009062a0e2c729835d1e3e1c740cb8a0b15fa1d7c2b58c2ea01701840cf500985fe1c747fe8929125a36dc6b390090c76170c10f83e307ae0a241458cc906ba1a6c36f85fd0c2a09dc01d8f6ca0130bfc38e8ffd1ace36dc31d8ae503ae0f8c1ee83190dbe301c76390078746282a7dcc3e307ba3ee40a98d84a00b0bfc64a500385fe14c2800c2ff08553ffe1fc8c949ffb10247e04f9b880a3e6a66ec56519b90e3e0cb838e9ff705a41bd4ff999d20f5c1ae4ff786ba3fd635481350eed3fce05b865d1f913e3e0f08701026a3e3a7f8c7a90f2e07f40fd80d502ce0b2c1e383769fdf1c745f94fed8e3a301a7f5c5c3080e2df27f4c7bb1aa53f9e18b812b06b93f9636e87189eef04147bb4fe3862a0ffc7f0c3dd0b863daa7cdc67f0cfa3e6a6e6c63b1b993f7e2da8ca29fbb02fc5a14fdb844a0d8a7ecc4050cfe0ba43218c8e8ce70a0c33982d09faf03646514fd584863c7a0e4c1c903f53f4e79d8a269f630fb420887b90f76326c3b38f671f613f460c584630ab13f3e3df840a9f9b3d9c54745938b2616742634fb382ae0c5c7d94fcb84223e7a7e4c7031a0a078a283cca50ece078438081350d52141a7e3c28b07b93e5e64d87971f2e1eba160c18305813e167c284109f8b3cec5364fc38cca09fc14d4fc1820a0c8c07d4fbf8e220782740c1130c8e3a027dec7bb08213eee20380d50ea13ee61f183dd06ba08a46c24fb79d6a289a7daceb514d93ece0be81329f633ad45474faf81fe2d7a7d6c0b71ab53eae18487ae9f530fcc0f74f5f862a3a5c57e85b5156603641f981ef0ee60c547af4e2383b20c5c6604c4b94a62acc346c68d15ed1dde7d281e087030b2c1e383808d1b03641f883e309ca16dc33c8d5f1c463a3c3bb807504fa1d543cd873702220b4c05b8231043e0afc13b865d0c8e1a3233dc0f71895199e38e8db689971ad42b88e28853b03741f7827f017e321c75a87650ed61e5c3d787550f2a)) (q (ReplayFast.packedGroup 6 0x243c48580ab15ae02e405e80dd05a21944165412d857a0f7432e866b0d3e1c0c73e883115b61ce42d48fd503c20dfc09a852e821f018c56483e105fe07744fc83a307de170c0eb80b703c61d943b4876f0aa21cd4419812d04fa0a8c38187011c76181c56d80ab15ba15ac369816d0df206fc323807504e902ae2d483ef0f5e0c34187879700c6243c48584f715ae168c06e8499021e0b4416580ab00f219463288e74825b0f8417f81dd0b86075c1fd83dd06121c0435486b515b616a47ea85a3095214bc09a812c85a70f8417f81dd206e0b4a688c56b1c411a7e34f86c685a73ff44f682d31a2238fa7fec3e107f6075c806903904fa401c81583ef06161ed47fe50398d6e342e6658d0b1a0d40de05b900703c50b4e80689ed05a62aaa737c3fb053a0f847374db58dba36d281ac0d1056d1a9635284ff064139060f18e410671364681a8d9115a140d61d3839d15c940ce18e838ca0630c2c19c4d0985e6090c1fe8d088a031404353502f863e0f72816c6bf0286395a815ce3f140540a617f902787ea39b2812c7671fcd408e8038fe6a0270e946ed8e3e9fd33fe47ac4273841608341394d019ff23fa245dc3c70612404a0eec3f91a0104b605b803d03ba056c3b2812d11761eba810c3e11cd90cde19b81e0a03f3ec45014fcd9f9a2fca80ec9cf0a46284280dc0a303a13f961d383a914153f4e06d8edc9f9b359c16e88228d7304fc5bf46ad88023f92212c3f5076610922f1c6ad0d72178a7d0c1490d760cea338c671078136461d08ac896fb0ffc5be42e18486389417583d705c10a767e9829d144e3644540806314f20fc467987731f99364614e8fd3144e018c53c8d911dd30fb480a4d91853a3f4c80d8a8905f2090c1d983f5144e018c53c8cf30ee63ba46a58fa1128307ac0b38ea71b221c1c4a04ee985f20ecc1fa8a27084a0f346a58fa11dd2364280dcfd314da0a74513806314f233cc3b990199abe2a3a80bc3f10f52326c1bb81e90462035417341bb83761da280accf30f763f6e1d3840e901b0c6c6c8429d853a20327a7c2dd060d20367a78fdb074e332c65e841510193f5627d84f9064102c617180b0853b3f5414e4c4d989e34e46264fd59fa63f5264bc24305f20fe464b5013871a08c41664fd580c629e466588310e723e2c7ea4fb59ace36dc63f8f08853b0a747e9806314f22a0418586b7073a3ed47998a950da638a472b855f026a31ea397c139028a1cba7e9cfd31e9d40361d4839d14050a7603183b320260a741cb83bf076640325adc7b516b5404e7a782f9072e0efc1d98fb500c61adc332901197d62fbc69cc6191a7140367e98fb580c62a0453c89df1faa04fc18586b71f690b4e18586b7027e0cea167c2d3078a0b3a7a7c0631e9d402e32e84c2a01338342ce8d64a00f1dbc7fec83319953ec67d88cca9ff31d9c65281e106661c023d6c7ad0fb5331e5598f83198d3fde19a8700853b0a745644fe782920782731c1491cc53f6e7e98a8890231d9c65288109fab38fc75a89de866f1da43b787a510660cdc38182130cba0ae27a1c3f11e853f4e35b8f989f8b17943634fc18eca209c408c1e310221c0a3bac1770b6a0dec3ba81ec853b018c485890f154229e414e8ad69f6f18543634fb59a220cea7d8c8310e7238fa77bcef703c53e462cd84c09ebf10f421b85268ed7042c59546938cfa1a4a346c3bd0ed502be17682e900d2361a031c0af00c6208c3468f2905ba3fba7a6c45502b234da7a2c5a9098e16742974a5985ba3ca234aca591e891a361dc8f4c80c71a34191810500c603ec529406380c63ec4406468d815e1a3417c8dfa8d1b0c8c082868d0d2a0ee43464a5994b2401a346cf4d1f82294c7e08ae500c61a345444f4d815e10141ef82f908453d1652c8ae48d1b1a3475a4ee982ce07aa759c16d02d2297a740c5f50bde1b7a719c57709ee38362248d369b43126426347138c3219b2116c22d06c5190e75187130b7e190c36f42e18e0e0b826a8cda10dfd31262df871896af3134624829716ad0b86170838c99af13dc2bb85a90892149a62dc5ef0cd9064e0c9818f00411dae18a8fd48a470fc47b340af80c604140578519860e3fba288c5a91aa112fe00280fc815f0ee405743d38b863d92058c0b11c190dae2b88b0486871b4c719429989fe168a0ddc55103750a0e4138e3a85030d7430f8360849f0ffc1c64235862a3d1210bc27f06d504460a98fda815f02bc2888c8d015e102425f40af80c602bc5598cd7151102be2888cd70a220f7c0888063020a085c18a83f506be0d847268041026a1dcc0f08e730ede2a4c41987030cba16a411a81d70b860f747c882910a3202ba11ac3df02220c541af821307ea018c5138c5b1bf60fcc0f4824f02ce1d7a10bc0630532277c46b88db0a2204447af83a30a460c241e983170ed6170c7f5821703c2078c09e8137017208d441387010e061acc355865f1d0108d61f787af0506300c7f886b30d5639d210bcfeb0b860f4c184806313be0e8c1f788d711b60c8c3b2876f0f5e20cc14082830e021acc3558eb306863fc45df82351dd2085a759cb81027a04dc740cbcb1ceb08d41198e748ed7277c51380d902d22d845d280670331148e1f783df0222018c082835f06c2393402081350ee607847398f4d0ede2a4c513883307f6170c0eb870307ba) (ReplayFast.packedGroup 6 0x41ce3328d309fcb16c47f250718b6234c2837c3e1102141b606d84e31fe141ae3dd87c10ece32943db81650e0141a61d08412973f05040f08d1d0ac12ce62de83f903f50876308821c8b230f8c660859096532e7c59c81b716512e7e0dc81b3173d1f9e014807e8a871f9c2a14d2b8c6234aa833ce2f0d0115862b08f26a0cb169429345958b3a165429344478b52149a10ec21d088d418e2b985ce9b9b0fe46e6506182d20fc480b4cab8b4a15d46554f7987c6087c7bc505f8b8e346c380505d8fee1d9c652900b83c61c0c05b900aa0b707846dd81eca0b338fc6dd8f22a0af0bfc1f08deaa0ab100c2e1882303f605f433d50538cca33466688410a0a3411c7214e778b5a159c2e546bf99961afc73b4f498f8610520bfc3b702fd04461de8110851f0a3c7a44501863e1402194c033065140be0ec902ea09f1fdc7934cef99de354a7e0c5731f8141366ed81e2830305340c04fd581b23f52825c3ed1e45326672681e307ae32627d4c0d91f512d7e5af85cc8a5716742ca852aa093173c823cbcd0829410e1059042a08b124421b844b0bf9360e1ef8d8282a313ec0a8423583ae08d2821c20f0571060627f8180a08306343af503fa07e281c2b48af8a07f15bc2b08a088ea7159c2b68a5a862f0c5c18c8752a07b059c80b429d877a055c14e50218416408239dc5b10e7607aa81dc3bd02ae31ea81cc0cd004140de18a903588020e2a0a8c31702a1060618b81809d6f16c475b81ea8a370fb420845158a361452819c70b1dcd3dd61f18f74a05702840915021841a09c280fc4010dae40ca80ec153008d0d262b9834896bf34f40f6476b96be1dac5f250178b623adc0f6500d87da327a1a4c5670ada284a19fc349067d30c618a8c30a00f15340fd4f8197ca3e0459550018ace15b457c4ffd830e15fc2aa4f9f99fe3e7c1ee4ffb997a105231ac20b042218d27fbc5730ada272a31ac5fb0bda18d2676cced1c753fc62d883ed1fcb173469e81ee9fab0fcc7714fc18ace277275cc5b107da3ae26b7c3610d360a046b74faf8f6e173a7d1c5ad179d3dde1d089589edb0e8c4d04e5d801e397268ccd191e4107a61f981e89d3f3a7c19d4e5787e63c8a3b8c06d0aa90b4e3b38ca503c61c0c05b82d286ef1dc479142c58d6e395a0f4cc9b0f521ebc0f482c506ed325e3548c9699cf1b246858c6a8e1f339c3874f5d87f638c27a3c67f0dbd187e30f86c69a171adc685474580561d1200ac337002a17f2759c0670335339e7598ce698bb1a2462e4e6f870a0f021c3c3871cdd10961f48424897f2d0c595810716bd071600384be81f307140fd401b8d6e38a200ac015003603e2751c67b1e113a462df8ea29cdf04bc3514e41877a089404b82708d471a8c190477587e21dd2406c3bf200105fe0bf880c9c630ee47484e21904e333a6e6c5c11ed936060b490169a2317046d94d0b8d6a2b6a5adc29506620c945ad46ff8cca1bfa3edc1670fb5341e55083991555166e2cd8f5c8dff1adc37f4cc786160e6c7fd4c97826a0cea195cca50dfe1e4c3a4832b053531be13f87930e920c947e140ab874a2f6471f405981560162493c22120690a762c28c7a80b30a747a380588fb3375c2ce837e8f5b3fdc0f04671874e1052328c149171510961cc87ac86ff16a422484c6815702ac38e4379827e056c5bf43378032004c07c412d8cee192434840fb802e004407e405980b202ac38e8f7680b302ac031810501f602ac096871d01560a7414980631b6e1b3c6c88cc7200e078c0f080b9017a04e419b83ef202a0c2c493892b0d6e332c413882d0f521e9439a837906f60ce437a80591b021faa19bccf51556354c572412d8156018c082812d01f703ec568412d81561c742e184070156018c6b38db70dae04b41db806320461adc66588310e72078409a833718de0e9c7ad8afa866f3734363412d9fca19c460340ab853a02ac096837107c20bd4031833714822b241bf8fc0866f0dc41fd83e105ea0cdc21287c5050e018c8118ccb10621ce40f08135161a0f7434f839d1eb62bba212c2870d6e332c418873903c602dc5868d0a866f407c185900d050e3f0419b8c9b027e40721b8c3fb05ea4082096c29d01560fec1f081d705ea170c0ee8425050e0f74031865113f239f456d8fd50f8a04b434f80d10fb20dc2328c287201a401c0f180b72071109617a83e1076634242128707192d02ae14e8e6f01550dc62d485a3095214ba055c0ab05fe0dc40318aa1148203640828fae86ff326c2918ad686e302ac1f082ff06e228d455586b719960c2c1f8839d104e20b441887af0f4a1ce413e8e4086e30fec1f0900703c602dc58686b71996209c4168c9b0f4a0dc41f7830b073a1ebc13e8d0686e3292c1f98f6715d50b4e32e82ba821f0fbc71840ab9fd60f8417f81dd0b86075c1fd806305a6242c4878aa1159227e41f783a3021e04b413e80ab03c63cb40f080b9017a2b6c09a81370ca2344435486ab0d660a8c32e8703104e20b43cb87af06fe15441b88e75037e041c3394d1187c20bfc0ee89f90ca20e8c1f785c307f61c04413882d0f5e1cd41bf83730ded19462d4856b1f462b721bfc3ef1fe102ae1d185c303ae018c3b287690ede154441987030e0238ec32e86070d522b6c0558add1a220c3e09a82a388923d12055c3ef0f5e0c34187879700c6)))) (q (q (ReplayFast.packedGroup 6 0xa960a48b8481330a9415983dc811b02640468020807b00ac0278ee4801b02b401e800c8ca72f6475a463d8ca618f42fe509998462dbc0858b32a12f209c4188c9b0e7207bc3f9c1e10fe6078a65ece3b197a31da6f0c5b91bc142562d384ef0bbd32b661886de801b00346565055801a41526e6c00d1b993dd60068f749f9700347e54ea3801a3a8a7cfc00d1f3d064e0068192858300341604693801a1a4a33dc00d0cf53e6e0068f9a9a8f00346a343db801a0f6a7abc00d1ead167e006859e832b00340ca4d3b801a34ea062c00d018936160068d848bfb00342fe4021801a00826f7c629009e00a484a823f1bde0e8c0404def8c0a37bc3a05095809e181401487870f12353c1c9821b075202027e7c04f1c3a1f9a3cdc3eb0f363f3a709c10b1c2500ee09581c100761eaa702c6130cd91c2e702870b20f91f9e02787e69aab013c01488070fce1fac16181051aa9424e533897701b62862640c4e31901423e1f6871103c5149e27b85750a4d41e62738bd0a0cb2c341ee4c4987f6312282ec3d7079e0d7281cc00d018e40e22b2d03f0ac93be60158ef900fd4166006901f0d25159657d8afd0aca282a825c7c10f6e172a824c3ed202d402e27390489fff0eac82390629ffb139c2e74fab98561fda7afc3a5081d38061fa8e009d1f15cc7474f1787c2343277bcccf10621edc8314e01875a3802725cccb0ace392a76fc8271f560f7268ac3f71a293b4618281249d2b033c260491d87be2472747c88d1c7d142e079850a86830bd41a04e5381e6208a722d04b193a3b82708c16b1751305e1f48c169bd33dfc3fa85c6979b2f342074d378b8e344e67987f699cb10042e181fb1b6e0e142154ce187e64162213c3ad084d30e669e906298230fec1ee4c0b8d7633825c2cfe71cb6143a5b6c6c70d6e2fba5afc27f01ce3a3a588c65d098d253e13f8e4492970c14298493b86a614a249ac3051ffd24761d68de8912b0f7c44a49118d02323a483c4071d8d1dd6185839d0da61dd2457c4071ec912de25b8e52912b0c541d68360911b34742e7488789ce173242fc68116d9215617a8d12909f1c6c74a481b8616398a37dc5bf0aa917e61fc8e108bd70eec6c1434187ee0d02170c40105c117562df85a2843b00dc10e45d38b620fc45af45ab8d6a30e2285c40303f910ee0a08b8488733e4c0f0443787624102163c20704121d2200fc3f320f1003600f84391036252c00686fb058e39cc4a585eb0bf2142c3628c20858f10e440d801f1296408c2768f16803f007c2c09064803f10e400f8585112a3ec478b82c710621ce40f180b7087610dc2d484ed09810b1e21c801f0b0a22547d88f17087610dc381865d09da0b1a21ec301043e0aea00fc437087a34dc7fa801e88731bec21c800d0df610dc3fb8767194a42540f081e30e021c0c09a80b70d5219747a284c309da215479d86a910bd10e62e785cd0b5616c42d685af087210f4457893b0ae6175200fc5a91ebd003637d84371816003427685d2801b1bec00f800d087210f40f187670fee17342d585b10b5a16bc457893b20c617567fe88868ba71bec00f800d111a02dc2e9843b06fe213c2ea885491a31ad482f45d3816e1bec00f800d111a02fc2e9488d8df61974381883109621edc2e685ab0b6216bc67281d7115d174e37d801f001a17ac2fc85d30b521b1442fc85f0b9e17342b685af1269217e3fb8767194a078471d8ccb026a23447bc89068bab15b435a85af20bd174e21d8ede803f244484784370ba617545888ce4801b003421c8437003e13b4050848e803f17ac2fc843710be3c5c031902319961b1c4a588310a5a1ce47b9400d8df617ac2fc888d123a13b442f8f1700c61adc363800d204616144a5400d803e003421b8895027e056c5cc491d8df6244621b8c0a911b10dc8498c0a903713ac84b46fb9222426437d84df123a17ac2fc85050d8a10dc35a8c108df7223476887f710361bec4a7442987be10a2768c767194a137c21b900a9223223426f84371222426448e905d129f157c2e58ef70b5e15dc49a491d929616a47684911a12a1fdc40d86fb8a0a17ac2fc86c5213222342af8e7d0df615fc44a85cb0b5e221a37dce73026a1ad4811888d0abe137c21c84371dee426c488894f0922191c37d86f3072e1b3c3698363123a094c2008d589def3bdc2e5509ba04639f478b809f1129223644684df086e10e424785eb003e00342fc80a30142426442f80631e2e1b1c0ad90230a5a252a84cc4df212f169c7684f1790be018c488488d89be10dc78b905d11193c5e21c85af09be10dc24784e71e2d3bde2d785ad127522362e584df086e10e42478ef70ada15cc446809f10aa138c49a4ef789be3bda84ac767194a07842858700a0cb10dc21e85a520ca3fd42945065886e10f483250938bae423a768c43b086e3b447f984c0a12302dc7e4508f886e305277bc43b086e10f42d48527058e1304354865d016e3bda846c10700f5422e025810b00fd42260268029035a0202837c2f520dd176e2d285daa10f1fdc6415085819e0482841c2c3100d015e02b84d110113c6e1b485331e35420602880270366020283fc04d035a0d3a0b0c04102c1180e3018dc2962b3e747c04045808a2c5283ec025021a01fa83dc14103763cb283cc4e701b23f9283bc3ed0b622f4283ac0e7042d) (q (ReplayFast.packedGroup 6 0x2422858c7c30ede3b840f08863027e22725a6cb4d03c204d485886a90e0220cc3e18415003a004c0cd820d072e40dc82888a107c60eac8574b4d803a004c0cd8409041a1dbc419870317b20e5c81b905107c62d32858c20b06c642c41cb90b507da225c85ccffb199d42d6857840f0f76329485a8e4520a6225a85acccf11a942ce59f88150eed42c6108820b1ba542be8298866a15716ec00c8f64a0cb0ebc8554c2b8d521eec615836283cb082c3b38ca50e021c0c354865d06c604d40f280b70f0313bc3c050518422082c1af46358422082c31a504b8d52082c72388b1167a055c1d88362a067169c6c5502d8d6a158c714500d8bee17cc71789109f5316c477f463586ba055c31a48d99a3639da139c273077a0ebc1cb820b201a2ef420a87bb0ece32947d481e30e060a5c46288d90ae60fa45e785af1191403613983bd075e0e5c20a87bb0ece32947d4820b177a04d42fb85ed02824034816866d17d540b614b81e2a01b17cc2fd88c5119a32ac36f88d50da62fc27d4c20b10ce078c85a87029eab199446242738016007410583631e22057481082730d3a12242458bf30e3a16ec2ed4f11841608348074b4f8016006406988491fba23125a6c66516992d0e85b8b4f216a2d0a59dc3e907d6228459d88e29da7404c1e1902c9be716c46b0488983ae22225a8c7f710021d9c3e1840f07d62d444704dc387fe083410881971e2136e62d785ca9b5315b42e54d7f8b62103c82687b90f8202dc64d87b703de173406a84df023d22861f683e9114130de2d885730b952ff66658908977f04d46554bb98da62ee25b5c57120f52cee106820f08062cea5a8ce3f10d920862b785ca8def1bdc41084149113101c67f481596a220544444b51828204fc4814b4b881e208437c41c183822d2a5a6c8c710ce0e7c4624b4b91ee244c1d28878969316c47d44b4784fe35fa34ec3fb0d392d0635b88f6967b1adc44e4b0b89e21b3234ec69d0cca2cf41078013003a08445a083bb1bf60f7c43388c507ba075c44b819916152d0659e820f0422419420e85ed0bf61b1c2058c6a967b2cf434e865d0016006413980a10906122406984c2967b2fcc1078211167a419259fc6b721652cf620e9020967703cc173469d961a33fc34e85f704e638145f5469d87be002c00e841d0d3a2cf459d88c2967b17b42fd86c7041636a259dcfc90bee17b4105866d216d2c8e107821107c24192583c6b7108d10ee2b7843a902b052443947ad8bee17b4463866d0cca30da127c20d00260074108819b049e067a3c0c5a710290cc65e38c07065e0cc2307c767194a3fe43d68bbe8a4b002c00e85a502c5147672986811acd0d661f483eb11c50cc61988776847313ac2ec41c183820e6c1cc887e838321cc1cf88fa80f304140058019047201e40e0835901a62d145a1826d0dda2d321acc20b041a01e413b81c104720da41ac8b3f16822d14591860f066200a410d877d0f021e141c98db9169211d47738b4a86b30414005801901a507062008b5100f208e408285ed001617ec105801901a62cfc5a286c50a0a0704290851d16762d1c59e86111be637e20e0c239020a002c00c8b5101a62c1c10785fb0bda01e4108820d07160f743628b451682082c59f8b4b03822cec0db835903aa1bc45a6826d16850d667cc8866838314141ac85251b4a2d1c0e080370c222c8c8198dc296a3006400581050472034c5a84b61913a0364470407984720414005801906d20ebc1db80d300f12c968258414961f1124769852d1212160473b890c9017100467f440b8d6e230a03cc5ed0bf61b1c5a884790d6e102c03c8b4304d22c8a23cc6b710e5102e1068b4104162cfc5a1826b04d22d3459186050c52013c7aa4239817e08e219bd00d082908e65928239076e0ecc43388c7066e102c44b83ed10160fb4858440b88023b3c46a88c90ad6170c41181fb070a1c5438c82dd09ca41445f28be70bae236219bcb2504720ecc4638401020a006445f83eb08161ee464d83d3118e22fc1f590af112d08e65928105047222fc23c83ff112e0cdc06c8b6088f308e45928b0f020a33fc5ef8307083e301a11cc20b164a2efc1068bcb0bee17b41b482c304721e1c6a782190cda2ffa11ccdb9047608e45fb862902022ff423c8b2c964b17dc2f6866d017e0e5c106821121723c7c44b81a5041642ec46a85b5014609c4200838b02ce2c9417c88c707da2d760f68c9b0f72146a592c897020a082c45f833701b22dac5ae802f164942ee1088e96a17302fc43383970422082c85c83a911860f7c1afc35d1fea0d7a85cc8670756231a85bcbeb216b0a5c5de5035841a084481a50b38d6a240a858cc9b215f3d9c4644d898dba16fc6c4869316c542b633d88228c6f18dc6ec50ab84863562468c56d11a1167e27384e112b90bb6176859f05cd41be83787f68eaf044c3ab85cc837706ec0f04cb982ee0e7436983f119713bfe77f81ec83f316942248d250b021674294400f801e00140fc50a9862a0ec41b050a78b7a4252852c16b0ad2405a0fbc40301e607da457c5c3115d327664e8d5e83f316f416080ef03f1428e30a8d20a1430fdc17c8c94a13f1d5c089509d89fe06442ab509b8db21b542fe4ee58ad23c9a6edc5bb0e360fec38a4c2b826a30aa66ccc9b18f92e163b38ca519b10ace1d58ddb1e59) (ReplayFast.packedGroup 6 0xf6a32dc6690cb50a5e14b8b5a9073081473a483787de3e5a40ac92d11b91fb60278e1c8c870f0c45d43d9880a190a18bc3d9062d0d0e1d183428e130fc466346cb8b7e426c38a46518e3a358a292cbcd0b9510665868375841e084460843739f6223ea164c37303ce08345ee82c30bee17cc00980190d02040c62082c916e10dce16185f70be61a0462086791ace22aa1b7c20f163a08441ee820b07be11e4470841b066107a63418cd083470f9c20284070802239447181a320d20e843e08ced0f6e23a471588f11906239a0d1c8e31132004c00e81a311de05dc5d941998a4a3104105852517860f2c107819908321a7415b8293208612ec78a8c0e833314941e58709187e1004203840504162f0c1068bd707ce0664600836f122641440e8816283331c741cb820d17ae004c00e81c111ca229c489837306ea2ebc0f48199104e0ef431acccb02c5149638685248c1f083c1058527819e0ada292cbf30bee17cc16d868086f323ec005801d06f221fa28ec0a1204111e6591869c88db17dc2f9851c88270e646714337817e0cdc46484e707d216bc5e8440b85e60ada084c3ed0b6241dc2088109193d0e3645b8d5f12790e2e2718bba869703746434337817e231219ac91307de2392139c0d9066d0806270907683a33efc19a8c5282c723ec0e0890d02c610242f685fb0d8e0e2c13988f704020fa483487bb0f823efc65287b7026a39dc5fe85c3071a0744439857306962f3a0e8c1870af20744296846d1c9d0e3627b85ed0bf61b1c1e085791bad0e2e0b18505038224341c6838b08160edc23c440b82c614140e0890d071a102c2098409041606942b98dc3111224241f28f270fee2d4417982d28717058c28281c1121a0e34205841307fe08341088f1f071621cc0cb85731212411c7934413841a08441cb83ab1e3e11e2205c1630a0a0704486838d167a0fb410083970dde40f481a4201838224340b18505071a2cf42d883ed106e08047d4904d1f7e369c19b81270ae6014c636438d906e08043bb8701104e20c44198c9b0f6e1f0c73b9069121223dc6e1889d07da16c461b81ef18fa014c093909682c7070459f8163121a240c380883110661edc3e18e771b5241a448485b111ee370c44e4163803a002c0b181c1071a408c4a3438d967e17b42fd86cb0ca20e9c6658ee9198a20c445883e90f6e245c73b8dc312850d2e2d788fe83cb183c3dd41c1801600740e081e5069615d40ae838d102a15d459f85ed0bf61b145c5438d83ca07041a58575081618d21a5c1e503820d2c2938525041a08443f69051071a082c20990b91189104e1f48413185633123f6c7ed07560e8443c47ed841a0844828838d87960e3231ac5ed001600742fd820b02ba330a292c1e5038217b4005801d0bf61492293c1e5038217b4005801d0bf614941a58b5c871b1b741c6434b83ca07042f6800b003a17ec29281c106961b3c2dc86350b4a13dc6f085db08ce24ec293463583ca0704205c5ed001600742fd8211041605743628634869707940e085ed001600742fd8525038207943f683e708160d2c58d8cfe8fdb0e5c108820b081e33143dd86a90ece078409a8cab216618d61a583648afb1aa45df440b83ca07042f6800b003a17ec20585258d8e056c65590b288170e5c108820b0dba0d2c44488a1081e33143dd86a90ece3dcc1b2434b872e0f8c1a5834d195642e44338e7d119907960e081e5077a0e5c2f685fb0d8e102c59f8525198a0f9c1f68ec711611496662902307ce0fb4763889c881715f42dc85a50a4e32ac0e18e4f08ce176a0f2c1e5038215f42f685fb0d8e3c442dc800b003a102c13681d502c61494293847d0d99102e2be85ed0bf61b1c3f64273874e0e8447b41e5841a070431a83cb20823b1c450820b082230ac62941c183820794139840b07da0fa463886651eaa391c44b440b998a414c354840b19da3e34466427383ca083c105827319da33148268cd3081e1aa435b80b70cba1eec3e082bf0ece1edc1f181e1120604d42d28b0e84e707941f68273114210543dd8ca51c76412c380427387d60fa41f385f30bda17ec10881d71c8e208c7ba86df11c61b1c5a08c8f05ba2fba0f2c39707420e9c13988390526079447083eb20a50796204820d0416403c1838587207631ec0f281350f7639cc6a988e8907309cc106820b201e20e445f88d5118623141f58d53206e391c3dc8167112e326c7a0483986022d7448488f7108e391c5b08fdf113909ce1398b4d10712d761f19050969b083410582f3201d20e610688d51186231481b868d02ce225c1f685b516b909ce13990531e760fb441e8e4710910ab61f6905284e7083410582fb201d07060e0888904e60ab41d3887307c6219c8578f3b07d620e4717886c905309fc33c8829199d0ab613981c111122d3423c83e310ce0ab43298838969b3fec3804273838222242f6800b003a17ec1d5827307c61b1c0ad90b30b4a3ec420a87c10f6e2c3a139c1c10756222420485f3002600742fd820b07ca0ab420a87bb0ece32940f08701026a1aa41b18273060e0ebc36f819f191e0b7440b42ad880e17dc2f980130bf6403483382ad104634cc36f838517be2fdc60081150232045c5a28bf91c062cb20e0c01d0026066c2048b4d21620e5c81a81c0a16342c44198701167a11e41f68e452026))) (q (q (ReplayFast.packedGroup 6 0x211c02b81e50821015e1f6888910790136022804d108619942f685f70cda212c0e0871d18790136022884b04160bcc1f18845108e07946a94045808a107c025c5f70bda0bfc33688430cca2c641ba4045808a0f7c71c40458bee17b417f866d108619942f685fb0d8e2c1c63a40438af636b201dc2291f9500ce02980a701d100be0178c13006630cc01d8b3300563bcc019802f0076012c24b84911846304c599802b21162dbc0358045009e2f6c3228042808b00cc017803b0096124424b8b33008a3014609907f1762152c0158c2321162dbc040907d034a06cc5a9824f1175011601d8b330066012c5f8805b184630cc3438c3f009a1d0402285e0809b00cc017803b009612446118bf118262ccc015807f20fa42645a9806b1049012e5f8803b166600cc619805700fa1f1c3e687850e62311c025804d1809012e01d8b330096306c028802f182600ac02b8081034a00cc619862700fa1f1c6bc8b170a66124c275858921021bb45c68521188501f60198c3300762ccc0178e171825012e2378c2d17e200bc609803b166600ac0198c3300961e1c3c48d1f0726180c3788571180a016c040404b88de30b40198c3300762ccc3758c4317e2012c5b7811900d6015c03e8b53000206940dc81af036a30145d88b8d06a609545ed8807058603f40038da480fb2fc401d8b33006630cc705808521062f6a02bc02f182600ec599802b00663bcc619404b88de30b40198c33005e304c01d8b330056382401d8b33006630cc0178c1300962fc43e687470e620d3c0dc8c05188e013612f825508422f146aa8bda80870134699854b176100ee5f88033186600ec61d8259006601f4619403b806630cc0868261178a04ac61f825717b6010c0198c33005e304c0b08c430dd618346168b8d08ee306c02b803b16de045c2ad8f0482c300bc60986191a1e0a4c78a412b806630cc343810d984601f624388e680b7013c1974045805e304c01b80331de230ca021c02f182600dc0198eef186500ce0218033180a09ac5f84033921200bc609803311fe2f6c027802f18261d145c68397005601d47739089010201fc6168bb1034a04ac23a8c1b090a308c84c88c50016093c3d585330fa234aa019c8d50e8100be0198c33005e010e599826d17e100ce01788e3166500be0178bc50066240c619402f806630cc235802f17b600cc47f8c32805f00cc619847d005200cc619847f185a0f443188bb11c262dbc033802e806700cc03e8bda806700cc314804500861d0439f8d4f1af21124086847b08ce12bc2568c2d18362d4c61d805b04322ec40b08bc4821b011408683291789043661180430e7e1e1440382c30e82353c022807500521fac0868bf105261a246238c3b084212ec08e83068087013c03a803304362f1401487e701020694134847b185a06bc5d88043089235aa134cc23021a426210dc329008b00cc6028def17e22f14022821b16a60aa475788e0808b00cc39f878517421bb45d88c430256011210dc025009e41f47738c2308f630b203ecbf100fa30fc12a8c050de230b423d8c230d123c3c61d407d84d230b437888ee806711a460d8033180a086c03e8c33171a120423d8b3318460144840873f1af2202437684cf1886311c61f82a111d111a6234821a80672fc403e8c33119a2fc4019832e84d311ec46e403386522f1403e8c3304d22ccc0278b8d0066086c3028b5308d211ec60d8c231c06384c3f6907c8c0b0ca45e28269166601f46198b8d0066086c25784691846306c0868e1316dd09a61348bf08653097c5f842598d12308a10dcbf1119230142f0807d18662fc44648c05119a30b412c8b33171a009c30288f717b6013c6ee83290e821cfc0b38d4f0f0a073410d823f06460da41e08421188d23de5f888c911df095460248dd8d0e308a466c629065d232603e88cd1865178612f8bc4865f09545ed4259985a2fc403e88c9186508f61728f0c80fb2fc446e8b8d047a01f412c8c2316de042c013804b04d6098c6028bc511ee0cbc03d87411a9e086c23a85e11c26306a12cc4af04d62d4c602802d04da2ccc47b826304b22f1203ec07d11bb09b4599407d985a08f45b78b8d00ea009c0da8263178a0964611909900fa11aa12ccb6f009612bc5a9908d0e82353c10c88dc80fb012c03e873f1af2378c12c8bda847b23bc0348bdb047a2422477c8ef12132f14481c26317e123be5c688ef17b623fe12c8bf091df23bc235c46b183523be019802f08fb11f4611402f97e209b4599802f020a04543f384bd16a61d0461f8d4f05ba33c410c8c3a847b2fc41368b330052019c0358bb118360f44477402f821a30cc5f8826d166609ac60288f70052013c040873f0f0a35e42358c1b1b9208f46b880ad005d23de0dc88ef88fe30b2017c2c3099e2d4c61f802f19e230ea086c10d16a612ec474c6891875043606a88e3166604343438fce91cf232461648e397e209a460286f1090230b2470c6ed188523762568c3a807718c402e803b0f0e1f4411f8f1b1a55235668f8d72919b1bc461648c984d21bc460248c58e161d145a988bb801a2e32458c3a90d6e389c37f48a1801200140cf487986023982433c5bf10cd06ae3dc87bb19361d9c63e81ab03c10d2e271834a90e705246054867831a36d20e1c5c1213905860e181608c2b18546cb43db87aa) (ReplayFast.packedGroup 6 0xca621a8431065114e62778d8a8a43127c03c451d906a07821b7c43508620dba257c7bb20d111b6834887a88d732943b381e10afa1c02233c0c500421154294432984d614e2164c65d08790abe2dd82c909e20ca415786cd08ce22cc183856308d622d2233c2c909e216ec366850b07a20d3c2af8587065210d42198307126623ac4a2888b07d616cc1d587e908190f462dd857b069d0b2627582c886eb065c36e8d1085930f441ba85870b0215ec2af8329086a10cc16481d7060e222c4a283ab1f62194c48288cf08ce11b220dc76718890dd6134832907a2106c157846b03ae101c763837511160eac7d88653120a233c23687bb095b1d9c65281e103c61c043818481826a11f605b84798d5219747bc446d9aa641a44758ccd12310dd671d86b5204639f44198f9910ea21a43e18d5320d20dd2235c8b31c76408c73e8833113e21943e19069114611a618a83b11d2d106e1579033116a09a420d44678f721cf42d9893284d3112413486a91e7e165432e90911ac9106e4598563060d10661d08cec87a30abc41f85bd0d9a214c18385710ac620ec483885886df09ac3f2853a86b31aa41b7870286530d64275838d085e10d42af85810b0e2494194888085930abc432855f0b0222cc16483939cb63cb21c6c5a71ba90b26217843505910ca635a83291e590de63e1851a86eb21bc666887a86e710d4219858f0ef607b21b7c65d1e7d0aa621a84330b6a15ac3c787e5055108e62d38238855f0abc1acc5bb069d0a0e39e8282869f169c69f4337813e073219ac43508661cf43dc88271dc20cc63778700865f1c6c71543299c6e1da2183c42f086a0ad635a82b51c750b061f687010dca103a157c55f0af616042c382c11122222c2da82ae858315ec2c082c10fba0c1c2da826a860f157c2178435128a0b2635a850c858316042bd82c10b6e16d449c42c18fca157c1548945055f10bc21a84330d6a38dc3d042a9886a10c40b5853a853f0f7c58f41ff832a07fa136c3a71da509ae21984350f1d09a62d487770e0204d4418876d103109662b78ccb0d7e20c42c587b71041095e1d083a3073a27c202bc2f31c4900de01b805684ab3cb42b7888c8017002c365400d80160032007c00b001d093e0058d88811b002c046423b801618f210dc00b2135086600590ac8423002c81c420f80164162106c00b20a9082e0058dcc83cb002c82241d180163a8a0c9c00b0325070600582c08347002c3494195801619ea0b1c00b1ead034e0058194818b002c69d407d8016031203cc00b0bf90086005802080af3c743088df680331c74634401389da0492005c0130032002c02b80131fdd015e0e0807910fe0dcc009820f0416015c6748ff3192101e600980790c1e0f8c1bc4079802617dc2f6820b118e19b433290b71f91002e0058079077a23ec00985ed0bf62db203cc0131e21002e0058013041a082c80783bd072e103c3dd8ca50c6900762b38fa280331a741f08418801701f4009801d00160fa459d8b4e8017004c34e807900160064463891307e2229c729816301a63f7203cc35906690076009801d161a202c009869d00f2212c28e83af07c900760098079001600741f681a3107a14741db83af10c6056c35c889c83470fac03c88890b8632d40b1886d0756004c34e83e5075e2f7a0b1c0130bee17b4005820b0032394c42180d30cda2d0a03ec07d00260f9c2f985ed0bf608445868f7516da058a03ec01307ce11e200ac1171045004e00a83050025016e64e8d528027016c49080150bee17cc00988a71ca61a04472867906021eb2009c07d0025066633280e88027079c02d89210bee17cc00980190d0223940818cb082c31384838410d89c2039c7f8407d85f6005202dc1c100fa070400a805b116e0fb420887b919360e3417d88f080b7043400a83ed00b622ac17b85af09c241cc44b410d88221eec3e087670f6e078c64180b7115641dc2d884df20d60434498412b8f6e320a086c4110f821edc7df8c83026a22ac6d3855f201103a62708ca680fb005438e846c80b70fac1f6889880af07044638f3b109501362d88fd68097139c839404587c630c200ac04d05e6015c025801503821c7200ac04b008a006447280151252007c45788a6802b012c02288e50bee17cc2f685fb00fa016c85588a7002a036442f405b80b62392042c7df0b4501f602588e50332016e33c892080af0134025804500ae07042fb85f312420bcc47286810cf2310202bc05909ce015c17988e5003e229c6b385f70be61a0202bc20b178e2c741068bdd0be617b42fd82110592068c67f829f1eea0abc5aa8163187a086419881d10efa0e5c1f48785082a08ec3df86290c5a3942026c04b008a002c00c80d3009a1c740e08f3b118d013602b81c10099015e2f685f70cda231c33280bf16b101362f685f70cda016403c8c3d16aa199419b88c68097012c1f083df083e106c2f685f70cda082c61e86650662230a025c3750bee17b40258b1905fe19b2025c1d70096199417f889680970be41fd8045009617ec2f685f703ce17cc00a80d916120dd2025c04b11e2139c2d8907305fe22fa025c71b06dd0116022804d1096106c025404d808a0e5c02683e907d60fb44248845107a208c2ad85c305ba0e145b1404d881a1f043db81c110b6320c426404584160114425804d20a2)) (q (ReplayFast.packedGroup 6 0x2642218c1f90862258421987730ece32940f081e31c7e1c043818135016e11e44ce44318e3620340fc426b83f20a4c42b826b135e0fb42208c7d03de26d40298c8301c20c343fb426b886226440fc83e105ea20443fb826b0b9910d602980df061910ce6af89b4861b1d9c1864431936a10be1f984e101ce3f92198c7b90fea209c20783310b950e063328d3109c226d20fcc98303f20ab44d741f9930607e44ce9023137216a466788310e7238fc4b08381137a16ec38d8f2e83f3333c33288311f921ce405b81e1026a0e044de8e9b12c23cb40fc89b88703333c41887b7190626d21bac0ff16e109ae2e58da909be09aa186c16503c2078c093802d1bfd09ae2af8269137108662db89b4814b170c65a89a71046156c1f483a102fa019c13580a5132203d410c90690f76329467689b9018a413405b83e9074233b467c870313721aa432e81f588aa3d12052c26b03ea061403381f3058603f47f58f9d014a41a43dc816507d20e843dd8ca519da33e43818ccb13721aa435986ab0cba26740ab8f79077a260c5e58b450cc209fc06087af061a20e2135c3a102fa17dc1358cf90d521adc0888ad4860f18ec6e8426b80ce05f42fb830704d641a43dd83a1194a0fa48268e3b19a633e466586a907020dd40888adc8703044456c43758cba02dc2c18780860f0e84823426b8b5e02442e585cd0abe137c2268ecc839f16a41088455103105962198431039e0594183855f0ace09ac33d856f12720dd406a842f09ae216426f80ef013e1124766437590460592135c3070abe05941c08375039e15cc203826b086210cc21a85af09aa135c2e680d5100235a43e1846d110113560e784e1086b073c183857302ca101c7638884885f073c2188433085d0e060e7830702ca101c2a143358c821472183c1cf086a10cc6f3816504d6073c2d7833512460c1c4998381122a41a41d083e90f761f046698cf9209a1d9c3db865d0d5202dc0f085cf026a137c7a28d5b08a6115424f84a10436189a217c4e309ad0e067678164866b180c0e7416582ca073c19a83810ace22d21c0c33502ca09ac45481cf07021a742b9906910ca219c451438182ca073c3e087b7190622b219ac165039e10d421986b91bcd09ae13581cf086a10cc19a8de70b5a16bc1c08f3312710e060e7843508660cd43658de6866b09ac0b281cf0abe0cd4799869d09ee22b42d78381026a383219ac33507f605940e788b50b8610bc38c866f09aa24e2217c335039e059445a867b07f6170c0fd842f086211942248c08866b159c0e7426b839e0cd42d7826b210d0cd619a81cf0ae6221219ac335039e10d42198de70b5e24cc73e8884866b073c21a84331bce141419a85cf0fee329438086a9039e16bc2d6860d12710cd60e785af0b5a137c377893882cb073c2be81cf0b6210d4219852b0b1e1e7c135876f10621fdc0f187010b9a02dc0b28335124a18b426f81cf199e139c46786f110a514ae2198435039e16c43cf88310c7a14ac35487008c7b073c2d88135070114ae2198435039e16c43cf88311caa073c2d88433086a163c3b781e3016e157c295826b0fee173426f8d5a866b073c2d883348c5b18f40e7456f839e15cc2b388908a873b1c31e451d9a66119426cc06b102d0e0621a84330a390dce2fb81fc86df161404f844909da125a194c1770b6a3bfa160c4010dae1c62157c30b073a398a0e7c2af039e24ac1608407065225343168ec7112639f44a4871d1ac6246c67c86a919ad0ca6157893f06de0b0615788b9127e16dc21984350e7a209c3dc82af039e24ac19a8ee1058218b4194894c855319e41f98e98839f0abc0e7894d06e6224c15488b9127e0dbe2d9856f06dd0dce15781cf129a0dcc1c0891a86e70abc0e7894d1f1622e421984350b6a1e3c3b9873d0eca0ed4157837310ba3ad47d388db0ec623ca1b9c3b5086a10cc39e882706de059c1b986cf0652157c04f81d286e70abc7008ccb121d0dbe21984350e7a209c1b9836f0dc61c021c0c6d3070222e42da817706e50e06157855b127e059c2d98373886a10c42198542839f0abc1c0894909b2224c433891b1e6622e41f88579086a10cc49f85b70e7a0dcc3b2882702ce07846658135121e0eec0e746f1813e0c0c09244d9855e1364354838119ae252226ccfa509b1181609f83a919c513661578381129216fc21884331c7e243c031885d0e02209c69186051172142c41188f3127e035433c84d909be1bbe2bb82688c0b0abc3808827086610d43024381855e10bc35a86ef11263cb472d83808ddf1ad4157842f086a1ddc8118e3b026a243c41683bb00c60ac442e850d0abe1f822cac4f7089238342478155029e118c01082110942359226ac4e109a9130622484ed0b2a130231ec5730c79135664187d709a91b3635b8cf88d9716c435cc5af11591a762b688b28cf7159c33d46938b5a012a301c5ad0c0519ee2b6894487330e6467c463d8ada222a31ac6a9112918b6157839707420e9c1d5891b121e3ee4449462781a618462bb8d108c1f3ebc418438f880e1b741c7460d99ae24ca302c73d0b6e24fa301c5af1271135621884330b5e13522bec5b10af917f627085c68bf7208c2fbc0ef01d600822f9c1c10ab517b61d3900a8bc303bc762457d886a10cc6f3457191b2332a2b7c1670ab514ee2c184ef0bb5) (ReplayFast.packedGroup 6 0x19743b381e1026a078c05c80b70f7e1cdc3aa87b90f2e0fac44786730cf213941678691022618a40278f7913ee1cbc2f1416582ca176405285df0c3a28941f684110f72326c7b38a8c8bbf01340b285d9014a177c30ecc891e49177e1d584150f76329471d8a910b7a36aa0b2c04d0bb218742ef816507da1f34404416582ca10422efc28703ae177c1f48825008a02ac73e87cd15b1209673e87cd15d9177e0eb828705e6209402284110f761d9c3e685de904b0eac20887bb081220441f18cea8de30fb4378480b87c60bcc408461d9016029430e8f3b14d5187640585d9009a02946a987bb0ece1f3430e480b8bb2013441287cd101520961f58d5302cb334462987bb0cba1aa43b381e303c202dc09a87cd1ef2177a0b1c1631b6d00ce0b280328fe705943f9472382ca1c8a2f1c1650bc51cbe0b2872e9033059441c472782ca1c9a001c16500051c7e0b2871e8f6305943d8480582ca2012401c16510051cae0b2872a901b114429647e587da0fac51945d98bb2013450485a7085a1c6c6ea866f09be32ec6c689dc8bb317643f2480b9cfa2aea30eceb51e5a2a422ecc04d0c3a17621c6c4eb071918761fb871b1c6a02947d88f3b1c6229da2efce3f1e5a2b622ecc04d0bbe03fc2d380a50b7610b438d8ddb0c763c246e0865709d618742ec8c79101211fc3208b7b16f21a245bb48099cfa296a2efc5a70b7a1c6c27585de900f0fc40b4814120b51f960268e7d15f21f36275858104d1190606c80db156d0196246864100c91d3e33c8d9a809b013402c80a48c070fa4554404d8c0601340eb80a50e9e282479d89dd0b86101c2ad892d0fca27ac3e68a0f13ee1fb664087eb8fee20047fc8f488fcb139c3f484308e9f180c052804d03ae170c203855b104624b406a874f09ce1f943f687cd01561fac56a47ed89ce1bf43f5cc810fee1fec40087670eaa1f0c0898415036607823f2caf51e76320454387f70ece38fc56787cd9c4633340cf478987d6404a301c0a50c0602943e687890fca1fa62d78a0e8f1302943f483e105ea1e2440887f719011fa605284e70dfa16bc640804b0fee3f043b38d3104aa417c0f181e10cba2a4435487e7816e0c3a3f2c4e71e76173483789dc8fbf2a447608afe8f9b1d3c3e689ea8fbb183c71d47cd814a139c50785af1906037433c8d3108661fd43fb865d1426348c3b384db03c61eb624c87ab816e0dfa3a7c74f014a1e242d784e3190209543fa87f71a461d9c6528e3f03c61c0c1c0867915b202dc32e80dd0f430dfc3cfc49909b51d3e052878919021fdc3b38ca503c63cb40f087010e0602dc09a86a90cba1d3c1518aba8e9f029464087f7194a1c04381865d0d521d9c0f0813503c602dc7bc874e8f13029427390631cfa1fdc57f87878ece32940f181e10e021c0c3c0c0b70efb04d4354865d05451d3e05286fd0b5e138c1a580dd19021fd433c8d311a46197426d84990e9d1bf679d8a8c8de71bcc34186fc8ef715cc1d4801a8edb3df4656474f814a2a3464087f70ece078c79680b706fe2a423a3cca519962b523a2c2f50adf0ee46c1404d814a15bc0268a1715fa297c0318add07da3d7c2d0c7b919363d9c581404d8ade02943a285b1009a0fb483c40bf873e3dc2026c0a50ade01343a285b1141202fc54384e70b9a1fd43fb8c9b0ece35845718d310cba38fc0f18f2d159e02dc57c8ccd0b420dfa05fc5b1017d1d1652886e313991cc62d78a568de30fa4524435986b21c02371c4e71ffd013637180a5009a1b2a377cc8115e90136836804d156d1b8e0528a511466354c3e087b71902295a365c01f15610426084908e817f02fc7618ebf211e157c81f863d89be09a22b7c56f0c791ae60318add0d6e2a5433282f9202118f60528603942e018c7d88adc8adf0294301863d0b6215bc1f082f509ce18d42e6456f8b6215bc17c85b10096139c2e687f50fee326c3b38d611c7e29fc6fd8a768d3b0d242c48be68c7b029430189cd09ce418c85087f719e628fa31ac8110fed180e052863d0c0616c400f84e70b9a1fd43fb8c9b0ece32946b081e11c7e1c0455481350c6a2a7a31ecf3b144a0f8417f863c8cf70c54726463d939a0fec2118fb1077228fa316c24305c203544a0460d8b62007c0258a6a8c07007c4f5458f9692139c61c457d8ae63b8a2b7c04b13b9150e0258a248a57344c61b438199962a7a0fccd39189d02960fc8973070226bc0528961080e075c295856f130514ae0fc8973070214ac4d7435f87c6087c18a835e89ab16246174381870210b433785431306169c26a8dd48a8738f41c0c381137a16bc4da438183f225cc0eb8381135e150c4c18407014a25842b7c56f13220eac7d8899d199a33044d3830920d20fa43dc87bb19a641343d787670cbe02a414281e10e9e00b4061456f87d6354c8098cd118a61eec4ce865d0d521d9c0f081e3026a02dc7bc454383f225cc295c0a512c214761d590b887030e044de8e3d070226f44c185a709af10b46ea866f09ab137c65d446d87561492219ce3b1a3636a2218c3eb17a10e061c08983136a10c464184e1133a1fdc6988767194a19740f081e30e0204d405b86a91ef110c64da826b9a26320a10cc4e120e507e610c826b137a10c44d789b507da11040fc83ed0526215c0f781ed01c203941868fbc886307e438d84311c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c3e18fe7109a208c06a84568dfb0e644cd86fd12d215b46d346fd8732266c2ac85af0b82095c2bf81871b521fd44008d230f8641a44ca882301aa16bc22bc4e108ad15664d989991fce1d9c3dd881f0dfa3f6a1ccc39910ba15644318a4d0b62217c3b387f7110d15662ac886509ce0e642ac8e8f120e281242ec55907322174432cd13190121765798fe70ece1fdc40482a58b961aec2c582a48ab321641cc8acd07322b2c271885a8733139c1cc88650ab22174431cc8110c61fda42ec1091d1e27244338a4520d2218c3dd45598212217464087f710021d9c3e181e11fce38fc834813513961564523485d90ba2952432c109147632043fb88010ece1f0c0f09069026a28dc7198a3d1e5a270c2acc57f076e3c2a1ccc39919021fdc3b3885f0ab11fb609a8e328ab30e643f6839919021fdc3b381e103c620043e187fb0eaa1fd469185af0b82208c06a90690ab206942bf818708ae02f405c88f5158a04ec37781128ab33b3c5628f2d13dd115e36e86ad08ae156242ecfe70ada22321ccc5c510ba21641cc48638ece217e7b98e328733194481186b707322b9a42ec85b10b22b4a42dce3b0ada183a42cccd71fea38ca22bc66f08ae1372423cc81108e173206cc0d91559215e2a6855a84af057c4228ecf0782095c5c0485388a2124a425c9ad1336212c4b8484d935a41a44d2429983b20a62287c50f01920082422cf1312be04fc4cd483990a621142e587f50fee200464d8ca50f8620e442683a11dc1214e2d885af12dd21364c58d5f1355020e143808290970fb47ed48498dc2300a422c9a3134226244b580e71d7120fe7bb895a8bd30eac7b643218bca17a42f383211aed095e4228257107d211e2d8856d14a9211612b83ab074e27ba421c5af086520fe4fd83a9158120f635b86b5159920ee2b689a4907338ec4b848378ada25c2412c56d0ae6257a0a1c95d1332050c4d946698cd619a403c450f904a0082205c2870815123684f85ce88c31ad4287425988c2193424641ff880607fa0a1c14304b120d676a865a888f114c22348259b0a204a405c3bd05e6087c0458eac901315b457947df8ae615b450643d587aa24b46c241fd8b82100c0fe81fb032206523eec56d149d1f662bf8fd08f5713844b747a19b0a0f7235fc58b0d7d1d860d180ae86d70d241b58a168e8f0e9c75a8e630ece0f0c758473187561cbe5ec8f2c8dfb0f0c73144d586921352378c56d152109ce1d582728ddf0404391417b82f61b2e3b080028d7319e46cf46a18d4204c4281469f8bd23792339c65d0b2502661f082ff03b9013e04c85db009d160e2c1880c8bb716ec2d0c587069d0e062c185da83a3333c3328e8681330744204809886671adc35a8ad883a3029404c833303a2297c1f685a108210cce0e88099014a0ccc33983ed0ddd0cce0e88099014a013c273838120ee1bc452b8c810fee20043b38ca50f8607843808415026a1aa41998a3f07c642a20e8c1d10e3a3f32339c10920a628921c0c0a509ce3344629841117a2197435487bb0f8216bc3b387b71ffa3efc0f1855f026a142405b838083a3074404c80a5157e0fac031901515b918a622684c283a30264052869f03a21462301c3eb0c0507460e88099014a19cc1f5862883a30f8c0eb804f080e170c2ad882302fa1c746db8d6718fe18ec0e883bd043e1db40a9905c8d3f1f9420887b919361f043db8c8114ae2d2455b467399ee2a7a314c41120f21eec2d7874687031f6457f416582ca0c8204cc3810c52013c05286730d72018c56e86b707ee0f8414382f51996408c3bb8831160a04d439c81e3016e215415b8b0d0cd6026434f8f5a8ce719cc36546ef9e762892365c0a50dfa320476087f7194a332c8508a768cf716c439845eb85ea17aa339c3e11a1a013a320c72b0f6118a61c08afd014a1c743148afd014a139c3208a510b6217343fb8ca51996202c56746418c822b3c66588310f6e1bba320c28707c6100c0eb8f7d1ace36dc6188f468a47320469e85228c532a1c025861d8b5e2bd2306c58504d1177e3b38c988bb320b41858e928703013c2ec85df014a0e0479d8a95014a018c56e86b714be2afc06c8ccb104e20b441887a50e72078c05b905707c22afc578883706160e7413e83390426150e17f82b6870302941c0860d0e62150a1c0c1a5014a0f841c080a509ce187464280b71466295c2d78c810cf203a421987f50cba296c69187a0870318a41da84e70b62007c2e687f7194a19ec1c0462989ce16c400f84330b9a23b455487f707e2174c3b38ca51fca05cc0b78ccb0fe518763208a3301ba295a2f1cdbb1d69177e05283f90bbe018c55f8add0b86208c5818f651f3a139433c80b32046329c582865d06fd177e1fc804f0b86208c7b28f9d0166177c1f081dd07f2208c2e18f651f3a02cc17f85df814a1bf42d78c810fee329438184330cba0dfc3ef45d9814a2bf455886cb09ce294438e8db71ace19bc653865d0bb22bd478480dd0cae1eac64245d995f240043ee41658be217d4488404f82ca1764052804f0bbe27341f684110f72326c7b38a0e8bbf177c79d89dc8bbf075c2ef83e91402333467b89f68bbf10446688c530f761974354876703c6078405b8135202a3de44fb404f814a27ac6a987bb0ece013c75a89dc809f283c06e8d530f76329438086a90e06) (q (ReplayFast.packedGroup 6 0x15f614481028adf16bc2e4455d89ce3bda2a2c4e70c1e333a294c0bb103113fe2b9856d13b508b636181590459134e1828c948983401c61741a983523eaa194c3f1065112fe2d484c086ab139c83842df86aa0b7a25ac3e31cd512ce0aa8582843316bc10c429f87ea0a7a258c03b009d015e1438056894b0ff483244a385ea360a244c3ed1dfd11b62b9846c88e7039c2be42cd859a134c165446f8b5e28ba213c75d0005105e2d785b114990d961b2865d1e6d0e461a58a8486830504566432181a607ea16dc6b70d6a27d20c8c07d19d101ce1d089e2807700ec0c880731c6909462df86ad0dba0b6a039c03b03223c5c039415b8aee36ca0a1c1970dba1842039c14300e600ec0c882f5050e0f843b18251124e0d440ad414380e600ec0c885a903ae13dc17a828707c217542508321124e189a039c03b03220bd42b780730076064441282f507c2050c2d786350b95082e652820a85df16c4219426b87ea109a105ce550bbd076635187a0832300ec6c681d90076064417f83e10415064601d81d9082e03fc01d83b9077e17040fd8191038a09aa111c2ff07c2409a105c42307f203fa0ecc03b05fe0f8481382230136023c28781d9014600ec17f83e10b7e0fec2118c9504ca0d0436485770a22082c5f38be50ae6167a111c22300760bfc1f085bf07f61fbc2118d2d192a0044002826b8682056c364422380760bfc1f083fb084600ec17f8b0d07720efc2df83410d9213dc2d48835044609d432686150d023122111c3b90446187c13582ee868301cc66b884502be1f3c5c542ef9b9e3122128c3e105ea0a1c49387c507ee1c941a084730c7e094481782ef00f10dc62d484530a51056e66b8e3306a6056a18fc44d092101ce01d80731b190bbe1458f60854f3c24177422b850e249c14387c5048a068c817850e80e700ec0398f17007601cc1b8803b00e60bd458683e105ea0fdc3b18391050e08ac795833f1efa19ac3b082b684570f8404182f507ee0e442df828704561f14493826b1892068c18f8473054e15742ab806b08de11dc6c38f8088e70d04122850e87230a1c49381fc86431f1413542db85ca0e42153c0671a8509be35a8a3c84b335bc700420b8946129415d41138b7e1ab2039c03b07c20bfc0398e6881a34174674407384b215dc12c85e70076121c20b82ff041603fc25f84b50b7e0bfc2e28487097e129406884b3090a105c1dc83b307c20a6428780730d92132413582230c4501ce14c846f090e2c342a285a3064201cc31f811284170f842e085f9125a07ec0c88f9d038a361410584b10579096601d841707720efc24484f71c1a096407f81c50b8236940fd425980760bfc1df848904b213dc70683b30bf209bc04784731a821bea137c4f71c1a16a422484bf094a03442cb85d484b3122427b803b082e0ecc1df82ff07c2186c07f8d6d0ed6023c04d826f19ae1124706850f1c1e09642cb8fc70d020b6c15384e718ad122624480ff0912179c01d841707720ecc17f83e103ae17047b28f9d051202cc11582bd0962168a244c5e709be00ec1dc83bf05fe17e4352808f0136122423982650a1e13fc2df85530d92189413546a597ce12fc7fb80b70b6217343fb876703c5186e17f83e10b82186a2f3c03b05fe179a30dc5f903f6064430d809b04ca0f5406980ad056d186e17f8b148bcf139c5f2435b8b7e1fbc693877084170fe42e081d703f6082c059854485b707643c142bf843e332467442b9857a186c15b42579aba19a2115c6a507b9044e27e86a51f8e01e2064ce8d0e0900ee1ad803b0456044c01d80c9045726b442189aa81930aac01d80c909ce08ac2f38c2e8457202464087f70ff6329439b856d155e19e438086eb0d21032607f80c916e107fe2e0818703fd062e4108d1d1e59036607f8b650193032406c8a4c8193036c06e8a2c80770aac01d8e9100760aac12b8b1d1f360a1c1f182930bfe08ac33582b903160afc0648bc7163a0c8c29982db05b23e7c5ee8463183a34ac65987d083170f8c66d403b831600ec15585770abe358c41c85e790ae36da0c5c5e7120e062a32dc1571c65062e07f82570bce06041de8c7b0146054c0e9818b0a1d179e01d825705260aac61788250ada112410f8c151bea2f1a135c70704d5111e361844688af13dc2a9806f1b6500ee01d835b89ee141412b83230526171438e8cd70892305410e85771c1a0d6c5e3439981463b6201dc03b0227171412b84e70e3a1e34612403b821200ec12b81131aa6104451883e90e6228ac23489c0822700ec3e087b709ce211c2e7403b822632043fb876703c602dc22b82570b8a0a1c0eb83e31046020c07b80f500760e6222bc11319021fdc3b381e1026a078c05b82570b8a179a089c5c50226115c12b41139d9e044c40087c3082215661f483eb1549044e76781130ab23ff2089c82301aa095c3dd87bf0ece1d540f081350cb6061c2738ffd0226157c03a8ed68cb71f7c7fe45e7880e075c38e8db71ace1b647848ddf0b22179c6d88f788ab310441f483eb0ada2a9a22bc403050e075c1f188230106388c07b80f5032a00ec068839994b20ada135c65b0435095e1cc8257132e09ac4d5425790b20e6437e825708ae1fdc40087670f863f9c42544578732320c2ac4257873215642d786fd0b82095c2bf818719061fd43fb88011a46) (ReplayFast.packedGroup 6 0x1ce0e784070b8210240eb85c50e3a359c6db81c3054e1b3c3f48e7d0ada1ad40398e288fd3198455a470584322742330c21914d118a62e58f270b5e2ada2c8c4ed0abe09a2294cefd13cd06ae00e81ab059b171420487708357101c20481d70b8a1c746b38db70c7606ac1f185910387033c6db8d670c761b54334843c835710242e2871d07d606ac6b18629179e2f4426f82cc835710242e2871d1b6e359c31d8dd10812171438e8d670b86101c1f581d7054e070c27681aa8387070c6768534859b157c1348348838710241d5875c8357073c1f585af08da2f3c2af856d0386276c4ff81ab04fe0e843cb8fbf17a2314c66887af209a00b416686070d5619840948528896b3b2c1d881850bc212d2153c511093e0a9a314c5ad0b5e414c546462789da09a229ad0531515115e27680ef0bee0844314438fa0a6276a10dc5ad0fd105460c78150839f0ebc1c741c38b86075c28884a1093e13dc223821b0c4e115c0e18159039d0e9618082be803b007429a89870b861c144f08907196a0e92382c535003a186e38285af153514d600e853510fe00ec02785671e4e1fdc400861b0f8641a44c4487f8a6a0074437c977043226322acc4e7190d14d600e85350962159c2d685cb095b12b43fb45358a6a156453384e319021fdc42d8a69194a1c043548f8c8ab33b0475a8c8b0ece15643fb846910dd14d643f8a670a6a274243fcec10ca60eac4f34875896225e21c1c6d32059007600e8875133216bc219899b133216bc1f58c5319a22f3c5e886a90cba0e0a43ac87510f720043e18d5290eb00741f58e77009e32046298f850d52335c569486f9cee013a436c4e10cf21b4c6f4481989c210c23ccc567009d14d62718ffe803b14d41f5801d07d6104462987c10f6e3e143558e77009e1e640c3881708d203541f584110f761d9c3dc8c5319a2181c7df81e3005a0e644c089a504fe198405d8e9d0f5e04a440c47999cee013c2e081d7080e208c7b280b30a2220946dc89b28a6b0fac29a801d803a12c229ac53507d610443dd87c10ece1edc6408f850f32217675a8a8a8f330fac20887c10f6e39dc0278399830e15e41cc45358a6a1c4e2b784b08d471a8c2ad456f8b5a0fac2b38bce8a6b0fac2088c8d0f761ef43e087670aa21edc0f18c810ab6059c4ec8fff0ae60eac7c444c394c2086454d4467a0a629ca1d2c04f15362a5c2718c168707157c26f8f3e8657138c2b7432787f2075c1c18385083a0f740588c8e852f0fcc14b42e987e63962132c3db05d104662d48466822b0c1408a41179b821794687411586020c9c1328a890656035407980eb0232045c08a855b15ee2acc33c8665199e0e9441783ef0e6e2b9434581930c8e113426184910a6a3ca2195c823064f0c0417d826514a62acc1f98a8915a2199413f832b064d0e964148af6864f1e641d28af6864b11241938d6484cb0c041328e53064a29e41328aa107d6208c56b84bf81aa20a221ac3ed1aa61ee43dd8c9b03de10d40f6426585f60c9413243a581ce1ae2193c49f09861c4c25f432586020c9419382fb074a340453643a5874a21741f58d5318de1eea42ecd071f1627b2193d0b910b90c9618082fb10d90a5e13f8665064e0c9414b8e1490db166420887b9193621b45369019144d21b62cc8cbe90d319747d6479181c2014c18643278f220c9c6a8829a8a43130c6ad84530a41219608c882290c730a459781b5170d217e0338d571e31217667b8a88800f001c7814089812a0224010426595ae2a84568805b1481046e1328f190235215e08a8822909b22846d2484b813e072a311c3031bd5053e340862282670c6c0a78132908f0a641084839813e16140ea483589da40aa410c09d196d047604e811c903f0c14813481d814213b408f480982d20e8c5b540bf87d202fa3d3c8730f4e3e823e2cca9044a11fc80e42c19b9e0b020bdc13b02f51e862da85b716051e3605b876a86333aac144842685db0f5c18c82ec896b03ac04e8427039506460fb8770829b0ef40c8814d096907de0fb80f302fa060c03e876a8f07027418087828ee31c743b84783876e090c76d8d090c9e083a3b8c5c3080e3ed20c8c2f7050e0642209c14908251dae04e82fb02351aee1d3881c884f05340a9802088271aec20942d782ce0b5a0c8c80b03210346180821f077a0342194c3a106510826213814a840f081c10487ae88c313d4230428389ea0a0a114c22900411d8e2d98ea88d970e9c4f943218b820c8215fc21f19d20afc7fa905c82f31b2c0bc476185f638923afca07029227c23aec9fd07422812039c07313c91d5e1d78e4c8e63049c3f947258da6006a22cc45908b6190230dc315043e0f8c30d47058ae60eac59246fd8eca1f8c66e45918eda0f5c2c846fb82da05ac52146eb875e1d7a361c3eb08d91ab62d6846c8d4b170c2038f6a8d473d94335c289008a3972312c3fb05f218b468a44d58b8a1352311cd17191d186e65287671f1d160e2008582836f0a340db461187ae0f3c1b0460f81aa1d5a2fcc3f3214906ae3dc8410835316c41f681ab0b9614940d490168bcf3bd461b45dfa08e320a1cfc3e9073e3d622eac0a1024906de1fe8b1e836303b40788020835706dc0d58ee10eca06c466c41b783c206ac0db8ee0889f113c29641998cf206622cbc3ef1051160e1f083031cd9))) (q (q (ReplayFast.packedGroup 6 0x10cc14e8a68829f15644c486d3060e0a744c74073931601cc53284b10b5a39dc21987f7155e1d9c652815703c61c0423e870280e73b04556402580020074012807313c22a6454d84e10b5e15cc83187f70ece32946678e7d1a62417c0f181e114c22a7432e86a9016e04d418181d91be20ecc0804073926a27942e2871d1cfa2abc0eb84070b86359c1538512804b0004012898709ce278483187f70ece329471d87030e0207840f1878115390096000802512aa139c42d8f3b13d2274401d84b100e616b47218d3120be1fdc026c65d0d521d9c0f187e703c100962e28025009a053c0d0c4ad1dc9053e2e2804d029e25dc77a8e76829f171402685690b5a3b945cf8ec30fee1e1c5344025807615cc43784e70b9e1fdc3b38eb504aa21645344001804a00042ad882302ce03547c58907034200740a782218ab605f441180eb038202440b2c5c3080e24b410884ed1da1053e5678ac1159616b42b3886c804b0094000816507c2207c0d080250002059418181d90b8a053c34e41d9819e0c0c41180eb080e076419041658002208c07580d50ab606841108165053e16a40a78193019a115418885af09c20a2c698849916210c465398ad5059f333c68d8ee4829f16a42ad85c3080e213440a8101093e053c2f88fc4853f05942e2815f0b1210ec53a819915a508860008025104603ac2038221064105960b289f2851716bc33c84e119061f5c26d4221819a0c140ecc093002505960cc89d28203170c20385a9068a2052012c001034200742e289f1004a2b2c64187f702020c042e181d70e3a39f41698f631ace36dc56682210cae3a042d485a30bc213ec2fb850e8203170c20381d70e3a39f46b382a7159900060d0801d00020a2c0808099132d0406145800103420074258810107c23e2c2ad817d080e170c496882303ae1a940e283dd03b20592080c1a511f22b2c040c5ad09ce17343fd8737025a159c3aa87f51a461edc06e86790716186c348868f09b602e405e810101021bbc300858d09361d0440286ab0da20c4434c4237846e0b3a145c1a1051617244bc428b8002068400e828b1e663e2c411855b009e03540b385ad09ce321c2e68a7314de1fd433c85670da61962145ca7109ce3eec643402594e20664565400183420a2c0008957096216b4772818b0fee1e1c4cd400185160684258838313e616b427385cd0ff61cdc09685670eaa1fd469188710cf2186c1c5829f0d22009408080010172163424d864b0e461d0440286ab0da20c443d94383851606842588ee50fee32943b387f51a46139c25885ad1cfa07840f187030e0204d409e8137016e02e432e86070d521aac1518ad31202037432f84590cf21372145c1a105160d2e4bc821913310a2e0d0834b03421714145804d0b5a15a40c58ee51d86139c53a87f51a6229cc2d48d230cba19e41c1829f016e11246d0428b9cfa216414546619d822b2a1a5c9d3069627ca314c0b7054517260cc8998851729d4569834b133506860d085c905150cd619a882b191d17261de84b5080e208c7f5855b01d607042e1892d084e02440ea8e4110ae1f121c8c8230b86101c7b480b118fe323a145c407072240141c881a1120e0a2a1c8c1a1120e013c2ad81671f160a742b385ad07221fa436986ad0b8e138418389b2872316b427385c90ff61cdc1c886790cd61a44370905e8723216c33041c387222bca0d0c407003a068426981c2860f346471d41c3860e070c145c3e30b8a1c74145443d819e10f20e1c40709a6070a183c307080e134c3148a04860f101c26986730ab6208c2e2871d1ace0c1c08b86e9831e115a0e1c5c50e3a070a183c5c3080e075c6b38db7054e0c1a339c6730b5e06640c58a848d4716a43b38ca503c2078c3808703026a02dc354865d098a0d162ce83448ce739f4579463b8b5a0d242e585119c9a1fda20dc4e71a62173432e87f70836164a27fc1e30e0602dc33943c989ce216a0d0c63b0b86101c0eb81a100761a8a1a2c5a9089214ba14fc4e301ba136a0d0c3df0b86101c0eb88230ab61a947b280fb038a0a7c1ee80b31fd63974288815d034222041ef840703ae1a941ee8309053e206413f882301aa1fa41f7885d0cf20f220d0c1a10b3e21fa0d0c82301aa156c273855d09fe12342e780750ff61cdc1dc81a10a9a323c017866f0d22191c13b86e9068a2122440c9530332257243fc85b141a0d2c4ed47ad8f5a136a42ece7d1365206673e89808cd71fd43fb87e30ece3c84335885c8fd325ec0cc89a28d5b1fd43fb87e3194a3c8466789808cd7138c32c46619d862a2a32cc0dd1efd18ee2e1840703ae17142ad8f650cb21462145c40703ae359c6db8f090c760a2c3b64659807619aa314c19913ad186e27180dd213e0caa1c1c4e301ba3aea166ce3b13fd007600e82cd0706241c7c58a9f152e2a6c2d6852989c20fa45e84383803a0b3430d89e0859b10242e28771003a01141f582cd13e61ab456a42cd803a01141f589f305662b4c3f68fbe83570e841c140458b5e206200ec01d03560b3402245218b8a1dc2039c5730ace27aa022c0730812075c2e2871d1ace36dc31d85130692373c78486290dbe19643fb8767194a078429480451c761982289cd671b6e18ec2e181d70b5216446e78f091b8218a432b8ed50fee1d9c0f180b70a42131c432851318bd) (ReplayFast.packedGroup 6 0x10845d141a1804a0384000824b034215bc4e3842f1409092e01285ad01c20004125843d07d610443dc87bb193632940b78f5303da0fac20887c10f6e15843dd8767058e087221ec5ad0a6617144e3887d13ae007c10490730abe18f42b2424b8bf23b943fb8801194a1f0c6a98ccf143d00960708001004a10f412584b1060636bc23e842f0962041426d89370411092e00080e1004a10f423e84c3085e2a341dd83df0495130e00080e1004a10f423e84c309b60caa125c27f07e6333c413882f10621ebc3ca873906123f0c12581e089b7013c2e2855f0c4e0daa261c42f151911f6027847d144a033c1d2804e88fb066452b443d804a252c21e847d01c2196c177801f085e26ca23ec43d004a252c23e432b8b620caa23ec0e10076007c217895d0bce25fa21ec02501c2000421e894b08f90a9e2bf82a709da027c0098123095b00340e9449b970a1fda23ec47d0076196c41b82039e76080a1e4c3c9144511f601d865b08fa25bc2a28a2088fb16bc0cc8433144511be05b81d0887b0094000894b08790e961dc83a488db08644e4443d807610f44df8e7d10b2288a21ecf3b12a239f442c8970887715b4545438b8b623b8c80b85cb068b347410e43319abe2bca183c43313590b5e834846914890a2e2b68980841710cc57942038ada288a0bdc417086505be66789be824f209c4188c9b0e7207b416b81e081bf105c025402581c200940b7817b04160fcc2d881051b4e10443dc87bb19361d9c3c981ef18fa037c07181a91f7e078c093802d0ada052c3ac875b0e3e1d341018fc30185082e2178af484130fcc2d890171dc6172c02980df0fee3294104417b81c205bc012820b07e616c40868da703523efc20887b90f76326c3b381ef18fa078c06f80e3024e00b43dd855f0ada05ec27b85a91709082e070820b085e15b442c8af2841703841f985b1020a05cc80b8ee30b96014c06f87f7194a247c104cccf061905ee497820882e7357c2708ebc82df0004070816f14a2011452b416f80020384012817307d6314c7c286a919ae05ba0b9c417149a055c0cc8d31143e197421e416f808a29520abc4e114990096027803b0049053e27387aa81c300040688a290b62237c0ab814f020a05cc14980e107c2188c54b8433153a216454f8567028d03860688001145216c446f8157034a2a641f683310866326c63e81ef00a605bc54f8e7702e203843fb416f80a62a7446f81a510ce2a5c834816f0f7603863b387f280670fb42d8856d1b5200cc75c8525202e1fdc07280e107421d9c0bd81e282e70344261414f81a2000451485b102ae261c0b98a610962159c0a787f70ece3294273905f03c238ec35481351eb62a720b9c0d1000228a42d88433153a3b0c75f855f0c79004e04f8012828f0fc42d885cb202e3b8c3fb81730ece04ee18680a703c500ce1f685b10fea1fdc64d876718fa07bc0f081e3028e04ec01940d181a2252c0ab80d1051612c473b87f707760f7c105428b8002055c068828b0b620eec1ef81a5060e14141a288bd12ee139c2e687f50fee326c3b38e4d062a298c1f885d3043a07ba1a2c21900962632195cef50b950c1e1838a69079225da183c4330096263a145c28b060e28641818dae854f15fc3f0428b92ce0eec1ef8f3b143212c473b87f704170bfc105421d80a61cc40f040d18002055c195821d01a2157c2b68627054e2ad2068c1050b62172c3fb876701a216c42e587f7194a333c3b3828b117a3ae482481e300a6029c186432b843a1714195856709621462195c5b10b961fd464d832b09623d0c01d87f7068a0ec42834345868a2a8a195c5b11b4e0a2a10eca2d043a0cac2b3885914650cae1838a1907c60cac515831508d20ec45198e4d209d0cae1d083e906550876518821d10b50e0e21381d4868b0d14027417b83c200b40bd434582120ca44c440d183c2078c09a80b701a10a9e270856d20ee2aba14fc569053d055e0ab89e1000228a42f382a714c10c860708320854f055c4f0834507c2000451482a720522a5a1a2c15713c2000451481a915310a7e14f8fd2865711bc292428b8e66333c532415780020a2c0ab4321826e04f438f8dfc8517252c1454307843228ba14fcd3d06550a2e80183df051616c41838573186e41843fb829f062a0c461d68e4c860f255402589d0854f15cc830429f8bce298a145c9c112ce157450c41578002055c2e2871d020a0a2c14980cf053e0a9c5aa8307138221ac2d883ed088231f40f78053014e0c343fb85910b950c1e0d483ab180e11bc23683e9075e28aa153c2a713820bbc4f442a7835228c41d58cbd086633b45158d630b5a1f9214fc28b07c628b44f28573186e41843fb8aa3062a1d5a145c28b145a27942f38a6485170a2c1f681a920a62742145c9c10a3a286210ec4e1145d055e012803b0b8a087c38e84d5178e141401b8449182901ce60a821d043e2f1a012c5c50a3100767fb882501b61f7a000c02500e6156c41180eb03820074000815715323ccc54f8f8b152e1b4c0b380d50ace2a6c2d784e10b8e1fd43fb87f90fc63dfc65287351cf61bcc54e86a902aa16144064157926a1482039c001003a00940398a9901320074000802500e62a647998a9f130e298475a87670fee053e2b3832b153501ce0398f33009e3e2c04c855b02ce208c06a85ad029e)) (q (ReplayFast.packedGroup 6 0x1e9a0cace53000100de05a803681a3139c270897e80c30c8c03080251cee1fdc65287010d5200747c6832300c200942d68533000203440f787531e4e20043e18d53032a252c0e441ef8646018401285670646018406883f3039200942d6801d1dc63c9c80b80e70fee20040b387670f8607846a9813504160eec42541c98646018401285ad0a6600040e4875303de3b0c219897083df0c8c0308001048d07261918061004a16b429980d1003a0fcc0e48315076207bc10187991e4e405c3fb880102ce1d9c3e181e11aa604d418383df04b1080e2f18fa683df14cc0888f271faa1fdc750898083930fcc29981b70f323c9c80b87f702ee329471d89a4836f159c7ea417b8ece04ee64d81ef040e0872076c2fb077a0c54121817f0312390401080ed051a1d82030c01d053a018206fca1f01be25b2088c5670de101ce2bf901a80c301840888073144601840b740978cea1372039c111012e01cc02983ed0b620c8c00e81a508760bbc4658441190631f41a281ee80a70fb42d885cb1d72405c3fb80530ece0b1c09d40738222025c00e817b05163a14039417b8b62044404b801d0b961fdc3b38ca503c21c0409a86a902f63a140db417b908225f40a3889512f5044600e8061012e04441078e8502f6072400e8e3b086620cc2d6867b0b5e1f0c16b4111865604440308202841f08644b742038ada072610c8a548223025c08841c7843226aa093c21915e5044600e81110f323a1415690008223007423481111d0a083c1f882190b62082c2b68534822316c42af801d1076028c1f883bd024e333a04bc1110392041400e82030ace089402783f7038e025a101c2270393018410181118a8a04420e3c243086d0446191801d038e04442d885cb0fea326c3fb8ca507be0ef40d281c907e2092e2d885cb0fee10cc163838a839316c431281c8848f288c0b7c16f0865071e08885b10b961fdc4008ca50f86146c0e342278b62012a112c10900e507fe10c89b2812f07fc1f88097087507fe2b68a7c839338ec53e41c79d8606de71d8a84832b10cc527411180c215141e440f994f6148c541409789c6036c7f2408b862a0624213808383b606da030c823003a04440308097011501860888061003a03d421385c52142199c0e385c3080603e434680971ef607040ca80831b3a348436f83630c2209847ec41c7838e156a088c01d077a0074088882301ea03dc1c14111803a3e2c2e290a10cce170c201801d0392208c0ff820d02221a6c36f8c59048d07fe1cc808b044a044469090a31a923cf20c0c26304a60baa045c18103fd020e7d981c10042022c76c40738ada2a12018c4051c460f8c17b8031161a020a00ec32303421714166871d003a101471183e305262c74041803100761354224850500e500c61f1828705ee033c05a824b057a0ae4018802082f705ec527420f999e0864419837915bd05be2d78a20818f320c52a401d803a0c8c0d082fb071d02d614680ed0942031c05a403789da0224091812501e2084201ac4ed1ac900c607882ec804719fc36c8c48803b0c8c0d0801d080a0b3c011855f0ace013c6e284f70cfa111c0054023859e007419181a10892305458e84050a0a008c1618c2f0aee00d47ae816f0486129437583af17ba407c36d8465006e30745e38631044e083c1ed803105e100d619181a1080a14140118035006e2f1c113816f048612941d7901f041e1b6c132416f809e06740b78bb30df605b40b583ab201625aa12fcf7b0cd905be21e87f50fee326c652816f1e86097a16accd706a638ca02ac3511d6500d61fb8428803b008c19181a105861014167838f09aa37142df8f0505aa0b6433e871516e22f7400580550bfe112c60a8035003a30ba01ac533163a15242a68c1d176634ac31887d10fa6347c3c58d731af609045e3803506da0cfc16f8b96871f0b3c5f9431188da26fa175c2eb05ce18cc1ed425f93fa256476089d4807f2e3c0d98b3480630c8c01b8bc7007e098412f82df16aa2cd46038b8f006206cc3f8402386460684167882301ee03cc01185331ace0cd4188867d0cfe0b941f184d5183a2f7422485051afa30543e3803708862f1c018803f16a90d26326864f00f10c4620181d71ace36dc171867f0ed90b3e2e282cd0e39008e01182cd864642840d04247848e32a2125c2f7050e0f8c776406f80de0cd20fec28d1025008e01183231ca60682011c24b0646068402785c503fa008c2018ecf0076167c38e8c25059a157c2b682cf140e0e3c1f489fe859b17040fd84c1185e00bc2a58c1d0c5e0b32125c3230342013c2e2871d04950b3e27b8f4c859b121423d8487186a305459a8e090a8e2c5a125c5c1080636dc2b984c08343009421080e1004a068412582cd00020b3c1d283490a0a0fcc6af888306210d261d6831507be14cc31d42cf875a0c541ef851108790b36167824b034200940708001074a0fcc166850506923d0c210cc9b0fea39da1a4c8770623159c1c542cd8a660d2418890170fee05dc65282cc874b39dc3fb8767194a078c0b780b707490b3e125802501c2000421082cf19361fd421ec59f1c851086430895101022722188c5ad0a660d242e542cf9e862d244ac426b87be09aa125c0250342038400085f907f63b94125831507be0c443fb424b8a66067480282cf143a05b41d18bb3174a) (ReplayFast.packedGroup 6 0x216402740d181a241ca0a7c0c7003f007c030814f14ea332c41887b719062a2a0a7c2ef007205bc00fc039003e053c0c18227003e053c0ff418392e23b0452a414f85de007c01c80611e7625a441b8149029e1afc69b4127813e12b43f0401f803e049c0c1855f0d6e1ddc09a8185877e1f820c1c12700c215b410c8ad2824f007c0938305077e0a9a099c5b11f56172a093c061003e00e409381330b62344c2e5413384c6296c35b85ad03de417c5238e2d060a207c1df809d09be3a2c092846f1461049e1958a3f147a16b4468810989c228ea07cc6190d8d037e0c68cb6817715c451e406586e2365c6eb401f803e00e420b80610176408c032817901a3137c30640bb94e208645654065824e2a1200fc01f01760192060c4e114e502ee1f685b1011b03546504065807201840328a1b04b22882032c03900c2012c67a8061007219c4025c2191475007e01c806500c202ec06f804b12fa29c454180f901a2007c64180db14ca1fdc39d876702ce3f9c0f181e1150a02dc09a8585026607f404681cc809700e420b804b1d82061205dc06501760fb42d8806102122f3c7df8567026a38cc02740bb8072018405d818312de030451d41839d8209644b4404b809626aa084c10907da104410087bb136640944cc41799a261732072c0e502ea3ada0aac09f09da165208cc09f089213b4719848f08c6031205dc039017605e2032c065018f161431340bb8fee329401c80611996286a032c0c7017600e40328155149d01962b6806100ca04640aacaaf023b10bc57941198b62172c3fb876700c23f9c088c0e1085e2b2a063c0bb018e2bcc08c8c82818f15b40aa80bb8176146c3dd90770ece137c0f180b7023902ee05d803902221fac13180c682f3320c510411180c215b451e40bb807202ec0bc80390fd604420bcc06102f201160708045147505e60308a3b0b5e177c5e7839707d228dc17d82e118bd02ee05d855f0072018403285b10b961fd43fb8c9b0ece05e47f3818306622aba0c1c55f01760556030803902aa01920bcc55f0b62172c3fa8c9b00c205e40708d5f159505e62af81558b62172c08cc7f70ece1e340f14065947201943b387f701fb105c0ab85c68177157c05d80fd07da16c41d3852481fb03f405d41118b9616bc1318a5481fb00e42af87eb1e4e098c2bf8a5a8177157c6d3803900c228f405d85610afe28fa05dc7f710021d9c3e181e31aa602dc3b580e080cb3f9c527403980ca156c0be85c3080e24b44118f8b1e6602ec08881d700c201bc07e81190b3a00e41068d9906fe045c6478c7f04bd00e627c815508aa14b47db8d390072164a07ec5850175019605d811100c2019407e882280cb02ec030818302f2137c2e284490b0a019479486151df63cfa0c2c1c712f9060e0c1817900c20f94088855b080e075c1c38fe0830705e403083e50176101c0c3855b03ae06140c183871ef60f746cb828d018a20340e0418780c2044402781790b5a02ec2af88230b8e03d407b87f5018a1f8c2ad86cf0b52059c0c281c10a7a3dec22a84f31b2e14ba01cc039092505e61558db6823316a42d184a1023103f60bc857909ee17040c3855500d603f466b84a1015a34e41bf41798af213dc2e081870aaa100c6b4806b01ea05e20ccc4e7040505e60628e0c822305e47298f8b017604440e48aa915d2066453f41c99ca6000405d855b104603ac0e08091080e170c49680c502fa084422a804704260e7435b85d91995070e1df883882f316b42ad882301d6070404884070b8624b4729800102fa17141088771060a049426f8e4a82233b2407780eb018a061c2bc8336817701840e4820b041e02ec13081111e66070c55741118392083c11080008177083c000820b0392069408880bb02f21fac6408a8a82f30004060c3a70ca502ee41180d50a6600040f3898110a2263c1d383eb1aa609fc8268fbf0f72030405d81390f2e0b44165866f191e044c36789a5084a08cc0bc420f84160724030820f044a2a141238a74844b01840e4820b041e098414e804f1e66089214ec0610392082c107869304c3266c4d682479e6608862b8804e841f082c0e480610222061c11082471516320440087c320d2083c53e42479d82194c1d38ad2844301844cd82591365044610581c900c2013c110869314ea04442f6422180c2266c3cc87eb1e4d082e0e482470416098c110420b84c2082a131cfe70ece1fdc2b682a484c3091c0c381c9104609841318fe70ece1fdc640874708760a92145c3e91585098e06a84e7190e018453985af0ada41e480583e9072e09445374261830e09847f387690ece1e943dd83a7081e0f0c7d0426180c226642d7856d0b9620043e1906904c22652107c6dd041d098620a839704a109663f58c82848f072402785611d421fda112cec115e508860308f33132e1984538420f876e3a9a0e4c2211ca6083c48381c9043b2bfc55d804515f1072610788230ab6059c06a8e530002241c7c5821d03922aba10ec5ad1ca6208c075855b03820244483806f1f1608741f5843109be2f3c2af844d091d087655a8529154d083e729820ba04600020f7c56703dd080e270899883df0e7439241c9839216b430e41c9a00207bc0e48af310da2b820f7cae315ea0fbc2708e490f3a1ae454341c9839221cc15887f90bfa2b7a0e4c30b073a)))) (q (q (ReplayFast.packedGroup 6 0x27c42b981731595009602380e1000200d401281871472163c4cb4025804a011c0708001006a0134452896d01022932026c025008e03840db8035009900960238035004a12c400f89f080a7183c02b404d931610bc4d54047808e00d42e2877b0d9e199c0238573199620c43db85cb0b5e0ea441987c30a5600d420a8a4c808f011c01980e8808f00d467b9023140e15c442c8a08806b00d4026803305fa394c02983e1019e0a1c01882bd0cba011c06480cb10221dcc3fb8c83147637cc56140cb938605844f940c98192014c01a804d05fa033c14383e1057a19747c98e3e81930134019803500a60bf472980cf050e0f8415e865d008e2c341fd83dd06120adc10980cb073a1adc06440cb93fa05844e2404787f6011a05dc06114ee086456a405380c2013402980351ca600cc09580bb0212179c06040bb809a00cc01a80530256394c08280bb04aa018401a804d1ca604142b990630fee1d9c65281e303c2333c3818701016e04d44608a1b14ea29dc32e86a91e8a051c011828f08a629bc03c831d049d02ee03085ad0ad23b9483987f50fee060c53988c119361d9c09980e51dba0c840f14053809a00cc05d8fb10ae2014c270885904c6283205dce8f009a00d472980ca80a7277410c8a0e809b013401a8745006a014c02681990076013c17a83e10c6a390a026c06100a602ec09681991e7629cc83182550ae616bc3fb8d3114ea013482f412d803e04ae03089d3043227ca05dc06100a60d2a025c04b1435014e0748053017503a607480bb003e332c35b88311f321edc64189d881773ec407480ba808f3cc402340d785f20ecc7459026819705e42d8814c8177007c4a9821912b9011e14382f507c221545868256806b00d40d2816f008e035c00080e1034a02ec06581050ae639f40958a3b11fa0822095c42f10b228f2065c0cb147d02ee2fc8b9f1dca02ec3fb80fd89da1a8a06bcfb10069011e02380351f620002023c04701c200d40d2816f01fa163c2b984e70a8a173c50d87fb09621cdc2d6812d01ae15cc27385cf0fee1d9c44d8d3120be07840f186630cbe1aac09e81370172190206bc07701ae123207ec96901fa179c43a40e980760882023c035008e014e2738e8e808f15cc66588310f6e30dc6dc896e806b1714023812b000203a409d8053019e208c06a81d913d6086c5078ccb0d6e138433c882720be348c1b5879f006904ee023803b025604ec273804f0b5a392c000413b81d204ac00080470076013c1f081ef20522562095c0e90276038466588310256279a09dc0e902de04ec0ca89c28277332c41887b71906272464185b10b9a172c26f855f04d21f7a074cd2f008d03762768324808f055400f804700020374029902301d2277442c89da81d3014c667827f0432209c0878a0f1d9e27f206ec0470002007c09d902313b6007c4a984e713b216bc64080dd0cf203a43fa8c850cba348c3d6413b8432007c79d895c808f05340aa8047003e01840ca4047829a055400f8157008e04ec81181130cde2d7c42c8a0c832b10bc4f94157803e10bc4ec4155803e1c144f3414d803e0c4209dc01f085e27644fe86ff04fe043c4134047803e011c2b889dd139a41d450740fd8bf225a2065c3f313ee11cc56a40c78ebe04fc1a040538ae20652023c57113d501160b78001138500e63fb876703c21fd464d8c7d194a0fb42d880470e02014c284813a8067007c01c8f17003e00e40a685c50e3a00cc06385b1086613b430686c9107a2bcc2708c728067007c01c80cb029a027c063801f00720bdc1f68d7f0742055416181a5020a011447a8ac7006615fc3138ac48197007c3c18038818f007c01c8f170196007c01c81f7018e00c40e040cb803e00e40fb80cb199620c43db80c70fba03f2088c0b709be0492065c01f007207dc1d38263039a031c3668a46818f00e400f84ed011b0bdc06780b502322072005ce910cfa002a023c7f71fd2200201cc01f0196007c1808039008e038406380250222011c070803907e616c404f801f019e13b4046811e818f0fcc0d280458ace092a01cc01f1a5e007c0238039008a105c0ab88d1018e293a0e0ca3b108628f208ece3b01750116070801f007215bc0128044808f007c69780470382007c1808263013e0554063811c8383007c065804704c6027c0e08155018e2aba0e0c301003d05561f681fe808f007c697804681970c0c062c0cf0025011e100804704c603145288155149d031610080470196007c18083eb074e031482640cb945a09645174047803e208c2ad890701d603bc0e0806f0196011c131821c8403007c18085670b5a027c00f82010b8e1fdc3b381e3018b02dc0094047818a027c2c284511072214c13380468403137c73041ff874e35fa0fec7070aad05ee0bd87ba839b1e0c00f41c9860204920e3c301013a0ef477541558aee0552045c3b10115060630b8180834316c43d0418d81c22a820c3c1a5003905be19181a0804b0c8c012414f880a18b206cc2e50455034608280d8807307dc000401f807216c400f85a90c1a11242c284df0b9a1fdc3b38ca502dd00e60a7801f0b5200e4068896510b211243068585009e137c2d685cd0836126a0c1c5711435046604f8585089204642478637092d049e2c284ed064a0c141df8127106905be27f8b8481a3007c0a780d10b5a) (q (ReplayFast.packedGroup 6 0x58e7c581598452056402681fc82b308a41d0804d0419054608e83a7009a05e201fc1a5044e0eac1d48161072e013412781510e3a358c0ca856b007e39f40d5403f9ac606540c4816b009a14140d28bb3185e028401f8b350a3e363c60a80491df105460d2822707560ea40b0804d049e1c7473e81ab02a23ca42fd85c303ae0e5c049822d02b20d9c0b18b290cae1452127c3ab03f9092e26881fe848f1b3c6ed42378b764252000c0010b310456000811484670004387422b8002342a114c0011b21089e0008694844b00047c3422180023e0a10ec00115e1086e00089ce8433000446b420f8002277a106c0011351082e0008992841300045364203800228d2100c00113d907fe00084e883fb00044d841f780022aaa0fac001159107be0008ae4839b00044dd41c9800229720e0c001142906de0008aee8357000457d41a980022af20ccc001152906560008afc83230004525418b800229020c4c00114a5061e000897483070004505417d800229e20bdc001133d05e600089f882e7000456d416f80022b720b0c00115a1055e0008a1682ab0004501414f800226120a6c0011501051e0008a26828b0004547413b80022a2209cc001152504ce0008b00825b0004575412b800226da08ec00112c504360008abe8213000455c40f580022aca074c001142103960008ad681c712442eb849281c303d40c9403f807e301a044c0eb00de075c160818f0326140c0448457063e168c32a834881b3087c1f18ce90632372a061c001001e02440618a8914a62acc1f98af7018b039c41440c38002045406240a99dc241346628cd30f721eec35886bd0cbe1e5c103876703c204e40a2832d0f5e02a4061874b0e3e1c8440180e30cee08da065c79103d902ee2d38538801f003c2ed809119ee00041568a40811b01ac415400f8002003c1d3808d0176332c048883314be1f0c77040bb801e023405d8e2f1c8e180c80a40bb874e332c41987c31dc228942dd80bb0a76296a05dc3a710661f0c77086bb146620b43d284130f062922046c00f0bb60244665882d056221cc2768001074e332c41987c31dc21aec51a8a27011a2972048ce530ee101f62ad86d30fb5003e000800f15ba16ec03e8a3f1c8e38bc2ad8823158e180c0be85f70742331435484b3066501f60008add07da3e1429d8ad8801f00040078a7900fa0644520407d800229e448581050b6a0ca421a8ac90f060632007c0bb09de16f4723800f0702156c411817d0bee024403e8a75035629ba03ec07d039102ee27785bb070202ec50d8a7501930fb47c240c19936053a05dc5bb070202ec51e808109ea158c71d8827105a0ac4286843f14761d8c24c80ae81770fb42da83291f0a04145628901086a1e0c54e40af8b4e3a5204bc3ed1dc212240bd87b8811713bc43c4083813a21e2040c6b704dd0186025806080c71b9c01740618002267c1d389b080b316fc0fe40578002339a029c30b073a3a7c65c404d8002018a025c00100b1011e2b18460808b16d47eb403b800201644d8403580022bda019c7bb18ed007e7198c9719ad007635481008003000400f8061080a388c00e8025006a00cc01d828707c6171402381d71efa0112023c01f003a00cc0008061050e0f8c202880b05e633a40578d8701b20b9a022c71d0cce3d1c6b340399efa0f8c10f8f310cd22c82012c3e30762020c04583151b960624114401f804a011c00f8033007204ac022804b19060864400839f14dd012e1458466808b00040128047003e00e4019812b008a03cc40b80b50bc22df40c781930176084477287f70ece32943818701199e197435480c104aa078453a813503e9011602583ed20a6013201cc01f0002033c17b803901e6207201cc01f019e0a4c0198105008e009401c81a9147604242d78c8304aa34c43fb8a3d0cba1d9c65281e1008a1c0201cc9c313e600e4641401f804a007c0128047096216b40cc85cd0fee3294380805310021f0c3fd8737082a011c0cc80350b8a015a029c047096216b40008025010206642e688010f861fdc3b3896903c241e420a83e9146e025c4e181b300a5025e02385ad033217343fb8ca50e021aa43b381e1026a3d6c08e4081896216b41498047004a0fb48529079007206642e640579e5219bc625404d8352274a00fc01f008e013427380571d823ffc4e9404d803e013202bcfff13e50136023895704063ffa012c001008e00d40128a390b86142c0238035132e139c56585af19021fdc3b38ca51a62078c38081e10cba02dc3548135009a0a8c063404d826a00d43548f5b1079009602380350b62009401989f11596138410c8c8314e21fdc0678767194a062c698870103c21df456640458d520c3a012c047006a16c447c899709ce089c2e68a710fea1fdc2588c9b1a461d9c6528acb01b60a7c0f583550e0205d40b886630cbe078c0f080bd01721cac38f875902961abc3d88459012d00060238025009a00cc0b7800100ae01140848ffe80af011c0708025009a00cc0b780570b621b0a02bc033021a27ca026c025008e0004026818700ae1b8c4b440578b620134012804701c209cc0268025008e061c070810d1331013602380e1004a01340228713003d0136023802501c201342588e7710f60382026c5b100c2007c7eb8956804b011c0708001006a0094019816f1472) (ReplayFast.packedGroup 6 0x2640a7827f1f861ed41098309015502661dc82ff057d01f60f0813503c602dc66787010e0611e40a740738036061c105807d077e01cc21c87770cca1adc0a784a302f501f608e90a1013101ce10583f1077e01f4039817b06160e7435b8ccb104e20b441887af0f4a1ce419c81e3042602dc14a840b029d01ce1df820b07e217ac0a78ccf104e326c7a180a500e608840f64073826a059c039407d87c20f7c20f814f02f619941ce86b71899006e00d807d004a3fb203ec01b03fa065c106807d004a0ef408e855b02ce2dac0e690690f761d9c1f48cc503c21aa409a82d5020101f600d81970782241c0fe820d02f641a43dc87a900fa02920cbc3b7075e047404ccfb102f5006e00d90a100360ee400d83df03ae02647f1820c8133006c1ef83f90846208c06a820b07de0bfc0a788290255006e04c811d02f604fc1d48ccb0d6e0b144138e5f078e0f0c3cb855b104608340cb80d500360294105856b1c521b3c647866f05a102662ad81670b8632d41068f33014a0fe4118817b07be3dbc04283ef01320b0c0eb814f072209fc76f8cce84631b4c185839d19961adc413882d0f521e9439a837b06fa40c437a83ef0462084c32380a3010a09d2128c7650483326c07b4235810a10aa110c5b7025507662ad80671045070e0fb839d031903de6af812a81e70fc43d7827d1b01038620281a304c9035e0cb825116f9006e07982c301c202147678f8b009e035c025891d1b6e04740bd86cf075215ac00d40e1809603dc0798ecf066a04ac7c5855b01c2156c0b3811d009e0da416180250cce2dac3678389070a15ac0e68bcb17ee06ec714845b0c621acc1208451088a2fd20dec3ff046a07ec0c783d48127024c70c41a7974e069c5c141738cca05f20a0c3b305fa409c745842a822f31843428c6281fb3ec410d40ef8d82351a055c3b906b902463428bec803b05040b940199046002400c803501aa02440048e53003203d400e813b1d9e165c0f740918ab60064004803501de0cd407580d50012394c00c80f50cf2007409d86651976333c41484df105e0fbc39b81ef0d16064c3238093063d006600c83eb20a6007400c8009015604e4048820f19de3cb2055c0191aa603f43dd40199ca6007410490531ca6007410480190012088425a803f217100660048e53003a02ac00c820f041204ec3c4817c8157241c05580198cca0024729801d1e52045c00c40ab801200740be813b001e02ac1074019822a00620b2c3af1cc90426067804189da175200ec0a103850026004810907f2134c02085c3125a156c0eb816507c234b40ee81d9184e0e5c42683dd04fa06f40bc816f03ea15ac36984cb1c5200740b941bd8ab6059c6658827105a043c2a8821d02aa15ac09f81bd00ea070e276887882cb0fe4269814d02fa0c2c66586b7105a1e941ce8605058a398c1078135038604e2004c82301d6156c0c98009012a05920eec3011a05010602086471ca60fe4269818d03ba3b3c7c5881f021a08041f0856b11620822020ce53010a208c075855b0b860fe4269818d0d6e07747c582c103260ecc100809304f604fc1d4861f00822e520eece53021208241fc808507c2108c1cb81f706160b1409f81dd04010426729810903ee333c14e882d06161e9435b839d1f420b1430281a9026a070c1004109926a042433c81150cca32ec26f8ccf105e1e540508dbd1d050a7649a882301aa394c08481f50b2e0632084c109053a04b2084c3f91ca60424710827f021e134c072429d85260c147c580e91046156c6fd8ce501ca0c9c1d48bde85370f8c6298cd10d520d92057c4ef015d0a3e2778d94851b282450789cd00b627aa145cbaf034e2e22139c3ed1f7d06e60dc8baa84df2abc1f98a4e84d3169c7c88e6684c7169c11642618e36358a12fc3c70f360b4212bcc6918ba3192127c05100f5089e71d8a908113429c38d824f1c5e089c04481e9155d089e12782271c5e16f46d589e8811302240f4c5bd1615022612782571c5e2aec55a855b02ce208c06a85bd0b4e13bc05d855f01120eac55383e90da631dc5a58cd30f7207a43448f7e84af169c2778042849f093c278825704b3169c0214257844e38bc73e89ea849f089c717824f13ce095671d86b5105a0ac4126424f89de156c41185bd080e16cc2998505044e38bc2d38089102a1264141422d87fe1ff42de81fb1d9e38bc2778088844f16f42d040ff87d21062059c80f0e05021617c82ff060a021410486651f2a082a042c2f905fe0214182871b085a0fec70d8f090cae045c059909306e902ce2d385bb07f63e746ea85dd08f6131a042c71b060a0bfc17c8227010a03fc33285a7085a0fec70d85bb0cde045c7848b1916f63b542798f3b0cca26344b385b70e0632ec41384cd0e7902160eb8b390b7a3cd41fc8f6501663ce434f85a7010a1772113c5a509ad05fe2f28c5a82c719944078cce80a71adc1cd830b0676014c3d1804f0f5216fc752870882b32ffc59781b3170d0546072818b01ce0632030c20101ce086a01fc03f03060e9c0bc8025044e0e5c030820f02a20ab410d415180c2083c3328ccf20a610e441783c507d604d43ca829b0402084c079905d0ec1018618080cf057d009601f802502a2060a01dc72d0625009601d815902c601840268187004a082c02d812a804b05fc01282ad029d))) (q (q (ReplayFast.packedGroup 6 0x432880ed001d000600180ab00320004067865101b2003a000c0031f1600640d28369000200b40a2805b041100b61568018800333dc0008203028e354c13f802d0f75006608a801902c2000c32880c30ca20654665882d056221cc0d580ab0802027412183b71db602d480f82710232060200cc00301da000c00c8034805b1d9c652874903c2078c3808e3b005a04a40a586ab007500667c5818901ea0fcc0738019105204ea00cc0ab019e0362001c115007e006400181051ca601cc38e80e904862f74102804d03063ec40b0404d814e3b8200cc03f0e3a0ebc6034003807e020400c86510006062400081cc80070da402690b9000609cc0ab813f02dd01360c180f502c233840ca4019809a194400c8169030603d40ca81891cae1dcc6528ccf008a04ea0b4d0b9008a051c1078e4503310096012801a80a70064029816903ef39f404541698032069442c823280a705a4029813f03ea02ac29880ab1fdd014e0b480531f6207d2029c4390cca0534055865d019e07843b28c9b19fa014c0fb40e981d23ec4072418d8d9200740af822b171501be03784d90669053e0a785c3069e02020a7c5810101021635b839d0fda397a040c0190229018601889c7043616ec03089c107d636ac7c2808080c3254403084e51391018610d84eb12a23cec5f282f3137d00c61c6800981d200c41078085001200c40c6855b0466083c332815502ae053c34f817f0dbe2ee2004c0e90062083c10c8201041a002410d8061042d083610080e9041a083a10cc141022902160558085041b1d3c00d4031822a03a40ab80190436160c0aa823300621dd40bc40318032086c067803104020ba43b98ca505921c0a0c6c38d031a03a20e0c4ef10be048a0c6c11502ce006418284ed033a086c0a0885f04020704842820e80fb01f40c641ff8a2e07fa0e0c1c10551082e6008b31035a2eba0e4cb2d17f606bc5d241978f9e21143648b8a81170204527808b144638f40e4408b810e3cec4b84081810e25c40408a3101163234511408b810228c41f58711010228c41f581e103c604d405b9015147a087c14d4081810e25c479d8a2305e60a1c04081e3016e33a467b8a3c8103021c4b88f3b14460bcc3b3876f0f7620cc20a87030e020e5c32e86a9096e0202043c087147a0724045871b19ee293a045c2370391021e043894b149d021e0e484ef032e288c1808031019e022c6748121010e15f20cbc1c90b76333c41987c31e4a16844e540ab85f602ac1808305032e00641058189199e209c3cb82a90069082e00c82fb00020c041829053032f006408282190276051c0008197082107f66978ccb02f904ae6a6812a83f313bc13440d9877a0362085c10b0495003e204800e83db153c35040898112006208cc4ed023107360c590130435070e0b081ef103606aa04cc099031907063bc82e8832f414c053814483232d1c6674007800e005c0ae41158096006a080c21b028e3cec00d8ccf105a1e9441887390202134c0c5410186461adc1d4813f03c6045419e8605016e084c0c883b303f204020c3c4ed09d6006a08bcc57022e315c343868918cd061632280710b7234ca0bdc28b1661032e0658be8802f005c008810282e32fac0b88be882eb2fac5f6868517c905c63448be4829f06741198bb6825734a46ec82e6823b17a441f404d809a006a086c5410b1614fa080c14703160ea45ab40fd8b521d9c6528b8503c61c0c2ce886881ef1bf479640cb97ca1a1c5f640a787da414c3dc87bb1936029a060c25f0685029e2db83ed01963d42022c3af06bd007600e81790292070200ec13f0039000e2da83ed1fbe10447df8cd118a61ee43dd865f1936081c3b381ed03c605d40b880a7005a000c186872b0e4e011406d8285093a1d243c78697065a1ca201cc28707c600e205fc4051cf102ae042830101ea082400c82ad0405026604c8fb10401026603e80f5074e1adc19180990e0220cc3e180f5001e3b84483820280fb3ec403e82008133012c105407d9a5e0824332807d1f2a006a03ec3fb1a5e0824667882d0f4a209c3d4800909a6080c0c686b700fa07dc0e18cb90616397c7d0810d026a06a42bc818480fb0fec269818d010a0efc21183cd1a5e0824667882d05623a5c0868873035234bc093407381fa062a032c17d1f62083a029cd5f025900961fd81dc803700940398f5d003601cc012807d0132061c106817b00a6019408e4053827e0fec0294065841a05ec15781cd09ee15e41fd85bf0e2a05ec35b82af039a0e7472f813500c9026603e80731ac501f6052801b030e02ac0bd8099041a3d0c3b98767194a01f2055c0a5004a01cc00d81870eea08347d88ccb023a209c64d83b50256357c11a4099804a01cc135402580e6006c0c381fd004a02640528c071c8a0ca408e83b7041902660398d63041a07f400d818707da009480a8ced025616dc05f809680e71c7400d818700e6083404c820b010a03040bd82210155030604c808500e637ec10640ab830e3ec4665811d104e0ed406040998036061c04c817b19960904413409980e6083418a83ad07be006c0c38e4d0ee603da039c073013205ec35b8ccb104e20b4418810f0f4a1ce413e827f1d12078c0a78213016e0f842a140998036061c03982510036061c03981e1026a078c05b83df07e201f441788330f2a) (ReplayFast.packedGroup 6 0x33b40434013802e08a4025801b0e3a0204007818903de058400981c307e21adc665830b1ce2209c41687af026a1ea43d2827d19723a240ca82130b7e15e415d82b707961c5438b86d90daa37040d180f9089d005e025801b0016071a009c04b019e006a005c06504b60204009800b006a0674119801d002e00c4062804b0036003c5da403580ca005c00e8013001602041fd818d0aee13dc1ad8245006a350471940358c9e002c00e818d0b7e056c6cb8cd6803b037400bc06504b6002c01f40138096006c00780131bf603aa009c0eb04460194121809907ea002c040810107e6004c00b85770062007409f817302de0ddc381401d88721ddc35b8172802f0194242847508fe094c12e800b02be007411586c9164e2e6c5ce8b9900b22e44028870a8027012c005801b001e004c0af801d04561b245c940138096189c00d400b80ca002c121800b00ca0924040804b0036003c0208835002e0842005c04b0036003c009803500ca012c00d800b001e0fec649825b1a5e049c025801b001e0a9c025822b016e059c040801b001e20d406a870100b2209c416809719360ac40d081f107e208740db887303e900d6032800b0096006c1fd825b001e324c12e81cb03a604d42428585024a08ac05b80588017019401a800b010609740d2804b0036003c38e8d2918aa2cdc025801b001e01941298bbd0052093c3a080691a9e0124634406980ca3bec34f83d88093198c3328d74806b002c032825304ba069431c86470096006c0078d271a8a01240348bbd01860c8c38e804b0036003c59b8c5516e600a403d87410e86353c3ea82150216058a005c06504a6096c327825d034a18e4025801b001e16fc005871d1a4e35142bf87d9166e3144024806d177a393c851803518d5002e38e800a8107012c00d818701050196025801b014203ac04980b100ca34bc1d983b9031a099c040804b0036003c042807305a63ec43b981f502a20222042cd2f00120554042817880cb039c32380650096006c007866503a20444059406587720192073c3b9013102c604980f504ce02c459083e101d502c604980b101ce1c748508065877e0192005c405001502c607a8665187a012c00d800f0cca193c04984050e3a107432680e1016240bc01b40b18c9e024c025801b0e3a193400780e121420f5c07e84fd0b7e1b5435384c90d9202c42bb812308e2154a07ec09301ea012c00d871d077e05040408233033a2eb207ac6130096006c007810902fe012c00d800f0d3e0382049c04b0036003c138804b0036003c04980cf030e0492049c09301db0374075c71d01cf012c00d80df801e2fca01fc71d007e301a06ec04b1296006a049c6170096006c007822f030e024a012c04b0049016602c870081b3012c00d800f18a20ef402b40c587520e8c0fa40c18692079205ac075039206b40dc40ab83fe1172051c57f0146037a04bc18b0292022a02ccd0503bd00ce04b80a5015625f4019895300b2260471d9023106625e43e1846920d225ea02cc0ab12fa00cc4a98097014a006c433897b08d612ba019c0b5015625f404b80a50756030427b801b0aea00cc4b28ee10f72326c4bf8b750b6e25ec244811302ce0162019c01b028611ac019897a81830eac4c08e3b10661f0c65e826d1dc225ec4bc81cf12c902d604b80a5003602d47158980816b02ac4be8097014a38ec41987c3016a254c6b1897b07423b844838964816b0eac26586cf0036358c70d897b07ce1062055c097014a02ac4c080b512ca006c060826112f5030600d880912a63a6c1578978816b006c7678f3312f6254c1d18247099502ae00d8097065e029204bc0970036254c12a87cd1301025e2ed801a81130fc47a540878b6e025a035c06b0921016e1129014809b169c3e4403b8972211a01ac0290efe381a00ac5db0032147400a4019941e282400c808910460fac25f4019802a16ec33282ad0e0620cc3e18f250b42273200ac5bb199e20c439c85a1161628247968af8801f00ec00a90b900760054180803b006a00640078a251dc2234c08280a7151900ee00c8301006a0c145438af5001e294483a82fb156100d605585b91cce15ec05540158756005200cc015001e02ac00c82550b762c2c0434019802a0d1c00c82fb002a0c1418080ab09de00d45328e570ee6160407e40358cca3f2405b803480330c0418280150a66069400782550032333c4138c9b1e460bec1374035860202ac2c080dc802b02ac00a858705f60c140078035138e0c044eb89e507e60314502403585f600ec1568034807700d418089d100b6276201ac301001e26fc18289c7199e20cc3e18d5305f6270200ac28f0155003e20380ab060a005400785a707a216f40f4822d102a1264180882301aa022401a803b13ba27644ed85b3050500ee1f58cd510521d7201ac3eb075610343dd8ca50f721ea41598035151629f41138679018100d63ff87ba801f208c07589070be6161c00781531cfd00564328014805b16f41ff87fd0dd207ea00ac0ab10ae0054180802d1a4a368c1e8849f0d3e05fc0378e0503c900b605581e9060a0c0441180d50ab6101c00a81d91ca602242de81d70b4e399c1e885a1045a205423f87ef033e0a44253812f07ba0f9400c8665129e084c13b834d0b562b842cb8af280332a144eb8255150d000608a80190006)) (q (ReplayFast.packedGroup 6 0x3c02028c02f00a1024e5d181af17cd023600d806c810b00d40058084810f257415989b2805b006c0344029806e00a4007800b095200b40ce83af04f2090c043402d8046003c017802d024607cc40a405187fe024c0fd4029814200a40078b2a805300d401d815f005200d40048023001e2dfc0d98bdf04ce05c2014c09f001e2ef43058029001e008c0918037020a05d40468be300a201fc3a08d1f1af605c423f8be0804f041423a8026813f003c5f54097806a0022013cc19026a009c04b826702b1025e0048267006a0752013c027012e02760048099806a000a04bc7411a3e025c23f8c0d1ae62f02013c051004e01fa04bc13510c5024e1ff818f06e5022600581db19f5013600d871880030134000402d805a0002043c1c100010216427800081070f4400040818472000203ec259000101ee6ca800080f3038c000407381760002038c0af000101b62d0800080d30d3c000404380860002032d0a70001016e6ea800080b3364c00040579b560002029cda30001012e6c58000809316e4000403f8aea000201dc581000100de2bd8000806b161c000402f8b7a0002012c71b0001008e2778000803313ac00040158bae0002005c5a700010026000800f07a200c4004801502122772004c001051e003c5f98001001213bc00780cb004a0f4400f8be300461c1c01785371746000400784ef0012032c1e8801f17c61c1c017862f00160a845e9805d00321b845f7401980020024277800f0196160401a83d1003e2f8c0828c1f0156134400c885f16d100d61318000804b000400784ef0012032c1e8801f17c6008c2d3801b212a1c34383802f0a6e2e8c0ce881509560102011c001001213bc0078170803f003c23b808d02450066000800909de003c06583d1006e0044415831b07fa2c3400585a70ba21c1c1ca81310b46028402084a90921002e000800909de169c007800b0af634a400f80df0ba2032c586863f0e0e00bc5f18019005a008c29b8ba300da066c0988ed51b7d008e018824305190066000800f09de0024005857b1a52037c5f180cb0e0e00bc31f8b0d0ba200c42d3823d1b82048401b80cf0956168c0988ba30a6e00644ee401f80120004277800f019637b441a401b8b760002009c0bf0001002e0508001001213bc0078497092a113422581850c8a34a40388f070016004c6e784fd05ca371c40e4013800213bc2d3823b00f2195c01d84c4801700046948185001213bc2d3800f022e12ec253811f053206c40898d26801300041478001001213bc0078bed00362f92004c009000213bc2bd80310916003c0918001019e0334005867d080a16ec00781b105c60b94009909480170004001801f09de11fc005401f800213bc0078be517da0a3c00dc00f020a122c23a8b2b17c60144267862b0155005e00084ef001616ec23f8e6680271c1c1a4902f0a020f941ab834d04e1002e00085a70c6633c463c868080130004277800f024a122c24181f880070a3c000c001034a002c001800907c2012c00d800f204e002e0768001034a031400583c11fd9002e004804b00360fec0ee80090002012c00d80530016004c32e80cf00120f84040804b0036003c42a82bd05760a2408d401381da00040d2808100e61c0c21c8827027e326c0fa8d610b6e03a2005c04b0036003c5d140098016004c025801b01d605041fb800f00122c3400081a50e0610e473e8827026a326c00b80e9025a04cc1ef83a301e635841dc830903420a041b0802301dd005e07580130096006c0a080090e06209c64d8fc9016e00040058053001e16dc0f580d51039002e0758001001206940408073087239f409a808b0772002a004c665000202040a38d4b0026012c00d8009027605040a68807027235843b98ca50e021aa402983f120b604d432e87670c52078a009c0170002004c3328e7d035210e409a80eb01ce002e005804b0036003c0c380a1089238cc13c801d9a52124200bc0130096006c007801703a1004e10481450102051c0008d5f0ee61d9c65281e30e061c040f08f2d016e19743548135054604e2004c40901d5000600e80eb01ba0204000821b002600241f9807c803b000407580dd02f2020410d804b00360e5c1ce802502aa083c0a0829700f9002607583fb00020374004801300fa007c0aa81130dba19bc00e80eb01ba01f400081791996209c3cb83b30c850076025800101d603740bc8ccb105a1e9441386b70036003c3d7801d0671007e025800101d603740bc8ccb105a1e9441386b70036003c185810f1d1200760c8827d0426083c1f08526802700040758009009603740bc8ccb105a1e9400d814102aa0634185801e8003012c00d800f000236bc00080130096006c697800b001e02741df8d0d04f60f3c31083f70016012c00d800f054e061c0958490802f02dc02040138002012c00d800b001e01f4009809d077e09ec109894f1a5e05340be81fd06161adc1ce8e8c80270004051807d010234bc0098147033205f40fe8827105a326c15888730272005c0b382e90289005e025801b0b0a2082009c0010096006c007800b076a027413d8213129d0006000804b00361c74005800f18ca027c1b7818700ae036412b83bd1e7a1bb434f86c518d50006000801700260204112801d202a039200ec081044a08a4149801d00b6062a00ec04b0152) (ReplayFast.packedGroup 6 0x6400080030046002c00b801100f600ec01b8005080e156c41181d9001a0b6c737802300021b240078c211806004c36540058006002470f8003000a004436b86db00f600dc037803b001607b40c7801b0102127c00380c08013000c005801700f600ec01180010012005407f803313a90056000803313b5004600580590046000c00a80110026157c203804d1046010401a40158006000400580170022004c03d803b006e101c2ad882303b2003436482db18410036001800b002e00340cf8e2300950046001800b002e00440118003000a0004502814f141a03fc67b8f8513fa27cc1f58ccd13cd004600180010016005c01e400583ae000e0468001000a020c001400180460002006c3ff0ea20f8c0eb8ccd008e015a000c01f0002004c00e83ab082a1eec65287670e5e00347d881e303c21c0c380848115a50006002801d075610543de8735002a1b3c00886f90032192c32486f70e5e022c2a887bb194a1d9c3dc81e303c21c0c32f86ab016e00bc01581370ab6197434180530002059c22681bf01a6008401380431efe24bc3204015800a00741d5872f011610543df8737191e19bc3488063000a00741d584150f7e1cdc397808b191e19bc347865d1b6e101c3de85510f761d9c0128167037e00640f180b7004e000400a8be505ba00e2012c005003a0eac397855b011500760068083000a39f400f808b080e010c2b58fb1159a075c005821f008a007457083a302da1b4c0dd8e29026a1aa46e98051007d003600f8033001a39f454240118ad6020c021400d875610543dd8ca5002200141d584150f761d9c0198ca50e021aac381865f0cc619740f1802f016e078409b813d0f721f8c397808b11962a2c2ad81670032014c22680010326034c53e80430ad61b4c22c810c800b0014009800d034a00a40f3801901062d9402180551c21003600280290b6e328c04680250062001400481e70026007c00c802d0106003c589804f0abe010c666800d00b500c6002801300323092012c031004a012202dc0050052079c02d8055002b2d9c00a8b6480b72eac00a8ba8801b00140b58177001a27ea01ec03313b100d65f38be5002a2fca002c02d004600d401d803d006e010c01d8023000a0d1c579403d940a0324506400993ae002401e400d995e003200dc01b0111000e001806080ab000c02a4057803606f2028c0030b35013e068800c8097000c07d404780060712021c003009d01060018f4e807f006c18b403d9f2a003201cc00307a500ce79d800c805f02e4006402b817a0032014c0db0019009e083800c804301dc006401389ca003600d80690076000c01380130066003401a802112be39cc07f813502ca2562006c003006a0032010c003002600cc01383ab1cfa000c02289a507d231dc67c8cd3209a1eec354865d016e1d9c7b98f788027000c0138035002600a4149855f08121474203814f12be42e471d8397023a0e9c41380210486255c3f180d7206e356405281670d9e337a014c0030a3a2572009c029002600ec0fb40138052009c00183ed075600d41a38ee1009e1ee401f82070026021a014c003004e00d44a883ed1f0a00ec4af40278106006c0348003014a008c01a895b007609544d640238016006402d40218036007c036801b00060064005895512a6257c1f586650e06334c416882f05621e5402180691f86013c2af84f5056a011c6fc87cb1ae5007e00d805680230064008401d880a00e200bc0350095004e65780a6802300ec1ac400f82be031c364883d171500360af8196801319944eb40078136023c01040058b6a05ac2b580a320f61b9407b4003801e000c0508b2a8007020c0068013001e008c03a8123003a001400880270c6e02140928099020a0024001803b097600bc0158007097a05740d340078026003c01180750246003400e80f119e2000c01d80990012009c00b800702f50076006800f004601d40918017024a02b408184bb001a003c00e80130c26007c2fa85ef01c1007e009800f004601d40068613024a12ac038866c8027003c0118075024a003400984bb092d004e007802300ea048c00b8125015a003425d805f020600dc248801f1a6a004a00ec00f004601d4092800d005200f401b84bb003900f6011849500fa34a2014c02701320024014825b016900a604c8009001a003c0118075024a048c0568017013e009c08284bb08ea096c042802f041600ac25e8ba7035a2fda013c075001a000c005800f0046049425580990246019c00b8037033604c45868080801b0284007802717ce008c09181251656027404981b5001a2dfa013c023001e05c40078085004e00a45f5402f801e2f82014c00f0121009e007848b1656003c011848b024604940568017013e11fc0138be1001e008c0918125015a005c04f81050c1200f45e44027801e008c2458125024611fc23a8097020a30345ea8c19004e00ac02e8b8700fe003439f806b1759005e005809500a200bc0418099080e205400780170082008c00784ab02e9005e0398065010601bc2ad8e530132003c00b80a1008200a403c40958046003c04a80cd024900a625d8028810b008c0078be480d735e43c28631047e05b422f4031810a00c202fc05f00d5020600d85a28093012401b808081470e4c126409f85ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27728 : (runProg 6 (evenMask 217) (s27728,get4 s27728 0) p27728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h62 h64 h80 h84 h100 h102 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z830,Z4996,Z830,Z830⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7440 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2523 49)⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z4079,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u29 Z1056 29),Z5449,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u100 Z1859 100),(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z351 u103 103),Z4441,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u84 Z1239 84),(R Z5818 u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 Z2128 109),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z542,Z4806,Z542,Z542⟩,⟨Z1386,(R (R Z7191 u16 16) u80 80),Z1386,Z1386⟩,(R u100 Z2279 100),Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),(R Z5214 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1650,(R (R Z7465 u16 16) u80 80),Z1650,Z1650⟩,(R u113 Z2558 113)⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4206,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1125,Z5516,Z1125,Z1125⟩,(R u109 (R u102 Z1906 102) 109),(R u113 Z2933 113)⟩,⟨⟨(R Z403 u80 80),(R Z4522 u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1304,(R (R Z6490 u24 24) u64 64),Z1304,Z1304⟩,Z2178,Z3318⟩,⟨⟨Z563,Z4838,Z563,Z563⟩,⟨(R u60 Z1420 60),(R (R Z7294 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2326 109),Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,Z5242,Z962,Z962⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u14 Z264 14),Z4317,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1147,Z5587,Z1147,Z1147⟩,(R u102 Z1972 102),Z2982⟩,⟨⟨(R u14 Z472 14),(R Z4632 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1337,(R (R Z6933 u16 16) u80 80),Z1337,Z1337⟩,Z2214,Z3352⟩,⟨⟨Z593,Z4923,Z593,Z593⟩,⟨(R Z1462 u124 124),(R (R Z7406 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2421 109),Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1027 84),Z5418,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u100 Z1799 100),(R Z7673 u24 24),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2743 62)⟩,⟨⟨Z315,Z4370,Z315,Z315⟩,⟨Z1187,Z5656,Z1187,Z1187⟩,(R u56 Z2038 56),(R u60 Z3054 60)⟩,⟨⟨Z509,Z4745,Z509,Z509⟩,⟨Z1356,(R (R Z7071 u16 16) u80 80),Z1356,Z1356⟩,Z2243,Z3427⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4966,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1528 93),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2490 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z7444 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2528 49)⟩,⟨⟨(R u100 Z174 100),Z4094,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u93 Z1076 93),Z5459,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u100 Z1863 100),(R u56 Z2852 56)⟩,⟨⟨Z357,Z4446,Z357,Z357⟩,⟨Z1254,(R (R Z6110 u16 16) u80 80),Z1254,Z1254⟩,Z2152,(R u127 Z3244 127)⟩,⟨⟨Z546,Z4814,Z546,Z546⟩,⟨Z1406,(R (R Z7198 u16 16) u80 80),Z1406,Z1406⟩,(R Z2291 u124 124),Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z5222,Z926,Z926⟩,⟨(R Z1656 u80 80),(R (R Z7469 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z200 1),Z4211,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1133,Z5526,Z1133,Z1133⟩,(R u102 Z1957 102),Z2946⟩,⟨⟨(R u1 Z414 1),Z4534,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R Z6763 u64 64),Z1315,Z1315⟩,Z2184,Z3323⟩,⟨⟨Z568,Z4844,Z568,Z568⟩,⟨(R u60 Z1429 60),(R (R Z7299 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 (R u102 Z2360 102) 109),Z3572⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,⟨(R u84 Z970 84),Z5252,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z7501 u24 24),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u102 Z283 102),(R Z4338 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1167,Z5593,Z1167,Z1167⟩,(R u102 Z1976 102),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u14 Z478 14),Z4655,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1344,(R (R Z6937 u16 16) u80 80),Z1344,Z1344⟩,Z2223,Z3361⟩,⟨⟨Z601,(R Z4929 u103 103),Z601,Z601⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,(R (R Z2457 u16 16) u46 46),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1032 84),Z5424,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u100 Z1846 100),(R (R Z7681 u24 24) u64 64),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u102 Z2770 102)⟩,⟨⟨Z323,Z4394,Z323,Z323⟩,⟨Z1196,(R Z5681 u103 103),Z1196,Z1196⟩,(R (R Z2052 u36 36) u38 38),(R u60 Z3061 60)⟩,⟨⟨Z518,Z4771,Z518,Z518⟩,⟨Z1360,(R (R Z7076 u16 16) u80 80),Z1360,Z1360⟩,Z2249,Z3454⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4972,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2508 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5031 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z7450 u16 16) u80 80),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,(R u49 Z2532 49)⟩,⟨⟨Z178,Z4099,Z178,Z178⟩,⟨Z1091,Z5488,Z1091,Z1091⟩,(R u100 Z1867 100),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4452,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1273 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1273 29),(R u29 Z1273 29)⟩,(R Z2162 u46 46),(R u127 Z3255 127)⟩,⟨⟨Z551,Z4820,Z551,Z551⟩,⟨Z1410,Z7212,Z1410,Z1410⟩,(R u109 Z2313 109),Z3527⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5228,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7476 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z232 65),Z4226,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,Z5536,Z1137,Z1137⟩,(R u102 Z1964 102),(R u62 Z2953 62)⟩,⟨⟨(R u65 Z447 65),(R Z4622 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z6789 u16 16) u80 80),Z1322,Z1322⟩,Z2188,Z3328⟩,⟨⟨Z575,Z4854,Z575,Z575⟩,⟨Z1442,(R (R Z7305 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2386 45),Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),Z5262,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1753 100),(R (R Z7642 u24 24) u64 64),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u102 Z292 102),Z4344,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1172 u24 24),Z5603,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1984,(R u60 Z3002 60)⟩,⟨⟨Z495,Z4734,Z495,Z495⟩,⟨Z1348,(R (R Z6943 u16 16) u80 80),Z1348,Z1348⟩,Z2235,Z3385⟩,⟨⟨Z615,Z4952,Z615,Z615⟩,⟨(R u93 Z1487 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2467,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1036 84),Z5432,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u100 Z1850 100),(R Z7762 u64 64),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u56 Z2790 56)⟩,⟨⟨Z332,Z4402,Z332,Z332⟩,⟨Z1200,Z5693,Z1200,Z1200⟩,(R u100 Z2074 100),(R u60 Z3072 60)⟩,⟨⟨Z525,Z4777,Z525,Z525⟩,⟨Z1374,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1374,Z1374⟩,(R u60 Z2258 60),Z3460⟩,⟨⟨(R Z750 u13 13),Z4980,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1565 29),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2512 113),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z5208,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1641,(R (R Z7456 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2553 113)⟩,⟨⟨(R u100 Z182 100),Z4198,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5510,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1871,(R Z2916 u61 61)⟩,⟨⟨Z389,Z4487,Z389,Z389⟩,⟨(R u93 Z1287 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2171,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z559,(R Z4830 u103 103),Z559,Z559⟩,⟨Z1414,Z7254,Z1414,Z1414⟩,(R u109 Z2318 109),Z3538⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z5236,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7480 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u14 Z249 14),Z4235,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1143,(R Z5561 u103 103),Z1143,Z1143⟩,(R u102 Z1968 102),(R u60 Z2961 60)⟩,⟨⟨(R u14 Z465 14),(R Z4627 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1329 u30 30),(R Z6868 u64 64),(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2210,Z3337⟩,⟨⟨Z585,Z4883,Z585,Z585⟩,⟨(R u84 Z1450 84),(R Z7341 u24 24),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2409 109),Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),(R Z5287 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1782,(R Z7662 u24 24),Z1782,Z1782⟩,(R u113 Z2720 113)⟩,⟨⟨Z308,Z4350,Z308,Z308⟩,⟨Z1181,Z5632,Z1181,Z1181⟩,Z2000,(R u127 Z3042 127)⟩,⟨⟨Z505,Z4739,Z505,Z505⟩,⟨Z1352,(R Z7030 u64 64),Z1352,Z1352⟩,Z2239,Z3412⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4958 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2482,Z3689⟩⟩,⟨⟨⟨Z152,Z4074,Z152,Z152⟩,⟨(R u84 Z1040 84),Z5438,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u100 Z1854 100),(R u56 Z2797 56)⟩,⟨⟨Z347,Z4425,Z347,Z347⟩,⟨(R u84 Z1232 84),Z5732,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u109 Z2115 109),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z534,Z4800,Z534,Z534⟩,⟨Z1382,(R Z7162 u64 64),Z1382,Z1382⟩,Z2272,Z3465⟩,⟨⟨(R Z772 u80 80),Z4986,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2518 113),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4997,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49)⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4089 u103 103),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u29 Z1057 29),(R Z5456 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u100 Z1860 100),(R u56 Z2841 56)⟩,⟨⟨(R Z352 u103 103),Z4442,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1241,(R Z5823 u103 103),Z1241,Z1241⟩,Z2133,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z543,Z4807,Z543,Z543⟩,⟨Z1389,(R (R Z7193 u16 16) u80 80),Z1389,Z1389⟩,Z2281,Z3496⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u84 Z922 84),Z5215,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1653 u80 80),(R (R Z7466 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2574⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4207,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1127,Z5521,Z1127,Z1127⟩,(R u102 Z1953 102),(R u113 Z2934 113)⟩,⟨⟨(R Z404 u80 80),(R Z4523 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,(R (R Z6716 u16 16) u80 80),Z1307,Z1307⟩,Z2180,Z3319⟩,⟨⟨Z564,(R Z4841 u103 103),Z564,Z564⟩,⟨(R u60 Z1423 60),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R u109 Z2328 109) u125 125),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z967 84),Z5247,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7486 u16 16) u80 80),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z270 u38 38),Z4318,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1148,(R Z5590 u103 103),Z1148,Z1148⟩,(R u102 Z1973 102),Z2992⟩,⟨⟨Z475,Z4650,Z475,Z475⟩,⟨Z1341,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1341,Z1341⟩,Z2215,Z3353⟩,⟨⟨Z594,Z4924,Z594,Z594⟩,⟨(R u29 Z1473 29),(R (R Z7407 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1028 84),Z5419,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u100 Z1800 100),(R Z7674 u24 24),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z317,Z4374,Z317,Z317⟩,⟨Z1190,Z5657,Z1190,Z1190⟩,Z2039,(R u60 Z3055 60)⟩,⟨⟨(R Z510 u78 78),Z4746,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1357,(R (R Z7073 u16 16) u80 80),Z1357,Z1357⟩,(R u60 Z2245 60),Z3434⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4967,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1531 93),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2505 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R Z7445 u16 16) u80 80),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u84 Z175 84),Z4095,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1077 93),(R Z5481 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u100 Z1864 100),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z360,Z4449,Z360,Z360⟩,⟨(R u29 Z1255 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2156,(R u127 Z3245 127)⟩,⟨⟨Z547,Z4815,Z547,Z547⟩,⟨Z1407,(R (R Z7199 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2302 45),Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5223,Z927,Z927⟩,⟨(R Z1657 u80 80),(R (R Z7471 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z218 u13 13),(R Z4222 u103 103),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1134,Z5527,Z1134,Z1134⟩,(R u102 Z1960 102),(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u65 Z434 65),Z4535,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1316,Z1316⟩,Z2185,Z3325⟩,⟨⟨Z569,(R Z4851 u103 103),Z569,Z569⟩,⟨(R u60 Z1432 60),(R (R Z7300 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2382,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4006,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z5253,Z979,Z979⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z7511 u24 24) u64 64),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z285,Z4341,Z285,Z285⟩,⟨(R Z1169 u24 24),(R Z5600 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1980,(R Z2997 u126 126)⟩,⟨⟨Z483,Z4656,Z483,Z483⟩,⟨Z1345,(R (R Z6939 u16 16) u80 80),Z1345,Z1345⟩,Z2224,Z3372⟩,⟨⟨(R Z612 u80 80),Z4930,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1033 84),Z5425,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u100 Z1847 100),(R (R Z7686 u24 24) u64 64),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u102 Z2779 102)⟩,⟨⟨Z328,Z4395,Z328,Z328⟩,⟨Z1197,(R Z5682 u103 103),Z1197,Z1197⟩,(R u102 (R u100 Z2067 100) 102),(R u60 Z3066 60)⟩,⟨⟨Z519,Z4772,Z519,Z519⟩,⟨Z1362,(R (R Z7077 u16 16) u80 80),Z1362,Z1362⟩,(R u60 Z2252 60),Z3455⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4973,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2509 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z5036,Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7451 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u84 Z179 84),Z4103,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1095,Z5489,Z1095,Z1095⟩,(R u100 Z1868 100),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4470,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1278,(R (R Z6318 u16 16) u80 80),Z1278,Z1278⟩,Z2164,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z555,Z4821,Z555,Z555⟩,⟨Z1411,(R Z7235 u24 24),Z1411,Z1411⟩,(R u109 Z2314 109),Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z953,Z5229,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z233 65),Z4227,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,Z5537,Z1139,Z1139⟩,(R u102 Z1965 102),(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z455,(R Z4623 u103 103),Z455,Z455⟩,⟨Z1323,(R (R Z6791 u16 16) u80 80),Z1323,Z1323⟩,Z2189,Z3331⟩,⟨⟨Z579,(R Z4876 u103 103),Z579,Z579⟩,⟨(R u84 Z1444 84),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2393 45),Z3594⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),Z5263,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1755 102),(R (R Z7651 u24 24) u64 64),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z294 u78 78),Z4345,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1173 u24 24),(R Z5625 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1987,(R u60 Z3009 60)⟩,⟨⟨Z499,Z4736,Z499,Z499⟩,⟨Z1349,(R (R Z6944 u16 16) u80 80),Z1349,Z1349⟩,Z2236,Z3393⟩,⟨⟨(R Z616 u80 80),Z4953,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2469,Z3651⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨(R u84 Z1037 84),(R Z5435 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u100 Z1851 100),(R Z7816 u64 64),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u56 Z2791 56)⟩,⟨⟨Z334,Z4403,Z334,Z334⟩,⟨(R u84 Z1228 84),(R Z5725 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2083,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z529,Z4778,Z529,Z529⟩,⟨Z1375,(R (R Z7117 u24 24) u64 64),Z1375,Z1375⟩,(R u60 Z2261 60),Z3462⟩,⟨⟨Z767,(R Z4983 u103 103),Z767,Z767⟩,⟨(R u29 Z1567 29),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2514 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z5209,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1643,(R (R Z7459 u16 16) u80 80),Z1643,Z1643⟩,(R u113 Z2555 113)⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4201,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5513 u103 103),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R u45 Z1885 45),(R u113 Z2921 113)⟩,⟨⟨(R Z400 u80 80),Z4495,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2174,(R u127 Z3300 127)⟩,⟨⟨Z560,Z4831,Z560,Z560⟩,⟨Z1416,Z7262,Z1416,Z1416⟩,(R u109 Z2319 109),Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R Z5239 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7481 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u14 Z255 14),Z4236,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1144,Z5566,Z1144,Z1144⟩,(R u102 Z1969 102),(R u60 Z2962 60)⟩,⟨⟨(R u14 Z466 14),(R Z4628 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1330 u30 30),(R (R Z6902 u16 16) u80 80),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2211,Z3339⟩,⟨⟨(R Z588 u16 16),Z4884,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1451,(R Z7382 u64 64),Z1451,Z1451⟩,(R u127 (R u109 Z2411 109) 127),Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1024 84),Z5292,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1783,(R Z7663 u24 24),Z1783,Z1783⟩,(R Z2731 u125 125)⟩,⟨⟨Z309,Z4351,Z309,Z309⟩,⟨Z1183,Z5633,Z1183,Z1183⟩,Z2001,(R u127 Z3043 127)⟩,⟨⟨(R Z506 u78 78),Z4740,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,(R (R Z7053 u16 16) u80 80),Z1353,Z1353⟩,Z2240,Z3415⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4959,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2483 u80 80),Z3691⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4075,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1041 84),Z5443,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u100 Z1855 100),Z2803⟩,⟨⟨(R Z348 u103 103),Z4426,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u84 Z1233 84),Z5733,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u109 Z2116 109),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z536,Z4801,Z536,Z536⟩,⟨Z1383,(R Z7166 u64 64),Z1383,Z1383⟩,(R u100 Z2273 100),Z3467⟩,⟨⟨(R Z773 u80 80),Z4991,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7437 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2519 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5004 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2526 49)⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4091 u103 103),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1065,Z5457,Z1065,Z1065⟩,(R u100 Z1861 100),(R u56 Z2843 56)⟩,⟨⟨Z353,Z4443,Z353,Z353⟩,⟨(R u84 Z1244 84),Z5838,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2136,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨Z544,Z4808,Z544,Z544⟩,⟨Z1396,(R (R Z7195 u16 16) u80 80),Z1396,Z1396⟩,(R u100 Z2283 100),Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z5216,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1654,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1654,Z1654⟩,(R u49 Z2576 49)⟩,⟨⟨Z194,Z4209,Z194,Z194⟩,⟨Z1128,(R Z5524 u103 103),Z1128,Z1128⟩,(R u102 Z1954 102),(R u113 Z2939 113)⟩,⟨⟨(R Z405 u80 80),Z4527,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1309,(R (R Z6733 u16 16) u80 80),Z1309,Z1309⟩,Z2182,Z3320⟩,⟨⟨Z565,Z4842,Z565,Z565⟩,⟨Z1425,(R (R Z7296 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2356 109),Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z968 84),(R Z5250 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2617 113)⟩,⟨⟨Z276,Z4322,Z276,Z276⟩,⟨Z1160,Z5591,Z1160,Z1160⟩,(R u102 Z1974 102),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u14 Z476 14),Z4651,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1342,(R (R Z6935 u16 16) u80 80),Z1342,Z1342⟩,Z2219,Z3357⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2435,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1029 84),Z5420,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1817 u103 103),(R (R Z7677 u24 24) u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z318,Z4378,Z318,Z318⟩,⟨Z1193,Z5658,Z1193,Z1193⟩,(R u56 Z2040 56),(R u60 Z3056 60)⟩,⟨⟨(R Z511 u78 78),Z4769,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(R (R Z7074 u16 16) u80 80),Z1358,Z1358⟩,Z2246,Z3451⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4968,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,(R u113 Z2506 113),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5029 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z7448 u16 16) u80 80),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u100 Z176 100),Z4096,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1082 93),(R Z5482 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u100 Z1865 100),(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨Z366,Z4450,Z366,Z366⟩,⟨(R u29 Z1266 29),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R Z2157 u46 46),(R u127 Z3246 127)⟩,⟨⟨Z548,(R Z4818 u103 103),Z548,Z548⟩,⟨Z1408,(R (R Z7200 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2306 45),Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,Z5224,Z929,Z929⟩,⟨(R Z1658 u80 80),(R (R Z7472 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z221 65),(R Z4223 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,(R Z5534 u103 103),Z1135,Z1135⟩,(R u102 Z1962 102),(R u60 Z2950 60)⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R (R Z6782 u16 16) u80 80),Z1317,Z1317⟩,Z2186,Z3326⟩,⟨⟨Z573,Z4852,Z573,Z573⟩,⟨Z1440,(R (R Z7302 u16 16) u80 80),Z1440,Z1440⟩,(R u45 Z2383 45),Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4018 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,(R Z5260 u103 103),Z988,Z988⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z7638 u24 24),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u100 (R u84 Z2664 84) 100)⟩,⟨⟨(R u102 Z286 102),Z4342,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1170 u24 24),Z5601,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1981,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z488,Z4675,Z488,Z488⟩,⟨Z1346,(R (R Z6940 u16 16) u80 80),Z1346,Z1346⟩,Z2225,Z3375⟩,⟨⟨(R Z613 u80 80),Z4931,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1034 84),Z5426,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u100 Z1848 100),(R Z7717 u64 64),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z329,Z4397,Z329,Z329⟩,⟨Z1198,Z5687,Z1198,Z1198⟩,(R u102 (R u100 Z2069 100) 102),(R u60 Z3067 60)⟩,⟨⟨Z522,Z4773,Z522,Z522⟩,⟨Z1368,(R (R Z7078 u16 16) u80 80),Z1368,Z1368⟩,(R u60 Z2254 60),Z3456⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4974,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2510 113),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),Z5037,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u100 Z180 100),Z4104,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1101,Z5494,Z1101,Z1101⟩,(R u100 Z1869 100),Z2893⟩,⟨⟨Z382,(R Z4483 u103 103),Z382,Z382⟩,⟨(R u93 Z1281 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2165,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z556,Z4826,Z556,Z556⟩,⟨Z1412,Z7245,Z1412,Z1412⟩,(R u109 Z2315 109),Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,Z5230,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2603 113)⟩,⟨⟨Z244,Z4231,Z244,Z244⟩,⟨Z1141,(R Z5559 u103 103),Z1141,Z1141⟩,(R u102 Z1966 102),(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z459,(R Z4624 u103 103),Z459,Z459⟩,⟨Z1327,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1327,Z1327⟩,Z2198,Z3333⟩,⟨⟨Z580,(R Z4877 u103 103),Z580,Z580⟩,⟨Z1445,(R Z7332 u24 24),Z1445,Z1445⟩,(R u45 Z2395 45),Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),(R Z5285 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1756 102),(R (R Z7659 u24 24) u64 64),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2713 113)⟩,⟨⟨Z300,Z4346,Z300,Z300⟩,⟨Z1178,(R Z5626 u103 103),Z1178,Z1178⟩,Z1998,(R u127 Z3037 127)⟩,⟨⟨Z500,Z4737,Z500,Z500⟩,⟨Z1350,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1350,Z1350⟩,Z2237,Z3395⟩,⟨⟨(R Z617 u80 80),Z4954,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2475,Z3665⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,⟨(R u84 Z1038 84),Z5436,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u100 Z1852 100),(R Z7847 u64 64),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u56 Z2793 56)⟩,⟨⟨Z340,Z4421,Z340,Z340⟩,⟨Z1229,(R Z5726 u103 103),Z1229,Z1229⟩,(R u45 Z2084 45),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z530,Z4779,Z530,Z530⟩,⟨Z1380,(R Z7127 u64 64),Z1380,Z1380⟩,Z2269,Z3463⟩,⟨⟨Z768,Z4984,Z768,Z768⟩,⟨(R u93 Z1580 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2515 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z5210,Z908,Z908⟩,⟨Z1645,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1645,Z1645⟩,(R u113 Z2556 113)⟩,⟨⟨(R u84 Z184 84),Z4202,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5514,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R Z1894 u38 38),(R u113 Z2927 113)⟩,⟨⟨(R Z401 u80 80),Z4496,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2176,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z561,Z4832,Z561,Z561⟩,⟨(R u60 Z1417 60),Z7269,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2322 109),Z3542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z5240,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u14 Z258 14),Z4313,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1145,Z5567,Z1145,Z1145⟩,(R u102 Z1970 102),(R u62 Z2964 62)⟩,⟨⟨(R u14 Z470 14),(R Z4630 u103 103),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1333 u30 30),Z6907,(R Z1333 u30 30),(R Z1333 u30 30)⟩,Z2212,Z3341⟩,⟨⟨Z589,Z4889,Z589,Z589⟩,⟨(R u84 Z1453 84),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2412 109),Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1025 84),Z5293,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1788 u36 36),(R (R Z7666 u24 24) u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2734⟩,⟨⟨Z310,Z4352,Z310,Z310⟩,⟨Z1184,Z5638,Z1184,Z1184⟩,Z2002,(R u127 Z3044 127)⟩,⟨⟨(R Z507 u78 78),(R Z4743 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1354,(R (R Z7068 u16 16) u80 80),Z1354,Z1354⟩,Z2241,Z3417⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4960,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2484 u80 80),Z3708⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4077,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1042,Z5447,Z1042,Z1042⟩,(R u100 Z1856 100),(R u127 Z2828 127)⟩,⟨⟨(R Z349 u103 103),(R Z4437 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1235,Z5738,Z1235,Z1235⟩,(R u109 Z2121 109),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z539,Z4802,Z539,Z539⟩,⟨Z1384,(R Z7169 u64 64),Z1384,Z1384⟩,Z2275,Z3488⟩,⟨⟨(R Z774 u80 80),(R Z4994 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2521 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5005,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u84 Z173 84),(R Z4092 u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u100 Z1862 100),(R u56 Z2846 56)⟩,⟨⟨Z354,Z4444,Z354,Z354⟩,⟨(R Z1251 u120 120),(R (R Z6042 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2151,(R u127 Z3242 127)⟩,⟨⟨Z545,Z4813,Z545,Z545⟩,⟨Z1402,(R (R Z7197 u16 16) u80 80),Z1402,Z1402⟩,(R u100 Z2286 100),Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z924 84),Z5217,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1655 u80 80),(R (R Z7468 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u1 Z195 1),Z4210,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,Z5525,Z1131,Z1131⟩,(R u102 Z1956 102),(R Z2942 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4533,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z6761,Z1311,Z1311⟩,Z2183,Z3321⟩,⟨⟨Z567,Z4843,Z567,Z567⟩,⟨(R u60 Z1426 60),(R (R Z7298 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u102 Z2357 102) 109),Z3570⟩⟩,⟨⟨⟨Z87,Z3998,Z87,Z87⟩,⟨(R u84 Z969 84),Z5251,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1736 u36 36),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2628⟩,⟨⟨(R u102 Z277 102),Z4326,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1161,Z5592,Z1161,Z1161⟩,(R u102 Z1975 102),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u14 Z477 14),Z4654,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1343,(R (R Z6936 u16 16) u80 80),Z1343,Z1343⟩,Z2222,Z3359⟩,⟨⟨Z600,Z4926,Z600,Z600⟩,⟨(R u29 Z1477 29),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2456 u46 46) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1030 84),(R Z5423 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1845 100),(R Z7678 u24 24),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 Z2752 62)⟩,⟨⟨Z320,(R Z4390 u103 103),Z320,Z320⟩,⟨Z1195,(R Z5680 u103 103),Z1195,Z1195⟩,(R u56 Z2050 56),(R u60 Z3060 60)⟩,⟨⟨Z512,Z4770,Z512,Z512⟩,⟨Z1359,(R (R Z7075 u16 16) u80 80),Z1359,Z1359⟩,(R u60 Z2248 60),Z3452⟩,⟨⟨Z724,(R Z4971 u103 103),Z724,Z724⟩,⟨Z1553,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1553,Z1553⟩,(R u113 Z2507 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5030 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z7449 u16 16) u80 80),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4097,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u93 Z1083 93),(R Z5483 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u100 Z1866 100),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4451,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1267 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2159 u46 46),(R u127 Z3254 127)⟩,⟨⟨Z550,Z4819,Z550,Z550⟩,⟨Z1409,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1409,Z1409⟩,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z5227 u103 103),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z226 65),(R Z4224 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1136,Z5535,Z1136,Z1136⟩,(R u102 Z1963 102),(R u62 Z2952 62)⟩,⟨⟨(R u65 Z446 65),(R Z4621 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R (R Z6788 u16 16) u80 80),Z1321,Z1321⟩,Z2187,Z3327⟩,⟨⟨Z574,Z4853,Z574,Z574⟩,⟨(R u84 Z1441 84),(R (R Z7303 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2384 45),Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),Z5261,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z1752 100),(R Z7640 u24 24),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u100 (R u84 Z2670 84) 100)⟩,⟨⟨(R u102 Z289 102),Z4343,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1171 u24 24),Z5602,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1983,Z2999⟩,⟨⟨Z489,Z4676,Z489,Z489⟩,⟨Z1347,(R (R Z6941 u16 16) u80 80),Z1347,Z1347⟩,Z2231,Z3378⟩,⟨⟨(R Z614 u80 80),Z4932,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1035 84),Z5431,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u100 Z1849 100),(R Z7731 u64 64),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2787⟩,⟨⟨Z331,Z4398,Z331,Z331⟩,⟨Z1199,Z5688,Z1199,Z1199⟩,(R u102 Z2071 102),(R u60 Z3068 60)⟩,⟨⟨Z524,(R Z4776 u103 103),Z524,Z524⟩,⟨Z1369,(R (R Z7080 u16 16) u80 80),Z1369,Z1369⟩,Z2255,Z3458⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4979,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2511 113),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),Z5042,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1639,(R (R Z7455 u16 16) u80 80),Z1639,Z1639⟩,(R u113 Z2552 113)⟩,⟨⟨(R u84 Z181 84),Z4194,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,Z5509,Z1114,Z1114⟩,(R u100 Z1870 100),(R u49 Z2913 49)⟩,⟨⟨Z385,Z4486,Z385,Z385⟩,⟨(R u93 Z1286 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2170,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z557,Z4827,Z557,Z557⟩,⟨Z1413,(R Z7247 u64 64),Z1413,Z1413⟩,(R u109 Z2317 109),Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z955,Z5235,Z955,Z955⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7479 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2604 113)⟩,⟨⟨Z247,Z4234,Z247,Z247⟩,⟨Z1142,(R Z5560 u103 103),Z1142,Z1142⟩,(R u102 Z1967 102),(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u14 Z460 14),(R Z4625 u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1328 u30 30),(R (R Z6828 u24 24) u64 64),(R Z1328 u30 30),(R Z1328 u30 30)⟩,Z2209,Z3335⟩,⟨⟨Z581,(R Z4878 u103 103),Z581,Z581⟩,⟨(R u84 Z1447 84),(R Z7338 u24 24),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2397 45),Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4025,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),(R Z5286 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,(R Z7661 u24 24),Z1765,Z1765⟩,(R u113 Z2719 113)⟩,⟨⟨Z306,Z4349,Z306,Z306⟩,⟨Z1180,(R Z5627 u103 103),Z1180,Z1180⟩,Z1999,(R u127 Z3038 127)⟩,⟨⟨Z501,Z4738,Z501,Z501⟩,⟨Z1351,(R Z6971 u24 24),Z1351,Z1351⟩,Z2238,Z3399⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4955,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2478,Z3680⟩⟩,⟨⟨⟨Z146,Z4073,Z146,Z146⟩,⟨(R u84 Z1039 84),Z5437,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u100 Z1853 100),(R u56 Z2794 56)⟩,⟨⟨Z343,Z4422,Z343,Z343⟩,⟨Z1230,(R Z5727 u103 103),Z1230,Z1230⟩,(R u109 Z2110 109),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z531,Z4799,Z531,Z531⟩,⟨Z1381,(R Z7151 u64 64),Z1381,Z1381⟩,(R u100 Z2270 100),Z3464⟩,⟨⟨(R Z771 u80 80),Z4985,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2517 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z5211,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1647,(R (R Z7462 u16 16) u80 80),Z1647,Z1647⟩,(R u113 Z2557 113)⟩,⟨⟨(R u100 Z185 100),Z4203,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1124,Z5515,Z1124,Z1124⟩,(R u109 (R u102 Z1905 102) 109),(R u113 Z2928 113)⟩,⟨⟨Z402,(R Z4521 u103 103),Z402,Z402⟩,⟨(R u93 Z1299 93),(R Z6450 u24 24),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2177,Z3317⟩,⟨⟨Z562,Z4833,Z562,Z562⟩,⟨Z1419,(R Z7277 u64 64),Z1419,Z1419⟩,(R u109 Z2324 109),Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z5241,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,(R (R Z7484 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2614 113)⟩,⟨⟨(R u14 Z261 14),Z4314,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1146,Z5572,Z1146,Z1146⟩,(R u102 Z1971 102),(R u62 Z2965 62)⟩,⟨⟨(R u14 Z471 14),(R Z4631 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1335,(R (R Z6932 u16 16) u80 80),Z1335,Z1335⟩,Z2213,Z3351⟩,⟨⟨(R Z590 u16 16),Z4922,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1456 84),(R (R Z7400 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u127 (R u109 Z2420 109) 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1026 84),Z5298,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1789 u36 36),(R (R Z7672 u24 24) u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z314,Z4369,Z314,Z314⟩,⟨Z1186,(R Z5655 u103 103),Z1186,Z1186⟩,Z2030,(R Z3049 u124 124)⟩,⟨⟨(R Z508 u78 78),Z4744,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1355,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1355,Z1355⟩,Z2242,Z3418⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4961,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1527 93),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2485 u80 80),Z3710⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4078,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u29 Z1044 29),Z5448,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u100 Z1858 100),(R u127 Z2831 127)⟩,⟨⟨(R Z350 u103 103),(R Z4438 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u84 Z1238 84),(R Z5817 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u109 Z2122 109),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z541,(R Z4805 u103 103),Z541,Z541⟩,⟨Z1385,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1385,Z1385⟩,(R u100 Z2277 100),Z3489⟩,⟨⟨Z776,Z4995,Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2522,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27728 ok27728)
