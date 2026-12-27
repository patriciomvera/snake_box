import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 7896026202248525037592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581245) (lf 13959806990) (lf 1581245) (lf 1581245)) (lf 15906676901)) (node (node (lf 9740205143287027277828) (lf 1008913529116033048) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044936279761125512) (lf 8265060166213724373022) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127008023060679) (lf 15570960488) (lf 127008023060679) (lf 127008023060679)) (lf 16577896691)) (node (node (lf 96216999387275) (lf 918839882200645667) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 7379517383576880857140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123159329702032) (lf 2105569)) (node (node (lf 47830836387863) (lf 6715425569931664982032) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 10403020812) (lf 135802102669479) (lf 135802102669479)) (lf 1810635) (lf 3457327))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 963853888912998424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 91269531746326) (lf 12819292319) (lf 12819292319)) (lf 16577781927)) (node (node (lf 5033287691) (lf 963857187447791646) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 7896017206044386557996) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 1062950678941237304) (lf 114912455614661) (lf 114912455614661)) (lf 2023543)) (node (node (lf 149534722342920) (lf 1008916280780783688) (lf 149534722342920) (lf 149534722342920)) (node (lf 12148170899) (lf 954862082686828596) (lf 12148170899) (lf 12148170899)) (lf 134704470319301) (lf 3547567)) (node (node (lf 118207768879239) (lf 8265006115321614434320) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 16510050422) (lf 35737953558553) (lf 35737953558553)) (lf 6510338127) (lf 3440955))) (node (node (node (lf 13221568645) (lf 878300893047848976) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 7379481342685233922078) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 13960003622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1071986469458493610)) (node (node (lf 3020005381) (lf 1008900880973979692) (lf 3020005381) (lf 3020005381)) (node (lf 130304812884133) (lf 963864884029276204) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 1153049061244076102) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 974905)) (node (node (lf 12013707411) (lf 1008923970718318659) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1008906378532208694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 103367511432038389123694614) (lf 3211543)) (node (node (lf 31337759301641) (lf 7379409281792660979736) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 11812274184) (lf 12416622745) (lf 12416622745)) (lf 843877) (lf 3162439))) (node (node (node (lf 4764917767) (lf 783715955561054232) (lf 4764917767) (lf 4764917767)) (node (lf 12416589991) (lf 819741998834958366) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 13960151096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960495)) (node (node (lf 1171471) (lf 864790088998453300) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 7379562416274619760686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8117504253868195217548) (lf 140753864851644)) (node (node (lf 99516071190675) (lf 7379409277394614468624) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 712729) (lf 3195173)) (node (node (lf 1269899) (lf 6715398552731947221016) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 11812306956) (lf 1564851) (lf 1564851)) (lf 1990819) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 864774696573861912) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 135249460641806) (lf 1564735) (lf 1564735)) (lf 7047274535)) (node (node (lf 110511187370119) (lf 819744752982736926) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154485291) (lf 7896161313535881281566) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 2097360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108019665060905138)) (node (node (lf 96217938911371) (lf 954868679756480547) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460911) (lf 8264961099116549947444) (lf 12953460911) (lf 12953460911)) (lf 14430150867) (lf 3162371)) (node (node (lf 30238650327047) (lf 7896017190651223769104) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 10403102742) (lf 135801968418967) (lf 135801968418967)) (lf 1826971) (lf 3391797))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 8265105198911463276568) (lf 11611185285) (lf 11611185285)) (node (lf 1564831) (lf 134150485868566) (lf 1564831) (lf 1564831)) (lf 860261)) (node (node (lf 11476787339) (lf 1008893184392585246) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 7896026213243641315372) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 140749837828152) (lf 128106595147913) (lf 128106595147913)) (lf 13798700558169410289718)) (node (node (lf 97316511015049) (lf 117653516173379) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308920467) (lf 8265105214304626065460) (lf 16308920467) (lf 16308920467)) (lf 1098999269653364932) (lf 3293449)) (node (node (lf 100615985488007) (lf 8265060158517142978576) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 101166881923128) (lf 4362543157) (lf 4362543157)) (lf 6375989279) (lf 3350935))) (node (node (node (lf 11074183301) (lf 954842291477176336) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 7895990176750040891422) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620096901296) (lf 12349472824) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7315693613)) (node (node (lf 95117487743115) (lf 864786796906020910) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 8265105209906579554348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1495237412451287052) (lf 860217)) (node (node (lf 7748434236364146507923) (lf 6420151563962208682000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 900825483825446976) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951430) (lf 3391773)) (node (node (lf 3825410069) (lf 7895918115857467949080) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 135249057988616) (lf 499755) (lf 499755)) (lf 1925349) (lf 3375437))) (node (node (node (lf 10134610055) (lf 864774695835664408) (lf 10134610055) (lf 10134610055)) (node (lf 12416589989) (lf 7379562407478526738462) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 134152767569976) (lf 112713432342661) (lf 112713432342661)) (lf 16040911023)) (node (node (lf 43432789811215) (lf 963869282075697204) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155303) (lf 7896071250339426730030) (lf 105015240155303) (lf 105015240155303)) (lf 8707854109071898083468) (lf 17249001711)) (node (node (lf 117108257235077) (lf 8264852992934283558928) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 8265096218100487585864) (lf 31339772698647) (lf 31339772698647)) (lf 696393) (lf 3326245)) (node (node (lf 19059408908) (lf 7822203197156533583896) (lf 19059408908) (lf 19059408908)) (node (lf 1466523) (lf 13959790604) (lf 1466523) (lf 1466523)) (lf 7047258149) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 900803493592891416) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 11812372500) (lf 4228309039) (lf 4228309039)) (lf 6912794663)) (node (node (lf 10268778629) (lf 864777994370547742) (lf 10268778629) (lf 10268778629)) (node (lf 15772000427) (lf 6715398563727063498796) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 135255768875116) (lf 57729259987013) (lf 57729259987013)) (lf 13724904574675183108148)) (node (node (lf 783705509597364358) (lf 963875879145463872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686289) (lf 7822284277342989189172) (lf 11879686289) (lf 11879686289)) (lf 14430134419) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 7822239221555506102288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 12349038648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999920077649821850) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 7084324430306089467934) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 11812503588) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 128108541542600)) (node (node (lf 1155085) (lf 878300894926897196) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 864785691690139692) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747652) (lf 17181573296) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577781943)) (node (node (lf 114910844559501) (lf 123151745400899) (lf 114910844559501) (lf 114910844559501)) (node (lf 29140480991253) (lf 7822284278442500816950) (lf 29140480991253) (lf 29140480991253)) (lf 9003002017000365523092) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 7896161305839299887120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 891820488761327684) (lf 106115288719541) (lf 106115288719541)) (lf 14967038111) (lf 3473729))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 7379508364282998194206) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 15570698344) (lf 680003) (lf 680003)) (lf 15906726061)) (node (node (lf 112709673787525) (lf 107214061289518) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 7896017207143898185774) (lf 25841409253391) (lf 25841409253391)) (lf 114912724082885) (lf 17248985325)) (node (node (lf 5704425491) (lf 7526956208386795044880) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025317) (lf 918839882334961728) (lf 134702591025317) (lf 134702591025317)) (lf 1108007568553853078) (lf 3522845)) (node (node (lf 828746454143238280) (lf 6715389545532692463640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007679) (lf 7305793433487435923464) (lf 1007679) (lf 1007679)) (lf 1925351) (lf 3539277))) (node (node (node (lf 13355901063) (lf 107212584894488) (lf 13355901063) (lf 13355901063)) (node (lf 15637880997) (lf 7896071241543333707806) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 13960249412) (lf 117111747289221) (lf 117111747289221)) (lf 202317522370664)) (node (node (lf 43433863536651) (lf 864791194952532022) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403384971431) (lf 7896125293534955274286) (lf 131403384971431) (lf 131403384971431)) (lf 12322920480632667160590) (lf 17248936127)) (node (node (lf 954846693886673028) (lf 8264916043329066860560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65424633258023) (lf 1008918473160114252) (lf 65424633258023) (lf 65424633258023)) (lf 598041) (lf 3326247)) (node (node (lf 1288081172555022350) (lf 7084360455804573614104) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575925) (lf 17181016076) (lf 4362575925) (lf 4362575925)) (lf 7852564517) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 7822338305145354944536) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575599) (lf 828759098391986196) (lf 12953575599) (lf 12953575599)) (lf 16577847527)) (node (node (lf 13490069641) (lf 86866653634590) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 8264925065921484406828) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 135256305746036) (lf 7047028805) (lf 7047028805)) (lf 16443547829)) (node (node (lf 1187857) (lf 1008913531800387648) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8265042163909842763828) (lf 1466419) (lf 1466419)) (lf 7852433477) (lf 3350935)) (node (node (lf 87421443301511) (lf 7527136352371890192400) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 1704091) (lf 1515577) (lf 1515577)) (lf 1810645) (lf 3522871))) (node (node (node (lf 4630683653) (lf 774708755769425936) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 17181212708) (lf 141300197744817) (lf 141300197744817)) (lf 15906726059)) (node (node (lf 1140957189) (lf 94568939372588) (lf 1140957189) (lf 1140957189)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9002902928456405270596) (lf 1663051) (lf 1663051)) (lf 7986913385)) (node (node (lf 936845489248239752) (lf 1008922871206674467) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 7896125297933001785398) (lf 64325255864357) (lf 64325255864357)) (lf 5839052823) (lf 3490065)) (node (node (lf 7896026205551422750854) (lf 6420178589958019465240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 76974940848136) (lf 106115288719513) (lf 106115288719513)) (lf 141302345490641) (lf 3178821))) (node (node (node (lf 4764803079) (lf 734173610880778264) (lf 4764803079) (lf 4764803079)) (node (lf 11879637157) (lf 7896017198347805163550) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 16510222454) (lf 1728707) (lf 1728707)) (lf 130307497500845)) (node (node (lf 918813498284261508) (lf 1008901980485607470) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328850567594852390) (lf 819750794927980590) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 130306155323589) (lf 17248919741)) (node (node (lf 3556941829) (lf 8264825971336519286800) (lf 3556941829) (lf 3556941829)) (node (lf 6936804533563976614036) (lf 954868679756595264) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5839167513) (lf 3473695)) (node (node (lf 101165338640520) (lf 7822194189957278826520) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 9076897037348888281096) (lf 1564861) (lf 1564861)) (lf 1990891) (lf 3457359))) (node (node (node (lf 9739988966106397196292) (lf 963877532842246168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880969) (lf 8265042151815214858270) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 127556637229126) (lf 1630279) (lf 1630279)) (lf 24696946792)) (node (node (lf 43433863667727) (lf 1008906378532012067) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 7896161322331974303790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123709085556881) (lf 140753999085758)) (node (node (lf 954862087250813060) (lf 783705505234534416) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 1008922871206674510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1007691) (lf 3506477)) (node (node (lf 105014031999119) (lf 8264952076524132401176) (lf 105014031999119) (lf 105014031999119)) (node (lf 499765) (lf 91268994875406) (lf 499765) (lf 499765)) (lf 15638241477) (lf 3473761))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 548869) (lf 548869)) (node (lf 999903581552459918) (lf 8264961083723387158552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 127552879132686) (lf 12685058221) (lf 12685058221)) (lf 16443547845)) (node (node (lf 9731907719) (lf 774708756708950046) (lf 9731907719) (lf 9731907719)) (node (lf 1044936280432230536) (lf 954849988058923038) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 118210990497927) (lf 15973613678) (lf 118210990497927) (lf 118210990497927)) (lf 16443662515)) (node (node (lf 87420906365063) (lf 918839888039215168) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702701) (lf 7527091336166825705524) (lf 11879702701) (lf 11879702701)) (lf 1728595) (lf 2105537)) (node (node (lf 47832447000599) (lf 7084360451406527102992) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 96766419492876) (lf 135802102669463) (lf 135802102669463)) (lf 1810587) (lf 3506479))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1008889885857792024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564855) (lf 11812388886) (lf 1564855) (lf 1564855)) (lf 15503777959)) (node (node (lf 9597722763) (lf 963877533244899358) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 8264952087519248678956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 1071957878195994680) (lf 128106595147973) (lf 128106595147973)) (lf 7986896951)) (node (node (lf 149534722326536) (lf 1008918473160097859) (lf 149534722326536) (lf 149534722326536)) (node (lf 16308936883) (lf 963869282075787316) (lf 16308936883) (lf 16308936883)) (lf 117112149942421) (lf 3383707)) (node (node (lf 118209782161559) (lf 7822320286348798918672) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 16509788278) (lf 4362543159) (lf 4362543159)) (lf 6510338079) (lf 3473723))) (node (node (node (lf 10000375941) (lf 819744752043212816) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7527055295275178770462) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 127554489745446) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941613)) (node (node (lf 5167489029) (lf 1008913530458210348) (lf 5167489029) (lf 5167489029)) (node (lf 6936768500368374268044) (lf 1008900880974069804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 140753461969006) (lf 1679437) (lf 1679437)) (lf 958569)) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 8265096208204882935862) (lf 101716973740197) (lf 101716973740197)) (lf 118211661586583) (lf 3277079)) (node (node (lf 1677910025) (lf 7526983234382605828120) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 101164197019656) (lf 12953526425) (lf 12953526425)) (lf 843843) (lf 3211591))) (node (node (node (lf 4765048839) (lf 810737553325326360) (lf 4765048839) (lf 4765048839)) (node (lf 15637815463) (lf 7822239229252087496734) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115941660810297348) (lf 127555697705016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927727)) (node (node (lf 43431850270731) (lf 878307492533633076) (lf 43431850270731) (lf 43431850270731)) (node (lf 97318524510375) (lf 7527136368864564609070) (lf 97318524510375) (lf 97318524510375)) (lf 8707800064226900869260) (lf 140753864720572)) (node (node (lf 117108257235091) (lf 711647911196475408) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 8265105220901695832128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510256201) (lf 3227941)) (node (node (lf 156134677839884) (lf 7084333434206809341976) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564843) (lf 101164465455116) (lf 1564843) (lf 1564843)) (lf 8929278100447367282850) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 17181032462) (lf 4362592311) (lf 4362592311)) (lf 7449927719)) (node (node (lf 84122371432581) (lf 819741998096760862) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181033515) (lf 8265096195010743402526) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 134155988795496) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007157)) (node (node (lf 96217938911367) (lf 954868679756505152) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702673) (lf 7379562419573154644020) (lf 11879702673) (lf 11879702673)) (lf 16309199059) (lf 3187075)) (node (node (lf 47832447049751) (lf 8264952072126085890064) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 10067337238) (lf 135801968320663) (lf 135801968320663)) (lf 1728715) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 6420241643651337650206) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 135249997512726) (lf 1581121) (lf 1581121)) (lf 860233)) (node (node (lf 13624270987) (lf 1008913529518686238) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 8264961094718503436332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035269) (lf 127557308907624) (lf 128107132035269) (lf 128107132035269)) (lf 16577880279)) (node (node (lf 114908697059465) (lf 117660831105102) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 7379562420672666271798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 990909030104334484) (lf 3326217)) (node (node (lf 118208171532423) (lf 954842291477528592) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 127555160989800) (lf 3825639449) (lf 3825639449)) (lf 1843423) (lf 3375425))) (node (node (node (lf 13221666949) (lf 954870333050617872) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 8264925058224903012382) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 13154779204) (lf 565315) (lf 565315)) (lf 7315497005)) (node (node (lf 112709673787531) (lf 864786790463569966) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7084360467899201519662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1495254455082893324) (lf 1693418338862825528)) (node (node (lf 1220629) (lf 6641512492847125954576) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 7822320312737077985344) (lf 134702322573477) (lf 134702322573477)) (lf 999917328870719638) (lf 3440925)) (node (node (lf 3825410057) (lf 8264852997332330070040) (lf 3825410057) (lf 3825410057)) (node (lf 1007677) (lf 17180983304) (lf 1007677) (lf 1007677)) (lf 1990885) (lf 3391821))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 11879620745) (lf 7527136360068471586846) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 135252279214136) (lf 125908377215173) (lf 125908377215173)) (lf 131407344877742)) (node (node (lf 43433863553039) (lf 1008905283517022260) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524477583) (lf 8265006131814288850990) (lf 97318524477583) (lf 97318524477583)) (lf 61028197523471) (lf 17249001695)) (node (node (lf 117110136316053) (lf 7084324422609508073488) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 8265105225299742343240) (lf 65424767508519) (lf 65424767508519)) (lf 696345) (lf 3162407)) (node (node (lf 156134677839884) (lf 7895990173451506008088) (lf 156134677839884) (lf 156134677839884)) (node (lf 1400987) (lf 127552744914956) (lf 1400987) (lf 1400987)) (lf 7315693637) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 7822320290746845429784) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 101165002326036) (lf 4228309023) (lf 4228309023)) (lf 16040927463)) (node (node (lf 110511187370117) (lf 878307491057238046) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452171) (lf 7084333445201925619756) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 17181802604) (lf 7047028807) (lf 7047028807)) (lf 16443662549)) (node (node (lf 783713206245908618) (lf 1008911876090232867) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751766673) (lf 7896071253637961613364) (lf 106114751766673) (lf 106114751766673)) (lf 8929188018558074372242) (lf 3260675)) (node (node (lf 87421443301523) (lf 7896026197850478526480) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 13154345028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305037) (lf 3408183))) (node (node (node (lf 2483134469) (lf 734170311808974864) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 774706002561171486) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 101166076067876) (lf 175926223028284) (lf 175926223028284)) (lf 7315742763)) (node (node (lf 1140957195) (lf 819749701120606252) (lf 1140957195) (lf 1140957195)) (node (lf 130304007577771) (lf 7822284272944942678060) (lf 130304007577771) (lf 130304007577771)) (node (lf 936859236700815496) (lf 1108013063494090856) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577650871)) (node (node (lf 792713258540826760) (lf 123158389325902) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 7896071254737473241142) (lf 64324987412517) (lf 64324987412517)) (lf 1098999269653250196) (lf 3375377)) (node (node (lf 7896026205551489900690) (lf 8265096187314162008080) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 1044942876092203076) (lf 12416639157) (lf 12416639157)) (lf 1826975) (lf 3506497))) (node (node (node (lf 1006706695) (lf 1008895936393117712) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 7527082316872943042590) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 15839133804) (lf 1614019) (lf 1614019)) (lf 130307900154029)) (node (node (lf 112711552868493) (lf 963865983540813870) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 8264952088618760306734) (lf 34637770711055) (lf 34637770711055)) (lf 130306155323595) (lf 17248985309)) (node (node (lf 1677893637) (lf 684626313432203280) (lf 1677893637) (lf 1677893637)) (node (lf 134702591025301) (lf 7822338327135587500096) (lf 134702591025301) (lf 134702591025301)) (lf 9076798001593970114710) (lf 3359007)) (node (node (lf 84122707067016) (lf 7084324427007554584600) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 8560172030501967134728) (lf 417835) (lf 417835)) (lf 1990887) (lf 3359055))) (node (node (node (lf 13356032135) (lf 954846689523949592) (lf 13356032135) (lf 13356032135)) (node (lf 12416589961) (lf 8265006123018195828766) (lf 12416589961) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 135253084520516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 202317522370664)) (node (node (lf 25840603750407) (lf 864791188510081078) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971407) (lf 8265060175009817395246) (lf 131403384971407) (lf 131403384971407)) (lf 12322920488879339945998) (lf 17248805055)) (node (node (lf 954862087250813074) (lf 6641611572038928285712) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424633159703) (lf 8265096220299510841420) (lf 65424633159703) (lf 65424633159703)) (lf 778315) (lf 3375405)) (node (node (lf 1288081174635470870) (lf 7527082313574408159256) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362575917) (lf 81373390077966) (lf 4362575917) (lf 4362575917)) (lf 6778560549) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 7896125281440327368728) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 936849887495389204) (lf 12953575583) (lf 12953575583)) (lf 16040911047)) (node (node (lf 13490135177) (lf 107212987547678) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 7084360466799689891884) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 17181868148) (lf 4899512329) (lf 4899512329)) (lf 16443416757)) (node (node (lf 9346855575561) (lf 954873085252239432) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 918833285265195060) (lf 3691421747) (lf 3691421747)) (lf 5704818709) (lf 3449251)) (node (node (lf 100615985504407) (lf 864770298527350800) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 15570526312) (lf 35737953558581) (lf 35737953558581)) (lf 1810637) (lf 3211577))) (node (node (node (lf 4630814725) (lf 878296495001272336) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 6641611579735509680158) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197728433) (lf 11812519974) (lf 141300197728433) (lf 141300197728433)) (lf 16040943819)) (node (node (lf 3020038157) (lf 963864889196724268) (lf 3020038157) (lf 3020038157)) (node (lf 130304007577765) (lf 7896125292435443646508) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1153030369411907652) (lf 5302231115) (lf 5302231115)) (lf 974965)) (node (node (lf 1543675923) (lf 1008922871206674499) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 8265060179407863906358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7986667543) (lf 3358995)) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 78074452492296) (lf 12416639129) (lf 12416639129)) (lf 141302345474257) (lf 3195205))) (node (node (node (lf 1543626759) (lf 711652308504789016) (lf 1543626759) (lf 1543626759)) (node (lf 12416508069) (lf 8264952079822667284510) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 2097328) (lf 1613893) (lf 1613893)) (lf 15906480301)) (node (node (lf 7527046280383705464964) (lf 1008913530592428078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842320922066958) (lf 7822239238048180518958) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 114912724033677) (lf 17248788669)) (node (node (lf 5704425477) (lf 6641539514444890226704) (lf 5704425477) (lf 5704425477)) (node (lf 9002857885867424759972) (lf 963875879145553984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 794711) (lf 3490079)) (node (node (lf 101165338624136) (lf 7895981166252251250712) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 81373255860236) (lf 1548467) (lf 1548467)) (lf 1925315) (lf 3490127))) (node (node (node (lf 9740205138888510980100) (lf 1008889885857439768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 918821190637289502) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47834058006599) (lf 134153707094086) (lf 47834058006599) (lf 47834058006599)) (lf 1990771)) (node (node (lf 81605370723237347941498886) (lf 1008906383028650038) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 8265096203806836424750) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 123159329734856) (lf 140753998954686)) (node (node (lf 1237015) (lf 7822203192758487072784) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1008923970718318670) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1558312547588390986) (lf 3522861)) (node (node (lf 122606218043535) (lf 7084369463003828371480) (lf 122606218043535) (lf 122606218043535)) (node (lf 499757) (lf 11812323342) (lf 499757) (lf 499757)) (lf 15638241445) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3342691) (lf 548871) (lf 548871)) (node (lf 8191210140077751713934) (lf 7379562404179991855128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548469) (lf 129751902421006) (lf 1548469) (lf 1548469)) (lf 16443547813)) (node (node (lf 110510650499207) (lf 783715955963707422) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936280432214152) (lf 963857187447881758) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575462789314) (lf 16376266868) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577880243)) (node (node (lf 96216999387271) (lf 105564055650368) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 819754093462863924) (lf 106114751783085) (lf 106114751783085)) (lf 5839167571) (lf 17248821441)) (node (node (lf 30238650327059) (lf 810727102998806544) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 10403037198) (lf 100617327796375) (lf 100617327796375)) (lf 1827027) (lf 3522863))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 7896161310237346398232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 101165136543766) (lf 12819226783) (lf 12819226783)) (lf 1908841)) (node (node (lf 11476770955) (lf 1008893184392323102) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 7084369473998944649260) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 1098979475960266808) (lf 110514274869385) (lf 110514274869385)) (lf 7986798647)) (node (node (lf 97316511015053) (lf 1008918479804039244) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 1008905279020580916) (lf 12282388627) (lf 12282388627)) (lf 121510330671253) (lf 3178761)) (node (node (lf 100615985488019) (lf 8265042144118633463824) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 2097307) (lf 3825655833) (lf 3825655833)) (lf 6376054863) (lf 3506491))) (node (node (node (lf 11074117765) (lf 864780748316999696) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 783713201815928862) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 135251071254566) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315742765)) (node (node (lf 5167751181) (lf 810743601377476654) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488486564) (lf 7896161321232462676012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 59928551661581) (lf 7852597305)) (node (node (lf 14161207443) (lf 5829855753602429288464) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 8265105215404137693238) (lf 101716973740181) (lf 101716973740181)) (lf 135804116164759) (lf 3326231)) (node (node (lf 31337759285257) (lf 711652309242986520) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 108860778528776) (lf 864792845495992472) (lf 864792845495992472)) (lf 106994141370981130044981282) (lf 3293511))) (node (node (node (lf 10134560903) (lf 819738699561877528) (lf 10134560903) (lf 10134560903)) (node (lf 15637880999) (lf 7896026205547059920926) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943859833552900) (lf 129754720993336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449731119)) (node (node (lf 43431850270727) (lf 98966985883700) (lf 43431850270727) (lf 43431850270727)) (node (lf 97318524510351) (lf 864786791201767470) (lf 97318524510351) (lf 97318524510351)) (lf 8707854109071898132620) (lf 140753327849660)) (node (node (lf 117110136283283) (lf 7822131135164449013776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 963880277192065096) (lf 1499191) (lf 1499191)) (lf 794709) (lf 3260709)) (node (node (lf 19059081228) (lf 7527055291976643887128) (lf 19059081228) (lf 19059081228)) (node (lf 1564827) (lf 107761535320076) (lf 1564827) (lf 1564827)) (lf 1876069) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 7896071238244798824472) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 140751448162318) (lf 4362592303) (lf 4362592303)) (lf 7986798663)) (node (node (lf 9731907717) (lf 878301993499017246) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 8265105202209998159902) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 135255500439656) (lf 1646665) (lf 1646665)) (lf 7852679253)) (node (node (lf 6420178585566483398790) (lf 954870336271843392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783057) (lf 7527136372163099492404) (lf 106114751783057) (lf 106114751783057)) (lf 14295916691) (lf 3195139)) (node (node (lf 47832446984199) (lf 7084369458605781860368) (lf 47832446984199) (lf 47832446984199)) (node (lf 7010591510958326464662) (lf 1441947) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728667) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 6641602572536254922782) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047702584) (lf 936849887629606934) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257865)) (node (node (lf 13624500363) (lf 783720904101576748) (lf 13624500363) (lf 13624500363)) (node (lf 11068532865973856010252) (lf 7379562415175108132908) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455598217) (lf 129756332163180) (lf 114912455598217) (lf 114912455598217)) (lf 16577880247)) (node (node (lf 114910844559503) (lf 123151745400867) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 7527136373262611120182) (lf 1482805) (lf 1482805)) (lf 1098999269653364884) (lf 3178765)) (node (node (lf 118209782210711) (lf 963849490866487312) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 135251742384246) (lf 4362543129) (lf 4362543129)) (lf 15101321375) (lf 3408193))) (node (node (node (lf 13221798021) (lf 963859940119330832) (lf 13221798021) (lf 13221798021)) (node (lf 12282290311) (lf 6715425577628246376478) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 13288996934) (lf 581699) (lf 581699)) (lf 13429720636300764741676)) (node (node (lf 112711552835723) (lf 900815587817930787) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 810743595673223214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12249124496039062568972) (lf 1007731)) (node (node (lf 1677893651) (lf 7084234350616960499728) (lf 1677893651) (lf 1677893651)) (node (lf 134702322573461) (lf 7896107289032050409536) (lf 134702322573461) (lf 134702322573461)) (lf 1108007568553951382) (lf 3473693)) (node (node (lf 84122774184073) (lf 6420241640352802766872) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 828759097586679816) (lf 516147) (lf 516147)) (lf 1876163) (lf 3457357))) (node (node (node (lf 13355835527) (lf 89620398850072) (lf 13355835527) (lf 13355835527)) (node (lf 15637815461) (lf 864777995108745246) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 17181376568) (lf 117111478853765) (lf 117111478853765)) (lf 7449976937)) (node (node (lf 25840603750411) (lf 1008905279020490804) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221903) (lf 7896107279136445759534) (lf 131403519221903) (lf 131403519221903)) (lf 12322920488879339946054) (lf 17249001663)) (node (node (lf 117110136283269) (lf 7822194185559232315408) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 954875276826361932) (lf 65424767508503) (lf 65424767508503)) (lf 794697) (lf 3211559)) (node (node (lf 1302559) (lf 8264925054926368129048) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 134149814779916) (lf 855787295240175770) (lf 855787295240175770)) (lf 7315693605) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 8265042148516679974936) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 135249863294996) (lf 4228243487) (lf 4228243487)) (lf 16577798375)) (node (node (lf 10268844169) (lf 918823944785068062) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 7822203208151649861676) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 135255903092846) (lf 4899528713) (lf 4899528713)) (lf 16443662517)) (node (node (lf 783713206245908614) (lf 1008911880586788928) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (lf 1744981) (lf 3293443)) (node (node (lf 100615582834835) (lf 8264961079325340647440) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 13288824902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843421) (lf 3424567))) (node (node (node (lf 4630618117) (lf 878285499884830736) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 7822194193255813709854) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028280) (lf 13959987236) (lf 175926223028280) (lf 175926223028280)) (lf 16040960235)) (node (node (lf 3020005387) (lf 864785697394393132) (lf 3020005387) (lf 3020005387)) (node (lf 130303739125925) (lf 7896071249239915102252) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 936857586492817464) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805189939383)) (node (node (lf 7674638247921714299016) (lf 963886874261880899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33538930286629) (lf 8265006136212335362102) (lf 33538930286629) (lf 33538930286629)) (lf 1761367) (lf 3408145)) (node (node (lf 7896026202252887867526) (lf 8265105194513416765456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 1044943975603830854) (lf 101717107974297) (lf 101717107974297)) (lf 1843297) (lf 3522881))) (node (node (node (lf 1543577607) (lf 1008885487811190800) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 810734799580200990) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 15973351534) (lf 1630403) (lf 1630403)) (lf 15906676941)) (node (node (lf 112711552835717) (lf 1008901980485435427) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 7084369475098456277038) (lf 61026049777679) (lf 61026049777679)) (lf 130305886871749) (lf 17248985277)) (node (node (lf 3556974613) (lf 7822104113566684741648) (lf 3556974613) (lf 3556974613)) (node (lf 134702859460757) (lf 7896125303430559924288) (lf 134702859460757) (lf 134702859460757)) (lf 6510272597) (lf 3408159)) (node (node (lf 101165338640532) (lf 7527046284777389129752) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007659) (lf 936857583271591944) (lf 1007659) (lf 1007659)) (lf 1892547) (lf 3408207))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 1122313) (lf 1122313)) (node (lf 15637881009) (lf 7527172388865490616350) (lf 15637881009) (lf 15637881009)) (node (lf 8412670170696942895236) (lf 17181474884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 24696963180)) (node (node (lf 43432789794823) (lf 100066497511478) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384938639) (lf 963865983540903982) (lf 131403384938639) (lf 131403384938639)) (lf 12322920488879339913230) (lf 16577847487)) (node (node (lf 7822230218758660702340) (lf 6715398548333900709904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 8265105227498765598796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007711) (lf 3391789)) (node (node (lf 1288081174635470862) (lf 810731501045317656) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 532541) (lf 82472901722126) (lf 532541) (lf 532541)) (lf 15906709733) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3309943) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 8265060162915189489688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581247) (lf 140751448211476) (lf 1581247) (lf 1581247)) (lf 16040911015)) (node (node (lf 7379382255801213173892) (lf 954849988058832926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 810742496161595436) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 17181884534) (lf 57729259970569) (lf 57729259970569)) (lf 134705544077493)) (node (node (lf 1224988445433233416) (lf 963880284506996808) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7717969971) (lf 7896125296833490157620) (lf 7717969971) (lf 7717969971)) (lf 64327135043605) (lf 3482023)) (node (node (lf 118208171548823) (lf 7822284257551779889168) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 15972917358) (lf 31339772813337) (lf 31339772813337)) (lf 1826911) (lf 3359035))) (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 6715398556030482104350) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197695665) (lf 101166210285606) (lf 141300197695665) (lf 141300197695665)) (lf 16040943787)) (node (node (lf 5167521805) (lf 1008900880973791267) (lf 5167521805) (lf 5167521805)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 1153049061109858372) (lf 15772262603) (lf 15772262603)) (lf 974953)) (node (node (lf 10109185075051545919507) (lf 1008922877850550356) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93091568025198314593337380) (lf 954863182198456374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 47834326425623) (lf 3178773)) (node (node (lf 13745439023113) (lf 6715326495137909162008) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 936830095480487944) (lf 12953526453) (lf 12953526453)) (lf 140752589668572) (lf 3293509))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 2617368583) (lf 2617368583)) (node (lf 11208532105) (lf 7379517371482252951582) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 107764488110136) (lf 46734412161093) (lf 46734412161093)) (lf 1067481769849749676)) (node (node (lf 918828891648401546) (lf 819754091852234787) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11142328850567594852366) (lf 7896026214343152943150) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 130306960629957) (lf 16443613373)) (node (node (lf 5704687637) (lf 6715326490739862650896) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 1008911876090347584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510272537) (lf 3522847)) (node (node (lf 1302683) (lf 8264916047727113371672) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 90169349013516) (lf 1548459) (lf 1548459)) (lf 1925283) (lf 3539279))) (node (node (node (lf 9740205143286557491204) (lf 1008895936929988632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 7822338308443889827870) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217785703672605851654) (lf 135253218738246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986913395)) (node (node (lf 81605370723245044522893318) (lf 1008906378532118582) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715651726) (lf 8265105211006091182126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 114912656949392) (lf 140753462083774)) (node (node (lf 17044108140563) (lf 7895990169053459496976) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407757334) (lf 8265105231896812109908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827037) (lf 3359023)) (node (node (lf 855771350710796430) (lf 7527091320773662916632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 101164599672846) (lf 12953559221) (lf 12953559221)) (lf 16443613413) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (node (lf 303139) (lf 7527136356769936703512) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 130851414065166) (lf 1548461) (lf 1548461)) (lf 15369543845)) (node (node (lf 10268778631) (lf 810737553727979550) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 1008893184392675358) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 16510484598) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16309182643)) (node (node (lf 96217938927759) (lf 105558351306816) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526737) (lf 7822239241346715402292) (lf 97318524526737) (lf 97318524526737)) (lf 7718215763) (lf 17248821441)) (node (node (lf 47830836371475) (lf 7822230214356251344912) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418983) (lf 9530466318) (lf 135801968418983) (lf 135801968418983)) (lf 1827019) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 8265096191712208519192) (lf 12148121765) (lf 12148121765)) (node (lf 1564847) (lf 108861718052886) (lf 1564847) (lf 1564847)) (lf 860263)) (node (node (lf 13624254603) (lf 1008895937332641822) (lf 13624254603) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 7822239236948668891180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035271) (lf 1107986675215024184) (lf 128107132035271) (lf 128107132035271)) (lf 7986667575)) (node (node (lf 114908697059469) (lf 117653516173347) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 8265096207105371308084) (lf 16308953267) (lf 16308953267)) (lf 134704470204565) (lf 3211529)) (node (node (lf 118208171532435) (lf 7896125277042280857616) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 2097275) (lf 35737953542169) (lf 35737953542169)) (lf 6376054815) (lf 3522875))) (node (node (node (lf 13221601413) (lf 107212048023568) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 7822203200455068467230) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231119024) (lf 17181229094) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 59930564993069)) (node (node (lf 81000834017446539126980612) (lf 819750800632234030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 8265096202707324796972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1495254455082893380) (lf 958521)) (node (node (lf 14161436819) (lf 6346364587667236257808) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025331) (lf 7527172407557188288576) (lf 134702591025331) (lf 134702591025331)) (lf 135804116066455) (lf 3375389)) (node (node (lf 1677893641) (lf 7822131139562495524888) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 13959757832) (lf 516157) (lf 516157)) (lf 1892581) (lf 3342663))) (node (node (node (lf 13355786375) (lf 864780748853870616) (lf 13355786375) (lf 13355786375)) (node (lf 15637733513) (lf 8264961087021922041886) (lf 15637733513) (lf 15637733513)) (node (lf 117111747322053) (lf 130854232637496) (lf 117111747322053) (lf 117111747322053)) (lf 16040943791)) (node (node (lf 25840603766799) (lf 963869287243235380) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221931) (lf 7822284274044454305838) (lf 131403519221931) (lf 131403519221931)) (lf 8707854107422429315212) (lf 134156258083004)) (node (node (lf 99516071190661) (lf 7895918111459421437968) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 1008916274136858696) (lf 34638441930791) (lf 34638441930791)) (lf 6510256153) (lf 3309861)) (node (node (lf 19059408916) (lf 783709903281045528) (lf 19059408916) (lf 19059408916)) (node (lf 1466539) (lf 108861046964236) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 936831195797438484) (lf 4362592287) (lf 4362592287)) (lf 7986798631)) (node (node (lf 110510650499205) (lf 864780749256523806) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 6641611587432091074604) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 134156257230956) (lf 4899528773) (lf 4899528773)) (lf 7852433461)) (node (node (lf 711647915559436422) (lf 963875879145439267) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953460909) (lf 864790089736650804) (lf 12953460909) (lf 12953460909)) (lf 16309215443) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 819734302253563920) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 12349300792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1663131) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 6715389548831227346974) (lf 15369412773) (lf 15369412773)) (node (lf 1441187619047702584) (lf 9076626829067826954262) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241481)) (node (node (lf 7453250302387237781643) (lf 810742501865848876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 130855843790958) (lf 128107132035209) (lf 128107132035209)) (lf 16577781975)) (node (node (lf 97316510998665) (lf 123156241842254) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579237) (lf 864791189248278582) (lf 31339638579237) (lf 31339638579237)) (lf 1098995421161226388) (lf 3162383)) (node (node (lf 6715326495144419672198) (lf 1008885487811280912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 17181311131) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1827031) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 963849490866397200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 7084360459103108497438) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1704112) (lf 614467) (lf 614467)) (lf 15906726093)) (node (node (lf 95117487743109) (lf 95668451000366) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 7822230230848925761582) (lf 1433647) (lf 1433647)) (lf 1495254455082844172) (lf 1007723)) (node (node (lf 3556941843) (lf 7379382255796850196496) (lf 3556941843) (lf 3556941843)) (node (lf 101716973625493) (lf 8265042170506912530496) (lf 101716973625493) (lf 101716973625493)) (lf 1108003719927611542) (lf 3490077)) (node (node (lf 101715094462613) (lf 6641602569237720039448) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 936849886690082824) (lf 516139) (lf 516139)) (lf 1876131) (lf 3490125))) (node (node (node (lf 11208417415) (lf 83568118751256) (lf 11208417415) (lf 11208417415)) (node (lf 12416491657) (lf 7822284265248361283614) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 108864805060676) (lf 125908377247941) (lf 125908377247941)) (lf 202317522370664)) (node (node (lf 43432789794827) (lf 1008913530995081268) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218744414351) (lf 8265042160611307880494) (lf 96218744414351) (lf 96218744414351)) (lf 12322848423038629232654) (lf 17248936159)) (node (node (lf 810731505810817156) (lf 7895981161854204739600) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 963882476215320652) (lf 30239992635415) (lf 30239992635415)) (lf 794649) (lf 3309863)) (node (node (lf 1288063580368977934) (lf 6715425574329711493144) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548349) (lf 135249326424076) (lf 1548349) (lf 1548349)) (lf 7852564549) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 918817892102406168) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 8781388850795878055956) (lf 12953575607) (lf 12953575607)) (lf 15638257863)) (node (node (lf 110511187435657) (lf 89620801503262) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633859947400709554314) (lf 7895990184446622285868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 17181818990) (lf 57729259986953) (lf 57729259986953)) (lf 16443547861)) (node (node (lf 783713206178758790) (lf 1008911876090257472) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544912) (lf 900818886755680308) (lf 864788446912544912) (lf 864788446912544912)) (lf 46734814781461) (lf 3326211)) (node (node (lf 118207768879251) (lf 7379562399781945344016) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 13288562758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3506487))) (node (node (node (lf 2483200005) (lf 734173610343907344) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7895981169550786134046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223011896) (lf 135250937036836) (lf 175926223011896) (lf 175926223011896)) (lf 15906726091)) (node (node (lf 5167489035) (lf 900814494413422636) (lf 5167489035) (lf 5167489035)) (node (lf 130303739125901) (lf 8265006130714777223212) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249731208) (lf 8560181070686570725444) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1112522164304265398)) (node (node (lf 936845489248256136) (lf 963886881576763476) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 8265042165009354391606) (lf 31339638464533) (lf 31339638464533)) (lf 7986667591) (lf 3457297)) (node (node (lf 7896026205551489900678) (lf 6346391613663047041048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526455) (lf 1062977063663534184) (lf 12953526455) (lf 12953526455)) (lf 23623114846) (lf 3547567))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 7822230222052832739358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 16376004724) (lf 1663171) (lf 1663171)) (lf 15906676909)) (node (node (lf 774698310208405636) (lf 1008901984982138926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142112669538808283150) (lf 7527091332868290822190) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 130305886871693) (lf 17248919773)) (node (node (lf 5704458261) (lf 7895891089861657165840) (lf 5704458261) (lf 5704458261)) (node (lf 134702322458773) (lf 8265060184905422045248) (lf 134702322458773) (lf 134702322458773)) (lf 712789) (lf 3440927)) (node (node (lf 828746454143238280) (lf 774702704026288152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751533025017898) (lf 8560181037701221892104) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1892515) (lf 3440975))) (node (node (node (lf 40133852274697) (lf 963853888912908312) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815433) (lf 900806792127774750) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172895966150788) (lf 13960265798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 24696963176)) (node (node (lf 43433863536647) (lf 963870381587324982) (lf 43433863536647) (lf 43433863536647)) (node (lf 7010555477762724118670) (lf 1008901980485697582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 114912724066449) (lf 140753999085790)) (node (node (lf 954862087049461892) (lf 7084333429808762830864) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 963886874261880910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 680011) (lf 3457325)) (node (node (lf 10551960982613777367054) (lf 7896017195049270280216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 90169483231246) (lf 4094074925) (lf 4094074925)) (lf 16443580645) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3342711) (lf 1335435) (lf 1335435)) (node (lf 10773348927599370608674) (lf 954846689524039704) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 8781713109969049321492) (lf 12819292335) (lf 12819292335)) (lf 16577781959)) (node (node (lf 1006739467) (lf 954870333990141982) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 7822230229749414133804) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028745) (lf 1044936280431722552) (lf 7047028745) (lf 7047028745)) (lf 1103514964915290292)) (node (node (lf 149534722342924) (lf 1008916274136809539) (lf 149534722342924) (lf 149534722342924)) (node (lf 12282405043) (lf 8265060178308352278580) (lf 12282405043) (lf 12282405043)) (lf 12544308434414017740820) (lf 3514795)) (node (node (lf 100615582834823) (lf 7896071233846752313360) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 16375832692) (lf 3825655861) (lf 3825655861)) (lf 6510338135) (lf 3391803))) (node (node (node (lf 10000343173) (lf 810737552788455440) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 7084333437505344225310) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 108862791794726) (lf 869299194305118384) (lf 869299194305118384)) (lf 15772246187)) (node (node (lf 42334217707533) (lf 1008900885470511148) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 954857684640317484) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 140751448621126) (lf 13758980235) (lf 13758980235)) (lf 7986815033)) (node (node (lf 10134659219) (lf 1008923970718318627) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 963870381587415094) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426780905495) (lf 3195157)) (node (node (lf 31337759301653) (lf 7084261376612771282968) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 936831194992132104) (lf 106115288703129) (lf 106115288703129)) (lf 1153045214564942032) (lf 3342661))) (node (node (node (lf 2617434119) (lf 878296495538143256) (lf 2617434119) (lf 2617434119)) (node (lf 15637733541) (lf 7527091324072197799966) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 108863999754296) (lf 55531042086981) (lf 55531042086981)) (lf 1957999)) (node (node (lf 918828891648401540) (lf 864790095440904244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11142328850567594819598) (lf 8264961095818015064110) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 130305886822541) (lf 140753864851676)) (node (node (lf 83418980840614172431630340) (lf 7084261372214724771856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7896161332227578953792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 712777) (lf 3178789)) (node (node (lf 1269907) (lf 6641611576436974796824) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 91268860657676) (lf 1548443) (lf 1548443)) (lf 1990851) (lf 3391829))) (node (node (node (lf 9740205143287027277830) (lf 1008889885857701912) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044931881714614408) (lf 7896125284738862252062) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821732469624815622) (lf 17181491270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 111830139851395719213236274)) (node (node (lf 87420906365067) (lf 1008913531129298998) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715618958) (lf 7084369478396991160372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123159329734800) (lf 135255903944894)) (node (node (lf 30238650343447) (lf 8264925050528321617936) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 10402988040) (lf 101717107957911) (lf 101717107957911)) (lf 1810643) (lf 3408175)) (node (node (lf 999886538786652302) (lf 819738700300075032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 108861181181966) (lf 12953559213) (lf 12953559213)) (lf 15906676933) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p27059 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a414b453780b214da394c68307d918363d4881e8a7f183422687290a7e1f1435487f31039049605181250221365e10480570c1e365a040c6350cb901fe21383ec800301fc00080809b93128c3184dc7889600bc2314dc58c6a19aa6e1c7490ea9363e14a83ec8f77363c3dd4dc1805e14626dfc2090c2209126dec4290b661bea29bc44d0c1a14dc23f42bd885216cc10042b1857a0ac41f64dbb86a605d22a8c7f30edd146622585ef0a32118a2a7c54f0b0a15426dcc5090a9933ee28d84629037114c67d47298c1a14fc23f43958fe61ca21c9c39307c20e52398c81b0e6136de007800b035d364e00581b0901b364c03e448588aa12123a1c80d0e85121e036848686c708b40b6835f86c60f6c1af41b7833a16c42a641b3836e005c0d94db5827e05ba6d9c3d90e021bf23bbc8130eed1dee3db877a9b630a2416e46078c0e08da291c5230b2136be05180d69b5b06940a18361078936ae20f838c9b5304fc0d84caf8736283a110c20700660a841104cad81460432655ccad195e19b4655414583ba05142c84da78b6206d263cc41918f13696088828f01460b2a6d1c30f07fe10742224da1861e11123d3c3d70f6e1e9a3cac8270f29367e16282cd051e03626cec0a301b1366e28586888717028c087425784ae0e2a6ccc213051e009a6cbc36b04892066167866a8ecb00642f1447d8c22113423e4691889a018c23f42258be208943488765101a20626cac2110c3a178a6c9c76b0e49364603d87618ec2363e41687269b1b01ec3e0c7c110561c926c5c62504fd362635c8c589b0f2e843608b8e904b1034218471b8e362092230c44b08c1361641587c09b07081c1104d81878605ba6bfcba10d7a2e6a6bec2b307d935ee14680a9021935e634d86e29aef04fc0b84d75897613226b9c19d0b62081206fc5b308521bf206ec0dd001a037a67ec42119f935c62cb846709c135be2d786b30df53596209817f03e534f620a80f903e9349634b86930bc532ce2db8433194f1fec3fe87b2840307741004705883a16ac38286fb0c3210042ca86e50c6a05e2621c5ab188531e6146830505f9310e3828c27883a1bf2224c59b0dc905e637186e50d0217f42f1417382e6003c0bc444788920f64223470f8e4e1c36004870f0e19308631d84c0891701c42454bf5860a3492245c4550a8e187c245438b993e1b0465942578d921af46534115884e1bfa028c05500ae01640298051022a2ffc6138c4d187e0bac1318c7904ae188463e86bf04c2317a12bc26318f20844130825718be0e2c35f8c7c8c4717a411041158232015402b805300a211546218b8917ea308461182eb0c4604542458d3d0b6210841004c4380ae014c0288c43189e300462082eb04c634f41308c810716318435f8c869887046402b805300a2359462182611ae235bc1318d73180535c613082eb1ae235ce3648bfc9acb115461d86231ac935c61758263180535be69e862308aa04540d6848a9adb108c37c4d6b864e0fb26b4c31f071d1e6e6ae879a9acf0a6418b4c4380a21da462184551ad2122c30f8d669ad301443b48c430a8e359e35e8c449acb1da42458c510a8e1af462c4d638a1216426b0c4a30e311cfe416873e9abf181c02684728f7b1fcc3de4d5d905a1d826adc6810d6d1da625387198c2e3562174c7190ed102be0f080ae85c70ba417183ec9ab3115424347218eba16dc39087fe9a97168c2d48ac28ea7352c3a94d5789de355638e87589aa7180432e4d5184ae187431086fe9a9f050c0d74d4d851a0c0c17e47d38b4213bc2db87d31a9720c43fa4d4982c605a40134d4784520b0a6a2c28d05f9350e2cb852a9a8311542454d3f87860c3c21f4d3d8422188c12b4d3b8ee634e641887d29013206c404478f8e421e3a3f3c82d0f751f8e41887e28fb31d243fb471d8e3a1f623bac82f0ee91e5e3cb85408fcb1c6c3f247978fce1ff43cb47d78f2a209c3eb4d378612110269ac7bd0fe61d9a699c59b09cd34c63c588270e9534be0ee81e1021d34b61848d229a570a3417c4659851a196411582c48d8f1b0c3638c62991731a43648c8a9a530fb410b83190679349e33a88118e3a2042692c3ff087d348e1e1843e99c70efc6714d21872e0f9c1804d1f842608541f64d1d851a0b2268dc0bb023d3466203865b0dcd345e2058cfe9a2b1eb43a4c82f0e91344e07087398f661c7e08f871f0e7134461e28c489a1f089c20182c28407042c1014145828a0802686c7ad0f1320bc3c44d0b88ae11642c84d0986360cfa683c31f1a0b0a3420183ec9a07100c11382ca8efb1a9c391c42f0f561c8c3be87911a030b741e9837899ff0c6c1bc4cfd83ba066c1004cfb8c0611d267cc75f0ed720ac3b54c0781f2199460341138226005408a48018f5610ba3dac7210f691e1639087848e171c2c40085c48f03204c3c04cf790621df267ac13f004d33ce0ee820299e314242964cef845a0a02676c40f086633ae0fa8ce98f56339e41887528eb71ff43ad4ce5877a338e1fe843e99c3100c1624cdf881a33761fa8cdb886602ec66cc7b303d21d3e38f874e99af02ec0f48cd5823e1d24417873499a716842db44378bb217440ee8201033a066c35b4435886e0f1c21a4cd187ea079a667c5a3081e07ca666c09b03b5332e332867699930e84663c40b0869331632083eb0b21) (q (ReplayFast.packedGroup 6 0x91c1c94e898d663a22580c3a907462c0274cc6a10df53a5e1238de305f13a5621386fc9d270fcc2174e9185fa09841804e8f8616049c17e4e8d8802107438184449a5b10646964e8b88021b92744c1a307213a1e3c5833c9d0b1074741c70308853a0638186e2994b32843688ca49cff03e4712c2dd1c4a13ca671c41919c538363428e0c9cfb0ff4221478381f2394a3adc2dd0eb61e0a73dc3d3067939e618d839f067939de67b82dc9ceb0c242224e3188021c0c7184ce3861a338a739c289055139c625d84ca9cdf0f040ed4e6d82f602540e84e6b8d4e0de23f4c7150fd139a61db843e9ccf089c19083589cc7033c7314e65851a0c1c21382fc9cc703240134e618622089c13d4e5f8b0e139272ec6a70f6d1e3e19f878f0fc1396e126838c9caf165472b4e598976131a72bc5ab0e0216f272ac23906ed394e20985a703161a9c0fb83791ca31e543ab4e4f884e0bda0f0c1e107d9393628681489a7f0ffc20e8d3e9c97089c7178e498da20b12717c22706b50c161ff83051c5d391e284854a9c8b12ec2794e4382d60d72720c06b004d38fe06982c89c7b100471847fb884a1fea71dc217058538e60aa81e6815b0b24056863f098138de1b08e3587ce0b12719c0b1058d38c61868e2f88321112716c18306f138ae71184c89c5305740f547fb820e1fea713c3c3062a111a712c7850fb9388e3e6874c9c4313042c84e1f88b6131a3fec04b0ff9387612382f69c371c742774e19882e0ee42214e17823e385639b87589c27015c24a861100fa1f0423f4e1192a6252407c894499eb01a467a4e0f8c22090a6ebc69f063e375a706c141065533ee03e805100011cee16e87810e751c460158dd30f7633ea28ec51d0e21372e2e98dca8a3700ac24d851a8ec31d841114e0b8b6233ca704c3ed1c0f1a0c1954c21814e3082702c63d052d380e017807c9bab17642e4869e869f00a40298dd482eb04fc1a781749ac30bac09247ed8bf212ac3f648178096205a3f6c0470fd901ce0398d609bff0ce46ff4e0180e21c6230bc5f308c1129e30b84a69bff17c41114dfd897a19026fdc31f07211cb60348da48c17182c12144a7894e121a063c72d018d37e620b8ce49bef100c68e4df581a6138a678c16b19e137ce0cb81488a37146c23147c78f8e11fa6f8cd5d073e088a6ddc365048936a6176812486631c9c3928d5d0ed6088c6c18243048a0fdc198828908221c4c3c9837889d3015c6e944e389c6160427447c58c22018c3b587c50485149609f8dbb1b51018603085249bdf1d440f440a5856e18e40524ded882e11026f5c31f06b137a61938d9a9bcf0a542f144778a4e11da052c0a5052d37963098dc49b5b108c1f6437f86fe06d21b4c05f06d1354630d8d409a4315bc2ad89569a2f10a466bc5b319e5322e0b281488e2317bc23140fb8e2203ea39fc73f0e811cc64c283a913351c4639887109063165c417c52b1057162c27048278b6607fa40bc5271035205625f80ae9027107c690480587ce0e5a401c609048515462a88dbe8ffb17fc23947fb8b5a33ca3e3c7c70ee2090a112c13f1b59081e10382248fe70fec66b453f80c214fa3f8c2111aa11b1e3638c8a8fdb114c6f24623840e188a382c7051885087e103821e843b081c10e4223840e088a232c44b08c91ede1cd8d16847f082411f447f889a11fa121c209048509061048240840710941014659860619623ccc7b70f311d763db875c8ea31edc3a847db8ffa1fea3e7c7fd0fb51ea63fe87ce8e2f1ea438b472b8f521caa38ac7f30e291f3640987cc8e6f204c39b478b904e1e2a3f5c82f0fd51e7e417879e8e2720bc38947cb905e1f2a3d0c8310f4104f6418813c8f2320c43c8470990561c2233fc8170cfd1fae40a867e8b8b20142e247e9900617122bdc7f10af51e8e3f6857a8f431fa42bd479f8fd615ea1ebc7a107ad1cee3d183d68e271e7c1eb413d8e7604f2004c71300111c4638880088e131c2400447158e2a002238bc717001136fe0318dbe8a6f125429b448788aa121a303c20f0c0d08862f6822088fb018c23e4db38b5636ca6b9c1dd1ae5308622b8c209a7b16a469e4bf588322fd20a4c1df02910a5e10982968983115c2604237841e08da23bc45308ed122622a848886570854195451388b2144a0ffc1dd03fd08160ee820483fb07740fe447388a611ca416c61f10590ace10982b29adf108c6b74d5f88a6357a68cc59b1a31379626d84729bc70f9c1f1838e9bc3064c0134dbb81fe009a166c13f1b750b1e16383dd05991fbe2528d588f4b15ec1eb87a50fdd33ee24c8cfa9bbf05bc00e80d69bbb186c6ac44df8bfe137a683c41f1a0d376e0a181b48f4b1ff43d247718f521dc26ecc0a902211d1630c86350bc5183630687448fbf20bc3ef4cfb8896179c67d4dd19a2a10b2292c44d1ba1148e292852288c7112c2314245841209121b4c2090c120da2159c6390565375e20283ec9bab046c03d4dd38056071c03e4dd18a7211fa6e7c7bb00f920b622a80710a8e1222403c727105a201a397c82b0e5d1e76418879d07ad207630b881c9b9b17d40404dcb8bb219aa299c41d19c914be297857f0a6511d622984749b93162c2c3854886d30da412244df88a6011c26f481f8d0a0fb23e2c2cf022115462a887c489bf137c239481d8bf23722159c2e50566) (ReplayFast.packedGroup 6 0x3ffc801c2cb0162400666b80e1023d3ffe1f38ffd86b23fee0a581e69ff3091c78b4d9f9b3e3c547fbc16706b13fd61fa842c9fe70fd426a8ea515793f1608c8fc49fe30fd426a4fef9f1e335a7f6c29307d93fae0d084830a9d3cfe51c8d4b1e7d3fa62bf858b09cd3f9e10b835e9fcb08547c24e5f8afa397a7f1c29107d90dbe6738cf706de1e726f0c1991bc13f8621480e119ad3f7e20183ed06b208c46cc4fdd9fba11ec2bb85409fbb11ec2774fdb82f636e27ecc11317f53f5e67481f29fab10540fa4fd383be0c846824f1f82f60762339c0e70826100c2d486651a7a3c7c3ad875900ea0a1c39b87811022047c16f80b10472089c16582810c8618943394f8f82163e3a7e8c23102ce0d7a7e7c6b307213f360748b5c9f97039c20a8f489f9301ac0884fc78eee1d327bec43307461eac6738f7c9f8b044c7b48bfc9f8703844134fc189aa2cea7dfc4d515e53ef667980a31ec91f3e3e787b29f7716cc67e4fb999e602a47b24fb799ee1d1a7dac02503613df65338b410b52299c7be81f49f6716a46b24fb1875a0e8c5014faf87ce0be27d6cd1508653eae67484329f53103c1d68ef11e393cfe51c8f3f15853e9e206840f14953e9631a82c49f470eb44f64fa1897e3d927cfc7f100d6335a7cec04302e13e6e14383ec9f330fb4148866a9f2f0e8c5334f9587ce0f741f58de69f2728a40c589ca9f230f9c1ee835a9f1f04240134f8d8b9e17341f383dd05260d741ad804902c2009a7c5c201028a06d20c0ca03168a06045334f8986461a227c3c8bf1186178a7c2c321004d3e0e2018d051a3e0c8c2f1475b9a7a10543ad436f85ae0dbc0f74f4f8d623d3a7c0c24902160bea14bc4bd097e0a5a7bfc4270d621ab46f3cd1f1bce0fb27becb4101d2299a7bdc40f0816299a7b9c40d1ee53cfe2078f3e9ef3345421a4f779b722d8a7bac28705953dce2058ade9a8b109c6a24f7186460fb27b7c4d516e5202679883608ec720243b1472d84021cb46794f6d87da347c14885e29ed7044c7b54f5588063d527b5cbfb1ed33da457b80e914953da607380eb150d3d9e7788d649ecb0804679806902213d8e00e81b499f333e41114f6196ae13fc05e8c4f057e2fa2658c4ff19613d7e05482969ebb03a47adc5a903e93d66233852e9eaf13fc6444f55858a0d0c1f64f538b6610a437f4f518cd2178a7a7c6ad0bc53d361488dfc9e970e0c1004f498b4e07d27a3c66516493d1632f86749e87039c0bf81ee9e83199c6fe4f3f81d207d279ec42107d93cee0c58f398b4e07ca79bc3031a393cd632f82d89e670c7c7174f3187ce0b2a3d4c7a90ef13cb67958f2c9c470fec7114ed780ae3b5a76cc4951db13b460198ed09b1b12546c6471189321c42797c41b1e353a262118e889d4315c475040558056015271cc3f91c7133ee0148cfa9c5f100c71744e9893e13a21bfc14306fd19fe366867e8fd71b343f54f2986063ca2742c3fb1d9535860358d608c2f00ec30b4e0f80c6383a6e0c4011d09147624d8dc0807300e428e420383ba080a787c34d1e1d11de30184768c0f01343034745883a309c3a286fa9e5b16cc06f8dbd19fa186435b4f2b88363aba794c4270cd2092c6954f278862345476544df9abe137c1614f25880a05ac34d835c9e47091c6d54f2187c60f6418882c49e3f07d470a81209e3b169c0c081f29e370c4c2224e1d883e387278ccca70b6d3c5e0cd842107193c561f383db044e0b12720c2f905fa028c7204e35880638d41ad4f138b463c4639081f489bb196c22444d5817a07a21bec4d509ba16421bdc37d079a0dea787c1411c0d200e02b880288ef012c23b4463807617cc2314f0d8ae215bc2b08b6a9e172e0408d8b849e1301a408b4d358be600ec69a4f07807617cc6c1476580361d921f2c63507c934d62308d351b053b6e2558eda87cb0f7c2c183e49e0b05740ab894a976b33e431143e5976a16241f283e90b1a1a2436886fa9e07179c2304f0184920bda77fc6b30aa534be69783009dfb068c0ea4efb8c3219aa77cc7bb1ba505de29381769def33e46c14d919b22360a406c80d10053bd603581169de734f4778cce908613bbe1f285890df92ed637481789767070c29c8e1297632ec424c8bb497632ec42498bb2976b123c5da4eed8bb6173427b865c9dd70f0413d4ee98c2a1bfa11bc049046d363602c8d8d0a6d3b9e393807886af17fc1ab4ee5809636d21abc4d9010105de1ab81769b2b18d46ca4ee388a6115425a4edb8bfe3b6a770c6350df93b7e2e8865c9dbb08c41614edb89b211ca76cc0591daf072c03e4ed58452013a768ced10441015602a81bd00f13b4e67c82209da31d9c1ca8cfa9d9f0fd4766c40f086135e62cc84051af13b2e06281e89d93091c1dd82829d8f0f040eb4e23818a07a47118e708bfb17fc2fe85289d8b10c4761c7950f5d3b0631d85909d7f084c10882f69d7b069c0d580269d771424295423786ae08da75cc29305f93ade34a86990bc53ad621085b1035a0802759c5d30b8e1a7a758c421033607f20ffc5b1033a07fa757c5b1033a0802756c421035207f2755c5a11d533a94753c7d90b6d0ab62c585870a990a9e15683c9054d3a961fd80bb03d13a8e28084e29d4315b42af8a28846f181411b4e9f849209ea17fc5af0df50bee17f83e305f53a7628287a09d37))) (q (q (ReplayFast.packedGroup 6 0x10347d142bf8d36412410f8285941e15ac5b0421f844e412417383c11232245410f8d191c5e0d7c5ab8323029605ac05e904316c21d343e683af0c86195c32884cf0bc611745a7809b0c5a0a041428621057e2fbc5f186bf17d50ebe82482e7043e34645ab822707820d7c0a590430e9a1cdc05e81191c5e0f847c88fd1080638d416583031b3a047c5758cd72069087e10f904905ce196c1a6c1191ec1087e11384031b3e417482482e712320f040dd905f069a058410f81dd085216cc81b8fde843f4124575822705320cb408c8a7301ce2d747e281130ce630145fb83af0bda1e6c10f505f922a24641e0822708060d647988321019a0354013808703b5367e08c8d9f060641241738b57017a2bac82f814b208641863a68737207e047a82fd04905ce04641e08aeb16ae02f4113840306b20f8418f8b350822417c539872d8b661cb282fc0e7023e1ccc67381ef02f607526cfc3c1044e100c6cf505d851a0c0c1625059a0b2283a820c4132081416e1fa81e8a0b3055c5b0505787ea3dbc0f384d502ae287282ac3f520a7055c0f3505189fe313a827c3e706960b12826cdbd01be16cc30c8cb0a0970bdc0108d94a093100c18783bd209210fa650cca31942327e3368c9ea0930ef4187840307c20f8c7258446a08f004c0128170a08b100c34c86570dc1410e05e81e4a0831d1c673903aa07f03ac5ae503d81d2048281dcf5d16b940e618f838ca06f08040348cf29af730ec5fd82d518a9019603281ae995b35ec65682c8a06b039c53950338c5619da818c32107d940be3c88746a05b01940da502b874a283a7efc40307da3f7c0b38d98a0530c3c6724d358836339203bc0bd00ee34d2813c14b06c14096127838e9cb706a472d5023875a312270bc4271c2d40862128d04a03306b41c8501782fe308a7cfc5b308523e7a806c3f5086534062d980df1b7a0804679865f0d4205ec0708d00a00b1acc37f4ffd81c208e417d4ff38f5610d27f7c6bf0ced3f266e881e29f6f2b7c59d83f509aa403468a88249f1b0f242164f7d82d60d7a798c4031e620d62770c6690229385e33486671f0534be1af835d0c020f84770865c926710d421983a307e62aaa1b7cf5d01d2385a1a4cce701ce0bbe1b7857503e90b9e1a48fb705de0ed418f8405083e2e9462d8d1f07da0b9c17282951e4635b474a8c971816122c358857d18fe05e4275893285df0d241da8fb71f92046418f83b5083e091c791838f033e1bac37482ef07d634ba177c6b107ea0c7c1da840505de107c68f83ed052a3df43a487ad0866103c4558f7f1d6e3e327bec3f5080a3fec7f98f7d06b90bbe20f81dd03363c5c1f682ef104d3f2618f828d080a0c0c7254fb786923f247db83489f833eb426a4fb7876a0c7c2028fc11fde0fd42118405076a0c7c0ee8f1701be36f468f83ed0472188432f863d050e089c71783591d6e052c46d81e7081a3edc16c4fc19f823f267e48fa70c670fd421987ab0f5a339c3a486329f93108c1da831f080a04640ee819b1e2e0fb441380a91f913f061da831f080a3f047f7cfa707ea10cc3d68749044e3ff27e0c423080a0ed418f81dd03363c5c2d98d1f07da0e4431082911c5e1b4c7becd0b1d6d32c6685817886930f041a4480d81762f82319cea51e7d0d268028cb10c6640146588c6d069218ce2028f7d0c6620345c683f5084e347c1f682871f821eb4219840b1ef623fc555901701761d343bb82a3042e0d640b081671fdd20361fa901903ba203280cc3f5084e0fb41728fc10f5a10cc66b8f7aa02b08b41ac4fc18e9240627bec3f51efa0e8c7e04f7d87ea1d343a487770f5a10cc1e7840b16762aac330c64b017a0aa2319c3f50b3618cc32786550cc22032677c22d06bd1986190832307d20f9c10a85b31a16178c334824b1ea6198430a809119dd18ce2cd83e90c6620367bd8f7c86930d24624463386420f9c20286e71e820d2c80a4349886a1eb43a483f51ff61eac202863306921b441ae4349886a1eb43a483f51ff61eac0dd86330da20d7c167834904d609641368c13187a2f0c6318057005618ac4064661884e16cc68585e31f1e19a418046339fe60fd426a8405084e2e3c80b840b0c660fb41738ffd04da3194633866d18c518ce20286e7065a0c641a58b9118ca30cc3ce86330bda0a743305015880a109c68f85b31a163adc334824b1ea60c0430a8f8f01220a02658d005202a100c26e8303023232c280fc1192035407632886570bc5406e27f8c60a02b0a34201811906063ca46878e4b1e2a0854191865b0ca21b4432b85e31fa2008406c5005a00a0f0480a4ff38b363fca80acf7307ea10cc3d68749202a40661d190179d4a2aaa80ac119062e3122809c69b1eb140161e09004a0231a9c5ba5005a00a100c7b983f509ba4034636500f817a3352806c3a31f5a3f023b1c2990986196c63285ed0cc3087c3b1864c85170a2c33082dca00b100c7b983f508661eac3d6874909aa40141138fff1f7e3f0454083a301ce2e441b7828703d2079c058814b20170b2c368835e9fff3dcc1fa84330f5a1d24201865b1ffe402616580b103d1401e0738ceca00b3dcc1fa84330f621cdc3d68749044e40140f483f508661eb43a484d51f7e089c3d888110e6e06ec08c8b7109fe03ac3328ccb024230d433a862b1da1401620184290cb6) (ReplayFast.packedGroup 6 0xd8432a864f0646178c7a882ea8c2b109420281dd1a3e1a5434c83471ea2379c175c6af1ea509e668b8daf008a00f4202842503ba347c06e8ee91ffe312413c82e505d60bb43688dfd05023d4c30a8eb68687369c08c821f087e345c8118daf07820d0a6d3c119043e0374020843f084a10140ee8d1f0e063ba213cc42503ba09e41a183ed01ae36bc190801519e6369c0fe504193ba414c5634cf997c62f84134826104ea09cc5ee8bdf17d633e45dc503f89fe2fa281ac0bb156d18ce5398a0f02fe2cd221fc21f087e3dec319443f887e29cc81a8b34a05729cc8158b34a06b087c55b902ba0823a921dfc3bf1b8140961f982a49ea3199c7a842a987e60aa2811c2e7043e2adc02084250d362d843f980e11ae6155c5b1451d8782147280cc00b02e140561ae804906b53fbe4088fee87170bf417c806b0715036e00a800b01b53ffe010801301ad078613c81e101ad3fde1168ff69ff3101434d8fe78b321b9a6cfcd9f07153ec668b84251f6211127b0c11901ba3dac7b04fb185da037a2eccfb10bb110fe1de843e9bf30c246fc4cf9900617a40168cf89fbf3f7c2b8856b16d13f7e513856914293ec67d8902a887f010421383fd061210fa2eccfb11669060e0c1817f151917462ec85d10d6d3f462848fcf88ce350a310ce950df216bc31086b685e31ba41784f9d8426084417c4f3d8b5e1bfa75fc10f1d7d362612582fa85e30bc41c747bd8a12165c23385288d731ae41bb41a98352069401345ef87ce0bf228ec31f1ff10d462098f5c8687010c022835e84f30f9c14980d70143010c80a4041843e02841968119080a3e7418b8fcf17c23dac2cd80411782046c0148bfb189e09e437186e718ae193c26c8c4b0bde3d7c1a18c3104461d9c3de851c86872e341a1827107da31443768d8884f3087c7e780a102323e7418b8be11e7a0d4434d83531862304462d86d118a60a844ee8157158d010610f80a102323e7418b827918a201043618c56808304647ce821f062e02847e78be11ed609bc618832d04f231442f4803304461d9c3de84c30d361a643158f031896010423a84ad189d358e2cb8d629f9f087c08c8f9d062e04643ad85b308523ef27d1c00b02213e761de80a09ed702ec05e8abc9c0b02a47024f6197c210f45f84f3d8782028279ac56b16f9362e10b8d8a9dd3166c224864f2099396e3a48ea49c6b27b42b08afc9c5b283c70ac56116c534be21481ad1f9d2e0e3538e2c8f370fcc219477784720e323b9c2391e691d6e08c8f6a8e5f0d64302835c8aef108472d44cf863e3cf222fc2890eb50a9e35c8378850b0d6c1f68217050e0a9209ec665158503f670a811c81431014142821f0232028407e8317027a0fec05d82890ee61e6c15386e70c863d82153c28901760fec08c859b19be03745c18ee8827b028471a40fd8142087c08c8aeb05ce0c5c7d18c4881431c0c10f80a1080a0a1437086e30c8615f42cd8f9d157a02f46138d2f0c6a37340a5865d208608bc3a6835b0e6e0c7c08f812301ce01d451c8f9f05010286381821f153202ec1fd88d911aa1014142832d1af21b843718afb0c86166c7528af30e8e1d3439b87770f9a1fcc2658123099e0aa41538e710aee0284029802d08be0f4c10b835f06b6052c18f8adf04461d7c397870901fa061409e4f9d87f602ec1448f619d4a3f1c1544cef82ce33ba7a1ca4b1eba2bda3f4c23d04761fa2799c069035d1dce1fd87470ee6078c79982a28f370fec1ad835d042e052c3cd81e29e67052c7f34ee986320c7c3ce841116690a166e0821f02321a6c18b8e351dd20a146248cdf1f453ba61738aeb207e1fca71ac119043e0c5c55b82e7204627726cfc00b1b5d367618f90189a9b1adc7a94d038b6206b4102475b8cca1d6a66bc31f1d111c3e387807c8f373f1c15146bf875a22021d7c5b31a150d363098ee8857f03ac08f421f875e194432b82bf1a32046435f8303171a087c2cc834d084e3ca46828f83068a11642298530869b100c146822706060b0c717836307c20c8c6ce80d92096353210fc6bf0606100c146822705860d3415f8d19043e415c3a487ad0f360e6421a479b844e38bc1af83211f391afe1a683f5057e346408c9049043e089c20186bf0b321e6c1cc83b3086a3dcc3d587ad1f6e339c3a484d51f7e28747a18a8103ba10a42d98cf3206e080411281b50a1216440558f648f370d341fa82bf044e38bc1af831f02963dcc396c4330f5a1d2466846bf869a0fd415f8d19043e1afa1a6d049057e34641a683af857e346420186e70b32089c82e821f075e0fd435fd0570e921eb421a843307323ccc7b943af857e346420186e70b3215f4113905d2092087c82c8b5715d6410c05e874d0e6e047c07080e714e610a467942bf857e1b4432d81191ead0afe20182270d3641741d783b3057e3dcc1cc84350f56339c3d6874907ea1afc08c879b20a62bec5a18f430e5a2a2a3cdc403044e087c82e83af07660afc7b98399086a1eac3d6874907ea1afc08c8a0313da07a40588d03050e0d2439689ca8d7f0f8c80443af843e0ebc34d822708060c7c21183590d7e411c3398023002205c21d7c403044e41741d78fff057d1afe1488fe30596077c7ce467388460c7c34c8eb71e9e40921d7c3af057d11763368c66875f1a6c10f83f520ae1d243d684350866)) (q (ReplayFast.packedGroup 6 0x178c3298dfc9ceb0ca41f64e6b8bbe00941954b9f87260e4412683e7173e0b22734c22b0d3d396e20b8e689bbf0fe42c78f6e8d6b066c2cd81dd0b6214246dc86b50b2212f46924d2387ea3f0210fc31b0736087a499c7490b1d230e0208b1516ae0fe405e906109a922f61d387419ba238e239ac20f042209f20f0c15d03c1050611480d5058d00f601e80d8827b106c69140e38162010c0f1816f0e8e05047cd879c80bf010409e80e3154624cc55b83a9086a1eac6738f3f01c60104551813d12662adc1d484350f5a1d242c78ac70f621cdc3c487ab0f22109c46088bd0b66230c555840b1bbe06ec02f86a10d4e1cd4564405f863607b41bc837702f6017c10280e10242047c05980b91caa053c386870f0e82157c0c74e5587f2079a6efc31b156e0ea41fc89dd040205540bd833f1b3f1aec3db48c3917e230c1238d9f03360eec78b8205064a04240858f8f1a9202440eb4d9f93ba3ad4689c5611591336e321867492671004381880681c739d4071877920563dec72d89328e6b06746dc471f81c2209c6b9817b1cd62d8a151c62b0d9503961ba837702f61a843538f7681c71c7c05d80410546410409e8e75048e1c7c151873507760fec071840f19b5038e73a811906ca02ec1fd813d059e22944548f6b086a2f8c61e87ad0e92367c54381e317fa0394071814f02b21c343b6823e8e6b02ec02090411fb20dbe72d8434854739d438f80bb07f601045398b150e6a0eec6898b5d1f9a0dbc1e782a29a2704645f18fcd1b3e2ff239ac041162a283c0aa81e30e9a1cdc7e6811e8e3f39d405d8ddf0e6a1c7c02089f91a2e0eb468947398e7210d239ac0bb0e6a408c72a4b9b83363f0a39ac3fb0e6a1cdc3a487750f62078c2198435066e2e6a72acfd92095344e68984349bbf39d408c813d0176010458a871f1caa283c5f081551bbe304272ac11900822c5420f80bb0b661c7c7ec8e551a2e3d2c1768f5287af3a1c1eb504b886a344c68b4e5b9cb61eb2824c48d0a01410652d840f06de2c927ecc3a90756283a7e6cfcd14e53dae1d48a729ceb1c0c73a4ee982aa304273ac13d0832100473a4e839a3e3ba2403c4191ce904f6741880714722a64073804115460fe409e8703156e352c676413d9d062a644038a3901ce3dac08c813d062e3f627b5c04115460fe47b58abd19ab335426a413d827a100422486431ffe349c3ac5005884640127fac417076e11027bfc15d0d1e0cfa741c8071ed21fca403c77915323a0c55b840d00822a8c82081bb1efe3fd482487ab0f622b0c05e80b919ee1cdc40880eb0cca048414580510cee19d431586290c9a201c03e50498ef22a647418ab7081a3fd43d88ac30e6e0afa823c58f158d0b7e34582dea0832adc20680411546277481fc3a71fea1eb43a48e389cab283c0aa8e549e973d2c1e2503587462c2238fc19b0e3e209a3bccd170e3f03843f942a3a06a078c19b82a30e3e1de281ac0bb19a9408e0cd8fc3023d340e2108d029ec305540ae8a269d07100438181dd0836347c7748f611d053b2e7398fc71d953a0e20d84011d050bc61238e1d05f60f9c1784fb19f6238727d7c1f102f63a6c79186e91f5d3ffe69e8ac29fdb296c1cd8a669f6b104c3c88ce706ea07bc11c80e105ed3ec61f38f229eff0ea455b4f3b875210c2762c39d074e2cd272acbe31826377e0218dde9ca30c947914e0585da0c5a6fcc50d0a160caa179c2f31c09369e06f8dbd086e3bea686c6a11ca933e60a781590e2d331619283ec973f035406680271a920c940ca8e4c97370f3c15146799eba2c9216fc21706790b6e16f83cf05b519ce7e7858b1ae1185676287b68b1f0fe40ae81e6887f102c218434388263cea19dc17b1b722d82175c74903cd0b9e3a5878b067509e60c585a706f239440f9421f885a343419e41e19a620cfa050cf0f07d9011600f801101b1010602283b30082011420f831f080a07847918247071e0b9c050827906ba0d6c117822d04da35dc2cc821f171e2e7c3628b9a843f1bac10f4279863e101434a86990da21b4c37586b30d621ba410f81dd0b1a077c2c781b1198a1d9210fcd0b1efd028602080451bf2078408c821f080a0c7c20f80a104f2166c22486e30c9e0bac5c78b81206a1afc1d6887d0ce50bae20282790b361b8c224864f05ce0104022831f1e46078420f8d1f07da0b943398d171ade006c7da42e7843e01040228df9083e0c7c123838f03c2046420280a1171a31245f0903505d60d6c11782e685d70c7c202869905cf1afc7bf4279880a0104022841f0232087c18f80a105d5078608c821f00821014022831f083e02846968f231fee0b9c0cf81951232245481a802717023fb2050c0a103c10116020843f084a10140ee82cf043e0cb402282790b66345c101820105d6166c68583430bb233e481a83f5086a1eb43d887491022185437386430caa193c6d38c570d8619e26d3c42503ba347c17282ed07da3dc47a983210bc61abc0da4615843e1a6c05d9040868710fc0ee85b300820114175859b1a1610142128d1f04f2080468b810904063abc173819316c6009c2ab902316c20f041b142eb843e04647b5903e84f310fc20280410e063ec2022c041087e109420281dd1a3e087c08c80dd1ffe166c6d383430bb216cc68b8203040236bc0078045008606d413c86150dce) (ReplayFast.packedGroup 6 0x3ddc0898b5d0eb230243328fee856300fc15883bb1f890ac602f84dd007e0ac47d384350f56339c7a1805f09ba00fc15884350f5a1d241fc860f1ec2079a307c05f09ba00fc15884350f5e1c6c68c868b0cb6108c1b2811905321a5c08986630c4e3da45fe8c0904e6098413a826917762fe46018bf700ae00b43078bb50489198e68f88a701ce2e12313c6a10d661ba43658ea10c4a117413987711dc62482290c01f0032043222ec45d18c90ac6820811900be01045758919122a29cc50780e702aa0ac40b9811317e50ac668c865b02321a5c3b881131f8a302413a86bd180500f621481dd1a3e202c0cd88270b321dfc01e86e68517198c3138676807f017c8208041023200fc5698b1507ea148414582af9d0e2c7c3c684d485172c541fa8ad3081a10a40ee865b1a3210cc3d587ad19ee1d2414582b1164e07a40588557165235cc07082af07da0b2c3418e688563346456988ef0852077415888270e2b038407283ed055f0a1c7a382dc85172c541fa8ad3081a10cc3d58cf71f36346421481dd078a345c070828b01ca1d8c1f682af186514860208b1507ea2b4c20688ef0852077468f85b3023210cc3d587ad19ee1d2426a8b1f09ba196c126819b0776209c35a8771045607a405882cb07ce0a3c2bb8110849b346432d8b1507ea07744fc8fbd20a62c9c7d08520807f16cc214805f208201041fc803f049a3dcc39987771f363edc216831b0f561eb43c8874909aa18a64108200823b0fe421687af0e361ec439b87ad0f121eac18d82990d161b4419f821f0d96053c0ac862b0c521c546c1811d0ece0e546e9482182f6067480883788eef017c820803f049a1ccc7b983f9008210cc7cd87ab0f5a1e443a4858f0eee2d0c18d82bd02f606741bc86a716f91dde01f805f2082093402081dd0b66166c6858d190e6610a415882008a43166c2c885211a651cce020811900ee3e6c1e2901e80ef10a42d98d171ee60fe432d8d190d1610cc7cd87ad0f1201da126c3f9023209ac0cd83bb0e66236c1d484350f5a1d242c78fbf049a2bea399c19b104e03841dd83f90852077468f8119081a1ccc3bb84d51bbe24941d48599085a1eac3d68cf70f1219343bf86b5007a1b9c405c6510cae3d3a01ec68b0da21a5c19e833f042e052c01e46b5904e038435a403d8dd23d3c1488641059602ac01e81d68eff10a40ee8d1f20561b923bbc40d1f591cce206819b104e03841dd83f90b6610a40ee8d190b361a2c6858433049a1eac3d68cf70e921e242c783a90c9a0cfc0a586b507761acc5be855f03ae026c5b4464d87a60c643bb82d684d716cc2148fd91a2e3ad4135840d1c6909ae75a83f9023210b43d687490f1213541358a1d068315845ba426b8cb634643458077a06e07747dc8d291b4900fe1fc842900be41040208919068200fc326858f09aa2d845ab8d190562209c070805f20820fe432684d516ae346448c858f16c210a40ee8119008216cc1a08aeb166a0c6c01f82b1104e03941f68287082201dc7a98db90cbe2d8c16e877f16ba1c4c2d285791c49039670380e3803a005c08840778082017c214904112320d041fc8b35063600fc326858f16c213545ab8d190562209c7cd868b0cb6046435080e30e661e1c410871f067a1b2c10b86250c5601dc5a740e3a082017c1fc864d09aa2d5c02083411f363464345865b0b1e2d845758b35063600fc2088917122616cc08c879101ca08ec72a814b029e0564135827504d2038c41188290f121cdc19e811f0e2b0a6405880b305961c5414387670f3a08843118bb684d70104214891905622cd418d880b04d6075a405c041085224641588f9b0d16046407188290e6e075c38fc07502410ac60ee8d1f0332064c70383ed05620a3c1578d991a920244238804e8c9b0d048208aeb166a0c6c01f8411085201043a387911f361c7c3a68737208219348118b568c9b410402f8aeb06822cd41fc831b007e01047cd874b0e361e2c3a687370e8e1e4467b84110852046432d8d190d160cfc19e815d042e2d840718f530cbe0b74143900281c72bac59a84110d421b2c1bc86250c5605ec5a78827013601de23384b500da369201fd04115d62cd4208831b07f210a40ee85b300be0a640208caf141e08040aa83c518262e446da80e30452012c01f8be31866317403b8bc28683410402f891915d60fe421481dd1a3e0464461865b1a321a2c826819b0776209c1268b610b1e05743a5864d0f160f342ab834116c6085c69786b307ce0e4c6b082ca849b209c68c865b09ba10a40ee8d1f0d2e1dc41c9824d04b236923b8c6e91e9a3d3a326c19b104e03843a3874d19ee34e4408828b0c9a2d842ab8b630d661ad67a98fcd0725193668c84c306ca246414c86b516ba2d8c33285a505b619dc33a84f50c5219346df87711015413675a8e2c9eef039c0f781f51f9605ec2ce8f76a097119c280504180be1c0c6d142f58cb20bd26d0c3ff1b4140d61ce8378a05719448265023817a047a3c6c74d0e6e0afc592474f8f1a1d3c71c42e787f205541738e389f9b08e432f82da9f831acc6dc4ec58d0e14441954633941e18cc0aa8c251d8a304a7cdcf9b206a2c527cdc3a9073e2cd2762cdb71b6932be7628cae9edf0c9c1c74f4b86360cf279fc303048e107c6954e87817a2c7a65ac47b19690bd6146824b05ea)))) (q (q (ReplayFast.packedGroup 6 0x370c1a141ef882a07ba62ac5a7031607da628ce851a2a1e6a5cfc429173d300e062864b1d95198e20e83ff1e350e1e2cc8d250dc50b8e347866283df339c3c8879d03de0b441ba4183870e0b8a0c0c18303011ad673586b497e719ac6134771883a1dc25dbc3b7077a0caa3b2c5210eca178a5d5c38907d9230e5d58f328307060c7c943898712230a32ccfd90cb22c5203bc40b00ed2ed60068fa2975b0034005810e9757007400b810c8ecb1d94010810c84fb09f413d809b0c612e7e0ee8e82924b0f0c6e049138b5e3a52461c143104520a61e0822d012209ea411c685065509e6209827890430fe4714478d8b3214a23bbc1951ca11dc61de8e7c8eb705fc7da473380de353a38fc5b11b711c5612a83928cb310ac3ad411d87e21c5408e462987e20cfa26ec17b0f6d0cce1cd8b4085eb2b4c1cd8ade85630c6439d42af85120fdc38942a58eea1c4c19982a484d7101c26e405f874e3de471c403d807a017c158826b02320c0c21382f5080e0464213828d0716347432d82ae85eb1bbc31484070606109c1468b8d07da0abc2cd8d0b0cb10abe08c905084d700f402f8427051a410402081dd055e1c7c13580410e3e109c146830303ba046420382f507da1964828471f884e16cc1009037051a07740208f3f03363ad420383ed06fe1c7c399875b9fb20eb44fc47338606312238fc041162a24647ec8659203d1c5611c864c85eb07741468427080e0fb479483031ea63514695868502120bd4195800f01b2407468e4659880e346432c86b58d063d42326c31b081610fc76183768c53007c00c8ebe8c1f33a421f42b1807a017c1818c5a855f101c68f426b9cd6093620383ec843f091c1dd8f16807b017c203803c81cb0ea421a40778736185201fc59709ce412c272403d807a00fc3ad403d81ca0fd4820805f008201dc01e82af15a500f61fa803d1f7e0ea47bc403d885216cc1fa840d08661eac3d687910e9213541d4803d16761ccc18d8628823b0ea421987af0e36087c6c586ca807b0ea41fa840d08661eb43a484d5124a377c3c487ab19ee10a408c826b03360eec41386b501c2193401e40778852077407283f5007e410402f8041023201dc569840d023a346421987ab19ee1c5468b411d80822b4c20688ef03ba10a468f85b307ea046426e865b08661eac3d68cf70e9209340cd83bb0d6a1dc41158e3303d101de072811d2082017c020811900ed04760ee84291a3e039401f904100be183c15888db075210d413587ad03361d2408e86798b1e2bea158c1dd0852347c2d983f5081a10cc3d58cf70cb634642cd868b1a1609ac0cd83bb0d6a1ba43b883a90bee0ac2307c4dd00bd0396820804115d62c541fc80e516ae13543a38ce70c1e29cc20a903a8c1f41040728041162a10a41fc8b5709aa1d3439b80bd20010396820803f00be039438f8aeb14e6039c08c8041162a137432d860f18922fec1dd8cad141e005c005818d82aa05bc60840e58082410458a83f9007e017c0c68b35063634643458f9b0cc62d847f080e48cc70fe441040e580822bac68c8b3508222c5418d85b30852077448a89190232198c7a9865f1a2e03941f68fe3050e349439d834d17561af45d646639a321a4c26e865b0b6610a448a89190dd21d8c35b834d18a631543368c508563329464f8ca2831b10a448a891900822c54575904d03360eec08e8b610b1e1d1c67b86b50aae1acc5b1411d8776346432d84dd0d2e1dc45cf403f807e4104020811d031a296c5698b151d0e2c7c07383f519a9063608e82b1208200fc1fc8663031a13547df8a8101ce33b41a4c5a916e106367d383f900821d343a487370f5a10b41cd8fed15be2cec0739022823b0ac4820803f00be01047cd871f1f4e0fd421787ab19ce047433c8a5a823b017c820803f05621c7c1fa8fa700823e6c21787ad0e921eac68c868b0cb6163c08e8b4315162bec10f8349042e0a1c804411d807e3da4820803f0562017c68c84dd0e3e0fd47d380411f3610bc3d58ce70f1a1eb43a487af0e361a2c32d811d03ea07bc2ce817b03d2079c058814b031a36e43bb85a715f91dde6738fcb168a087c1a4845d842e3dd20c6c6a10dd21b2c22e827303a504761fa80412082017c7cd842f0f5a1e243d587911a321a2c2cd865b114e22ac533831b043e0cfc10b814b023a06343538a8d0b5e14246dc852b0342065c3bb418d98d61edc139817b03a5047602f8d190d160fd410f8217115622a445288a709ba10bc3d7871b0f561e4435087630f6e1b2c546818d0c4a04723c6c0411f360f147e2471f80823e6c68c868b15d62c545398b3501ce0fe418d8e5316c61c7c3c68b61104307842c7478d8b5e105448a891900822c5468c868b0b36196c26e85090ec63ddc6dc87550342065c3c4833f067a052c10b852b0eef11c46cc8027019a0b2a3b1cd190cb61ba43578f4d1a491c7e58a86339f360f1431942b1807e410402082b114b62b4c58a80e707ea010467685a916490ac6820803f07f20ac43318fa708660fe43d587ad19ce1d2426a8fbf1bbe2a040738fcb03de07d45ba817b0b3a3f02331caeb14e62d5c0738627817a3352158d041007e017c26e82b10752183e7ec8f6b07322bac07384150c1e2d842c787470e9a339c39b81ef0e3e3c7a307caeb082a039c48a89191a32196c08c86970ee2) (q (ReplayFast.packedGroup 6 0x11060a580b103c904ae1fd8c0280c71004381844080b3192c71140018baa173400080590c62018c0958e570d7e115c2d7855b12390166000805909ee176c2ea866b08a60bb468b8e570d7e124c09585af0dde302c2ad8851125603a4451449380c62e9437482751b0d114e0008453171a04aa229c6ef18b504ae2cd8d0a80c72e943748d7e80b3176c2ea881900c5000672b85db0baa19ac167806309fe046435f845708aa114c22c812b09621f1c377854910f206ec02c8c6f178a2e5401780011a161c9c3f385190da631ea02cce570d7e116422a87c70dde152443c81bb08ae114c5e5800100b21c942498c729797116422a85491cae1afc5bf8d0b0aca166449b40598dde115c02c802f00f636343938ba10fce342c28c86d319311f1e22a8453193a2f2c63a8c7f005e3632258ce570bb6175433582cf00c613fc37482678616316a095ce5709fe1afc22a802500361164652812b10f2345c2d785490a961acc0d740638baa173403186311902322435e86e9190d018e22a8c771cae1afc22b8453096612c404d887904ce14d4620861100c61f1a653ce570d7e16742d085a30b3e3b7a652c4ff012e13ea638c40f20192fce0838d168c1f0e6c1f8860f0685250e7c28ce91d9912466388c770922320249ec3f51fa92486653843092333a843fb48ff818a2fc2477c5af08aa11640d18efe91b733f480043af83ba0eba43ac56f0aca21d2455c65f09e522062d78ca490f315bc2ad887890af02c473846bf8d7e215c48c83f5124222047e68435086623fc1d4840d081e23bc46d851d11551afe42b891907ea248435f843511030bac3d648578baa176c42b83992006236c72188ef07f22484666893d07860edc44088ff0636104419f87870f222e0c4a187030b5e2fca666c0250026360249ec45308b21a2c3478ccd1279215e223803d10ad111e381844690af0c5442b50038e06106480184010889400e186803d10ad390e72183150a65390e1968e4297631c0c6bc4921829624845d8888102aa382c4774d35862a34d26f6c3b11bd940062ea85df1fe71adc73ec4291d5d38ce202835c9c17114c22c869b199b16642984cc183e6339c3d5900c84f30c6c1cf86a704f124860a58cbb127a24840ae88ee92430f044904cbd8b6238ca490c4571242052c6664cbb88a6116463cc5990a552ec649e8157110116e60888d168a6f395c48c85990aca243224fc10f18f1124e6c28536891f15f437d4457891a17542e6863108a616e424984551762115c2474493892615b42b888808927127c04a849297af106c7054493a09216e2247c45317ae123c2498cbc97af11542298cbb093233025e8c4251d5d0bc621182f0893f114c22a8bd11fe6125424f849b196d2f4e2d785908f1b114c22c878c97a317342ea848d08aa2f442478bd697a317342ea848d08a611545e884930c622f4a5ebc4990c622f5a6e7c5a3082639f22ddc42519e516e622a8ff31b9d115e22b84590b7216ec2c84ff3891a17542e686309fdf0c4411382c69dbf115422c889b125615bc76f4e2b817a38aa76fce3310e1390e42b804111dd24de2ad89368b8f171c76f4079823601e26c8c059005a36422f5c69b1c8500d62f580349b9f32042498c7688c30b3c4014035806a11820bac04902e92c062488038893b179c24e8dc68aa32c04595839f161513162a8869082ef373c6e3404d809a05da230c4c508c1380e24e8e028c27184c30e827e905720ac2984fed881e0fc418d842d03de1eaa7ecc40d08660f2416e4fd5881e168c659445f81f2117a735c41f1cd53f361d1843e9f33100c6828f989f9700b403d46918c221a423fdc7fb0cd53f162c585810a513efe2cb8528802f005c80c4fbd88021b82721c31f076a390a7dbc4250b66345c10081931f1d37f63278dfc9f6b195434b86e69f5b0fc479d4f9d8e0635ba7a0c16b20253b660168ed898ab104c62a477787761dda677c3c119dd3cbe14a8f409c970ffc7974331806e0cc2720cf9d1c81174e2018e4a8a4b01a42924225832608921f2c5d307c93e4e1fa8f929ceb077c73a4cad8ade32b27d3c3fb03d138d671a8cce9f473a145524f939ba207a26f9c1611be53e162078f1c9eef039c7ea4e7d9cfa16da7bac5a31d4d3db63fb85b6808f14b4295869d008e11ca7b5c3f519653da62c585810a593d8e1fd81e69ec310143734f47994e10d2645c3231b3502a605483ec929f15b44a7450d8a1a322a4a7c56f129d133e0ee84ce9e4f0fec7934df38a2237ca7a1c5f70bf60d6a79fcce90f352a262ad856515113cce201904e9e37101475b86e69d7f083c75f4f118b461c840f8422d845a013a775c56d1699034606880269dc7108c1c64c8b8642322a6f9c3211be53b2e0d981488f771eec76b4ec388063db275fc21104f53a863a48e849c6f100c71b4e8788461ab47b74e8382ce013a5e3cc01178e2fa2734c56f1cd12f1e08d8bc69cfb1d4c0f94ceb881e33aa735cf4f0dfd39a62ad8565144936b618f8dac9ca3156c2b28b5e9c6b339c7f94e33833a152a714cd1f1f0a0fb26efc067026d268e2b2856d1345374e2b78565138d36961138eea9b17168c2078f109a9f15b45344d4588160dda699c56f195d34a677881f499db15b42b28b4a99ab159453e4caf8aca282a656c55b13b5005600a8f62994b177c2ea86b6993f) (ReplayFast.packedGroup 6 0xff608c8011003e018c06b8bec876f0464008801f06ca018c1d983bb01ae08445ef8011004605bc5ed8be104ea09cc5f58bb90c12015c122876f072a13a2120c8af02aa217211fcf0b04e62dfa031c0bb00c505c6675843480c7018c0b883b307760edc457885d116a0fc411f8883081e20042078c7a847f3ad42b088ba82e3018c08c8171115a08fc21088830a42039c5fe423f82e2018c5c781191a3e312418b843b18d905c61078063186600cc1088c3d171e175c2e785e1042a0d94167841f1e4622041c781710eda35741108d8318ca17c436e8c6882e336fc120823f18be1824028882d18c612a45e140638bae173c2f08215041e0e6405d817107fa107c03188b5075222bc202888106b61b445d243fd81760e641088215082e220c0ee8eb508423c5c1c7885d075a22d465385d7042617841fe8920882f02ec45680e7023207b42908b8508f622d420b84898802347a23dc119085632020b8c399042208540b88423071d05c605d8399042208540b88f17110606ec1078ca51176169c23d848d013609ec211838d02f6122418488b5081e3302244c8830232083c456852101ce30145fb8ed1177511ee05d8399042205c465288bb0bae006445b84890e3a30fc23d88b88e3b0e6405d81710422085478b88830e3a03a445c471d8732085405d8365042205c478b80190bae32942448bff1e4605ec45b88831176169c35081f10eb21d5c38e87e51fba22e25ffc8830232083c456852101ce30145ff8bf71da636fa652c2151d1105c605d885d073200440118215041e32941d588af07fa0d647fc8170994f0eac4574ca590ba0eb445a4c5398a60a846184c81862e2fea63fcf3f03e531ee6738f5d117130b618d9034983721c46b64c0f8d5e1bda5e7c091045209ea5dfc69b19e12ef61238d68838307045df8c2d038a303a0e0cbcf177a070460d4bcf837e06f45e74c7785fa217c17b4c7583160e7c353841319fd31be77881f2988702f47c94c41881a3142468c3c311a10a5614a8dfc83fb109408381fc980733a469e441988320c246724bf582f21bea288c511034e15325e5c6af0d56178a22bc0b11a1d11561468457060e0bdc68e845505852f163218ff8976f14b477285288def16bc37b4bb199ce34f25cac5ab0b2a1bec0bc86fc926f374482942c1805a015c77b8244856b0ad416083ec8113024c04480268147028c021800082f31864372863502f1078e0aa83a71ef2078a495c6350c36178a303c053005201e22dfc4e30c0e30d22c9c429028913e62c984f90b7d067e0ca819f01a124866d686b6814f18dc05384c08003000467a491b800239aa486c0011f6d23be0008ec291c7000478d48db80023f92458c0011c510e1e000838690170004405476380021d8a0d4c0010351228e0008de0913f00047a8489b80023e3a449c0011c2d22360008f82910300046f3487580023e52438c0011e9d21ae0008e4090bf00046ca474580021d121f2c00107c921460008ebc909700046a4484780023ada420c0011cc514960008524907700046cc483580023492382c0010e0905e600081788bc700042f140278002009a3f7c60900ae00b43f78245106a0e9403e48358bd237c439347ef80ae17a4016876d0ede35741ca8223075601f23c6c0670fdd146e77c851a8ecb1ed41cd843e8df3015c01688031f96188c16781191acd1afe15787ac8bbf0fd47ba81e88bab0a3420f85cd971a0fb222cc3e707ba0d62068c0010196034222ac0010c0236520c1c00f1b25004e0008e871ea1000672b86bf0026060c000845508b217342ad85651146227c47785af111a152c1d185991976342c0e78b8e8b9b395c35f85cd0baa168c0008cbb02963a9c66845cd9cae1afc000845908aa16bc2a5817b199e339c3fa85378b4616da275c14b19a1127e1d48920875f0fd47e641838b9a004a012c1071d6100060008e570d7e14dc1d788930b4615942db890d0fee1e3465d87490d36052c72a88e28027060c43a8025002632ec3c6869b02dd115e146830705f9060e72b86be804303846bd40018e06060c3318000803716cc2ed40018002060c1ff801b0042345c088886b17e900060c180010036008424f8183108e1c0c24984ff11350ec66228c9505aa30220d8c3ff1a59060e42386bf124a115c3b285df0fee1d2471c8183108220ec1fd81e720a6052c705884a8307211c35f892508ae1d942ef87f70e9238e42008001004a006c75288b1106a162438185b30b5e220437c84eb036221441d8831f030636aa41ac0010bb51d9642f88351d5621c222bc457124a177c3fb87490eca217c71c8bb111611d9622b85df0fee1d241fd81e7029632ea2efc8470d7e329c2db45db8e06309a22bc5db124a211c22b86be8bb724740008eed1235159e1fd905288af115c2b3437f86fe0fb22eac565126d17360008f530b66236a275c5d50bb6177c2e687650002115464b8c7f09d6302a440c001083a1bf444086f9883a1be248ec7031911246e3818e8b0afa309a468c4191a6d226e010801b0222000422a8cbf198613ac60648478002310a275c4eb11362344073884690d7106c0ee80250bbe0a3428c45679236159c4354879820e340a428c3fd1bd916ee08385ba90331c0c71347c7881e1e6a031c30900c514665db83ec8963103421944938e0609aa229c0bd17d1))) (q (q (ReplayFast.packedGroup 6 0x30da131c2611889090e62c80370efe3232054c11103f202a210ec6c3193101e62568c86806f316460a8037190e1fb413a8bef18d600c413b8bc9039609b41318c37066e01ae6228c0900a61fb45f780790e4e1c946ae876b043a088c11082990b8232441218357076100de01b806b188a20cc3f24037806e1f9661b87c584da316201bcc15006e31140e2c26318b100de01b87e518f900de62c8277179200dc643812d0fda2fbc0e2849500ae01f4768872519221f140068eda838b071413a8c6a9067316413b8bc9005a01a40368c2b176631f23f4c6c519311f962538c868eff09cc3b1c6c918d5115607088aa82ef00bc0bb4253801e002c0da41bf82760db40df819083bf107c14682f704a6101c22a884103be331222ac407083e0a345c68d6b08a91c862d787208bbf0fc42ef45938b66164a39ac1dd20411c860d18fc08a2316c428845eb880a17aa0bac1cf02e91b762cd8fb48d8f0f8c43a40a789ae029a329c6531e9904761d1811c8d7b104468046b584121fa2326d0371f1518a610a86b48c431d8c13545df873619322d5c4270c4101de1f880768a430e945c144f9880e1dfa222c3c11fed0f962f083e4887316bc08a829517950ede2d78bcb0df50dce2d78371880210741b5c70317ea176a1accbb10fe90c263808b9485ab101c32d8e3e8537084c10a829a85a3035c42242a5842608542038b8d053700841f6423f8b5231ba0d7c595008a17742e787010b561b9427c865c804310a40d78c5b0422006400f84270de2045c5fd8021053506be11f888f008a006401182a5084623c416883c110ce06bc80b42d191e2084461d820f1862006446f83c504f206ec04a827f178200b47098c4d0ed2313a152c10d00890a6e1088c3b084e108c3768701110a231c62c88d706d60dcc71a410d8bae173c39a86c71d7d011606b823f108a043402284a9080e101441f829b0e02214c02f88331cfa156c426429b9a2e037c7028c5a808b035c1fa8213042a083c41b840f08661eb4168804518722fc45d38ba507da101c2028839107e0a6c1508c93054a1b7464d42d181ae20dc380893d10a5043606b823f108a0fd41088409084e10a4211883d0a42210c21987ab05a21c0408642d18812311c5d38c0b05a20b543ce8c9706e21bd464e423f880210743818ba51a3d0436378810c82470e6c18d862881af08fc10983090246109410a81dd07da101c01d81190022007c06b83ef076e0844473835917be07a43a487ad0fee10d42198cd306ce23d21acc0bb116622e420585a1196506f618182c28247048c1db83f5037a177c0f487490fee07966698896837b048c1db8213041e02c405e80bb127a111444a4123876e08fc109820f111e168c75488b5080e048c05880bd10ba0b2a091c23f076e168c75488b50b6e1fe439b87f70e921fd467381e903ca048c1e383f9029607cc46f81bd06b20f044334309876e08fc18484391192223c221c5a30e4110e618483b7088610341db83091cae08fc22184390426083c69187e519ba225405884459106101c40644398232148410982150b46039c8038b8517f6302c1f783ed08720c5a221c93d11090ff64538d3d125d0ede72b823f008223ac48a83a9086a1eac67383b7114e103c35e43b79cae08fc48a804111d60ea421a87b10e6e12a468b840701c2346c45f430982320ff211fc23f061210ea11fc41d0e06100468f8119076e14840228445047e110a490c3f50e59240e1f9900691f703ac3f948e7916a3aac48248b3817622ca45dc3f909a922de2d586fc915f403c7f84863875a0ea443148ad87ea078a444c8f1082223221dbc1dd076d203632d82ca88730c44378843902191af67ae892e821b084400c801f084e1bb4211810d0d7a203448a88d711f6214c1d880e7074601045c38bf911d60dcc7f6480d8b4620342d1893d11921c86390847a90bb196c48146bd8032007c0868211110a223c44483b1074610d43d888110d7a332c44b480d901a2112416c3a31e8d2036421880187463d1c2db47e587ea1eee66c843286b30854107840306b11d9e1cc838e8eaf1994712471d87662ef2363c0990c611756008801f01ae210c40688b2895f102c20684af082e231a254c1dd095117361fa89368b73168c293cf19086112be207840b1111105e1088213084a105a254c4291a3d122605d81e288f7168c7bb443b883a084c10a84010b99105e08382f6876f106c2444355812a3afa0e4c0e9023d03f6205840d118d0276345833e808b004400f80d704d60112031c3030ba900ee10a820f076e00ec3458063080a0d6a031c3b706aa108c10a821100c6072403a80fd1e2e04640088019013a00ec20b8735095e313a20bc68b04ee1b1a07ec211042a0e340bd838f110e03f407488e481fb03f40f885a70d66239a1aac03b076e018c08c8011041e007c06b835487fb006400f85b886ab2f7419c8be283930edc10882151dc6083c10883b70076018c1b281c917ba2f7c5f18bb90be20ce401682230ebe1d9c3b583951b7e365c5f38bef105a07362468ed683930464008801f01ad00ee21180630232004400f83fd01ae2e0410985e10b9e0edc10a8211071a0fb46eb8be317be083c5ee803b17b60cdc0e481cd03b61b245f5827717c1073634d8862807714541aa85271b6a2f940e6803b0be62ee424d87bb1b8d) (ReplayFast.packedGroup 6 0xec43140118032316c5c682a50022008c107807302de3044120807918a63e4a03cc0190db20a6a039c019171a00ee202829a804301141688019054a2e3408680211a3e101401d83c4808b395c02281bb003201cc48a888f00f20e641dd83c111e2237c18d827905c6035c1528845116a02541078019042209fc6188c3b1782086c10c80570ada05dc7098c4b103a313203cc01906aa0b42039c045003e00642eb85cf0422083c13e839900e6229c1fa80190422084c21887ab19ce0ff449788d70b5207d40708e4e80e70e641fa84310f661f6c2dc81e4808b00642eb85cf0422083c13e83bb078201142d984290032105c2ee85d70bc2043433583c51fe61bfa00fc01f003201cc03c840b095e175203cc019087601f4478841300f2223a03ec0fd111101ce039803b803210ec01d88450022008c08683bb0766219c0c688de80e7006401d80110046103c0398837021a0eec1d9885902de3ba44434073881a00640088023095216cc67e807910c210140b78ee91189007e1528019808a0c540398905008a17742eb8019111e345c5f9812d0cd623243328c828033036c0f68073120a17742eb8019003e19ac4648117180d01ce039807d015203ec06d812510da218442c813f81f2362a092c07d015215bc07d411b9aca33a466440fb808a24bc45380db11ae117c18888be81b70c2c02240a9808a17742eb80a9061619aa054cdb3008a0c440d7407d80e601142ee85d7095202a403e87fb1b6502a62548405015221b402f88e4815312a420283ef0b4201e40548cb300be103446240a990c202062068cb280fb12a420280730022008c0b78429042608540ee824d07de01142ee85d70b9e178443e892f1f0e23ac1d381e302aa10d43d987db17e612a42ee85d7041e19ac03e80df0cca1b6460f82a1182d01e65f9804480e7395c022807906160fd403984330f561ecc67387db00fa0ff4669893d112d01f646b8cd3119d01e602285dd0bae178415e8bf31cfa066c3358d4c80e71034207888480d7100c6d640618f96203c33a405b884e22da029c4250499012e115905c8087166c37340378462236a01ac6cd0d5100be09d805b0e1100b602d809f01f50036006802d18e600dc24c8c8c801b321c01b800d005a012c25a806a801b31640168c7300962f240178037191a00343b6876f0fce0e5424e86c90ad631ac030807c801b00dc646804b17921b0c64c8c5900863024096806d006a014c5f78cfb0376072c0e181c718d630ac60a835304c2311440182cf022200346da405398b2012c5e48037191a35840928461188900d662c802d18e600dc64687270fce32743688c91006a19b45f78da91929010e01b8c8d005a31cc0258bc9005e1b0c64c8c5900e61274781851500861c9c6ae86c9193a31ac3688c910c96188c136404380962f2401b8c8d005a31cc0298711182a0d3c7018bef0376072c0e1804318d60b34615407380962f2401b8c8d005a31cc0298c590f7e1cac1748e03039631ac64e826904c210f461b86f9188901ae643804b179201ac01b8c8d005a31cc01787e71e06130c64e86c319321b44648803518b213f40988bee80d731643b6872700962f240168c73006e32342f386c30d9232646358c9d06ae10f40308e030a3606ec60a835304c20f146dd8c4480c3015c131404b806e32343bf8c58806f012c01b8c6b04ea316201bc0370fc9013603480a9118500de0e28c4500ae00b4639802f174617cc01b804d0e4e1c943f38d5d0ed6361430b84631e0e088c6ff832f066a321c03084a718fa383c6df869108fa0a241b385050b4a12ec3d24061993217dc14c802d18e6185c26184631b0a1dac0e28c4518b217cc104844b174630240308081192200d414e864717de04c406d876918fa184470786910e160b4c28287a70cfd01866228c950762182a026c1c5188a00b46398037005e3b5a01bc02d093631ca016c037191a00b4025cbc904ee316201bc02d179201e4122402d805a30dc02687c5191900b60268c8d009631f42518073188a380461581c3005a20cc38c402d806e0134646804b18fa01cc62c84a3102e32640168c8700d609d419c8c6a8097012c6228037009a32341328c6b00c2326409f8816809700dc0268c8d092a05d401685f900962e845d986111856321c3f684ab1db613445f784751922148c2f6822105423b443af82c11b2206ec3b583650232046c7078c09059e07ec4614175806e013464685f9009611cc09fc4ab190d01862f8802d1db20ce43b0404d806e08746438245091a00dc26d84d917de32440268c371da206ec0e181cd18550136026833118890136122848d006e1824026813f0e4e1c946ae8d85046e119c64384a109b6136463e8bef192201841108c2b02ea30da11bc21d006d04fe02b8245091a00dc09f8c37005a01f40dd81c3185608740e6c04b08ce35da09fc243009b0914246803718d61fbc62c8c37009a07345f782b9046e1fa2026c0370e4a1dac1b486c51856326409f804c839b00a40e6433184b61d8a10ec4770439091601b88170439090e1348c58806f316419b8c6b04da00dc6468c59066e31ac1ab8243179230540158ba30bd212b4622805709d20cc4393872502f635743b581d3044609141968365078a10f464e44ad98b20cdc1308c6a86af18241314337806e1b24646426d84d2)) (q (ReplayFast.packedGroup 6 0xfd41b9809b081e3b343d587ad19ce1d241d2893b0b1e3e4c47680b108fa11244608f271246010c32a80fd0929112672b804110aa112424ac43d11b111f62878f8888930c1c68e8b8d0cae224a1d2c7b11022166466d86e686f7197c72b80d70e06245c226844f080e23041bd88a90f8e1eac69c89310b5213b21bdce57080a035c36d809b06f624ec284871f033a2eda1bdce5701ae1c0c48b840511da0f6c0e0805f11fa21fc1dd8d2e847f035c3788e570e06245c1fa83730b5e18d4333893111b2103441287ab0f5a339c3ef8d3d1152077411f83130db6101476088ed0a1224ec34784728627395c3738599025d08fe72b80d70e06245c498866711b20fd41b988250f56339c69e88a903ba103437885af0da63b04284812f92761734757887e81af395c04d85af0df6107448b8dbd1152109c46c893106e616a407c817081531bf477783d901ae164431b86e48137395c35988fd0d42026c0bd80a911da16bc0e0893b06aa01dc48b40a9813615142d78e57080a02a4097893b0b323fe420b85fd08fa070c454863703ba1642054ce57080a1aac35785af07ea0fec48b88c103ca10743818583208a02a447786e11e6600f41898854825f04bc04d817b1cae1acc47e85af06f6176c48b8373081608fc454819d0b9a21fa11fc40b1cae08fa1bdc7dd0136395c226844f0cbe24c42b584ed10fe16a41bd412f9cae101404d817b0d6623f435087b50f3204bc22486f50dd2105c333863d007a160c46c83ed10aa104418c837907460e9448b8e2710fd112672b86b311fa16bc2ed83af122d0dee0ce88a8825f1e643a887b51cae101404d854702f61acc47e86af0d42070c039812f0dc2010c37487031246245c1b9840b104a3fc41bd8e9311b2215411c81df118104be225844d0bfe17d465c86c3196d026e72b86b311fa1abc225844f092a24ec04d86e9025e070c0e088ed080a4114039841711821b842cd83fb0c86248c06284cd1bde1f420e0c3f906361a3c1cf815d0f1e11ca097c6e91cae24ec47e812f11da04c618d839f05c504be72b803d10aa199c46c863d0c6a1bd4225844f080a105c37084490b06248c1f68f0f025e23041fd80c50c9613243d48e72825f0d2c1a38e5705963ccc09781310382074443f409b9cae125449d86b311fa16bc2ed891707ea0dcc205809b0b02166c49183af1f263c9c3d680b111821d242c781e711da052c24c82910ca2190224cc4070d5e070c03986570466202204dce570b5e176c48b8373092a24ec35988fd0d5e026c0e1840b1cae0ebc3d687490b1e23b40bb86550cae126204dc40b1cae0ebc3d687490b1e23b4202809b0d161b9c328864f0933230479389228137395c22584510f5a1d243ef90550a3e21fc0a58569123e026c76344959cae1acc47e85af06aa245c20583730b32142435782bd115211f420b86e907be101c76088c1004e070c79386df0caa248a23ece570b5e1a8435988fd06aa245c1b9847d10aa0fd476687ab19ce102c2cc89310b5234f46b281f511b221fc0708427177e399447688c10bbe3c9c11c89230602072c1ee86dc88fb0fd476687ab19ce395c1a8893088ef009c3de4473889611440ae851e88c705541d58d0888c313dc33942058b6201f4102443d9a7a24c20b4c50908ce3f3c259816902c6120c00f80d1097e35c221dc355072910e61f88fcc882f1ba40bc43fd88ce13dc7e284e084ef209c13b806d015603ec08843878ade0e1a1f7c85b0aba22821dbc56511390ec62b2890a872b156c2b28934870f1594439423f847e24c21b9ce5707320e8c1d483ad11fa23b466b887e86e301f438f436b88521acc6ce43698b4213ba1b3c10301fe007a1abc1031d590d562cc81fa869f16cc10442d182f60af2152c41505a109f6228844d089e0a9407485a907a209f219cc7d10ea23a1219bc5950e0e16f219ac3af10c90cc603c801f08e214aa197c0d30cb63fba184c69b1a310ba62a5861f090d0a9607482a485a71cfc0c842d181f20a92167c427035d0b362368eba84eb06b4359871e84e709d413984b685830c7c1da8e888573112c2278e2b1fe10a96226844f0b52355c0fa4011860e004214fc451089e15ec3ae81f2853b025c0e9429b812e075a13ece1b0f4509de2d88e4684db187c3c64265884e0f6c1ee839704c71ba4180426181d610342d08cb319a60f2473b87f4848b03ec10242438ade2822120c31f1c6508de71c902f1859088622784510f3d087620f8e9684330fc40aa8fc8842b0e8c1d2839f13e1084e1818e1c8423100c1908037008a0b0a107c3cf053e1eea104c41d0802166c10441839ea6108c79e818283bf109c1838d2a802300440ef420980220daa0fdc01106e107960088372839b00441db41cb802210e2051c0110145071e0088c1a81130044044419f8022067a0e2c0111255070e0088bca82f300440bc41af80220c22068c01101a1004e00880128003004400041a98022246a0c6c011121905de00888e282eb00441c3416f8022202a092c0110c41045e00881a8821b004445140fd8022227a07dc0111135036e008887081af004465840a980221d1203ec01110a101e6008884a80e7004442340458022210201dc0110a49009e00888348047004438240218022178a00fc011004d006639486e28023006421d8021003e011400c8b8d0022) (ReplayFast.packedGroup 6 0x8e02d8703038a008c4da85b701ae1fd20e2c30512f9035e6738d3d1359016e0e2899f081e25bc3cd87ad0f621d2440881fb12fa24f44da8701059e016c202865f0cce19a44c4858f1362336c06b41fb92de117c4d641c592de008c38189b5135a117c669897d0fee1d240fd89891c7207144ab41fb8e0610046bc89b10ace23444ab41f98226302a0e3c9a701ba23fa0e2c40111a107061b08217204906fe48c85b682f316a44d640a98c56332a034c023133e01862d98cfd1326345c15e8061135a0ebc3d987db19a6395c4da40618326066c0bd80e1020e0d9c0308af51f3e102c1d183af1f261eac0588cf70f2201a4560828905ba197c7a986a10f6e0de45918319080a1112034ccf70816101c03486a11ea6197c16e82870622351a034c7910f6e2c8c188882880c3395c0fc806901fe041c4168cd3075e1eb43a487ab0f220fd40f3814b0f62204467b840b01c22bf40308b7d0b1e2ca420281dd0cca0b74143828907da2b24188821080c3102c1d18193033607e407081dd0d7a199416e80610daa0a1c34d8e0880c307e41d185990d7a102c0c9819b02f603840ee8061015231a46478c570db20acc29683ed0a160f0419540a98cca0b7433883d3054d018632186e7080e2b24332820f05b900162cb80d108e220ba001c44f089a01842ad80051252000c07087d28007345c0014005800602a413a80610ade10a4002844d089e05e42d087d30b6e03843ff8d730f6a0cd4434417980c215bc00184291d5e21ba054c061000610a40e0406d8c3e01b201ac1c306e1000e0018061006a156c4504035800600144488061006a0edc2b783af10b61c844454035800601843d987db19a62262002c003000a01841db855b0b3207944504005800a01842d98f2b087500160fd8599000601841aa81e50b660fba001c1c7006a14242cc80030b5e001c2fe80050dc61a4c0bc86f7181e02a20bcc179038a1522002c5af0009001e2d785090b321b7c3728697000b0f641ef81cd1d821bf2001c1bf038e00d411080610ade01842d185b7081e00d428a81c70a6a0184003800500061fd43fb87ff19ce1d243da8ccf03ce3cec7e682d302bd06fe0e3803504421664030856f03ca21a40df872111e60c6c1cf81c7006a16640f2872111e6104c2d7850900c2168c2db8dcf0fea1fdc0bd8ce70f221d246dc81f503ce1a8437686e90d561abc070814b06ee241c2968239054a1a5c46586c70601088603083f507f215bc38181bf8b3221a45df88e0806b0884136803507ea06fa136c221081e06fa01ac221037e071c03085a3089a00d4637829f17162e5c2a386c1001900d611081bf00c2168c2258451089a113c0bd803504fa0e640fd81d503b2052c0f387470f422e4c1368b9684fb16e40304035844206fc03085a308a2113c00686c108621eac3d687a10e92079c0068221037e071c29a80610b4600d429341bf80c21c0c1d84035800a170c1b681bf0c1a00d2110c0610b462e9c1108f6c83f70e1c03041c780c20e540e380610ade156c43b41c780c2168c0e381fb12220fd4207852707460ea447b85eb11d107ee2ad8060838f01842ad80610b4611442278703125209f44278ba71c7a15ec469875d1a790706757838681af166401386de80db3504245806d104d018672b80d7127601842ab894081af395c06b88a9038223f42d98e5700c2250467e83128383395c2cc81fb0d1608fc48b81c1057224c206bce570b3207ec345823f122e07040308941081e035c09788fc81af395c03089410ac221fc06b85eb11d9035e72b89311cae16640fd868b047e245c0e083f901ae05ec211840f00c225042d384310f561eb467387491a7a3d740fa88d910aa038400888c11d0a248c0e3824704ca1b9c36e864f01b6204c1cb832701f9071e2cc86e30dbe0f6c32a864f01b6071c6cd80fc81af395c0308941081e035a11fc4011d0107ee72b859900c2250449885a5047e245c20081fb0e0616cc6bc88a911da0b4447e8e190627158443f42d188a21134353818b0f2e31d211fce571262070411f88fd0573102c72b806112821a9c09788a9198e1eac72b806112821694228844d0fc60b442a0423f9cae07041fa8061128224c42d2823f10fe157c48f8fbb1152103c6378ecd0a761eac3d78ce70e363d7469e86cb10aa2364312809706163b2211fce5700c215844a041c19cae0ea41d183ad11da23f42f5887e825f0fd40c580d78b4e31ba04dc4230d5a1bfa030ce570b5e026c06b8703122e0dcc1fa80611ea6045445488d9104a1eac673843c80c3395c030868b03821a5c34c812e838301840e0823f1cae035c381891707ea0dcc04d85af01fa008446c861b1262103441287ab19ce34f445482b9127614242a442b99cae173443f819d0a9d07063458e570d261a54097c93b11da11cc3f087510b1d018632f8e5701ae1c0c48b83f506e6026c1bd8061025e143c23e868911da0c9c47e81c112760e9421f40619cae1124454837b01ae1bc432f8703122e0dcc24a88d900c2010c189892308160ae447e887910a9018672b844b089e190c32b86551182248c0628061099912561fa8e57081a209418987ad0c86195c32a87751182248c0628e72825f395c22488a906f6035c378865f0e06245c1fa837301fa23642068825074a04ba224c37b0cbe395c06b8703122e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c74f43358ffe1ed47d641978342065a189c56516b1019e0d0854b00ce074a182c3f1093e16da180c56f0aca287a171c32504990b6e2b28b6c85a70f8c81b883a85a315945374197832e007a109c29f005e0c1416885b5053e09ac27f821285a30a7c6de80df0c3200bc20d81dd08020b447dd8f2d1d1a356c3428d7d1f790b4614f85b509f216640e442bf88b239241af42b9844e343c16386d11f210a7e381802e8427008c19a8113181907267348f351451060e12383bb1edd050e1d68f7920a901861e682e2805f395c017405180c20bda01fc565158900be0178023007e01445648b6300822ca402bc3a906dd01465b1804116520ea421a87ad0e923fc42c78b7516fa196c68c805102862bf2028c04116520ea421a87ad0e923fc45ba8d190d1606ec5bd840d075210d43d888110e6e1eb43c487ab19ee0fc4075866519960afc33a812105ba18ac7688e7a805f015c01f802300a200bc49e818307de0ae20c1c1830392334c2b6856515822d9414f836f1e820ea459141c98fee1ffc3a487b51d4a10d41d78aa907521474550418387ea0edc82d874d0e921cdc3d6811f08660384205882703362aa40f18b38805f008c0288057007e101c49e8183005e29fc32d8a8519a61fdc3a481c8805f0a3469188af042600ba0c1c3f5051a101c01181830cb607243a487ad0fee10d42198cd308162cfc1d484cf1645072682d80b11e6d060e0c18cd316de348c457840b01c23ac459f41838fee1ffc3a487b51fe210d41d483a3163a133c59c41439e5e3ca40134051804601440a140bd8c96132a028c057007e101c487802303762d6c66987f50fee1fe467387490f961cdc05e8b550cb60b4453880e91eba0d440e4903d1e220f1c05980b900a2079c09d818285a33cdc05880cd01aa047c0868fc2817b168405e84d51176410c7388d7509760f2c58986430f423fe428b8b5e80af015c01182d105a6337c1e942d180ae008c01f831305b60c04168431387ea196c1898af519a61fdc3ff87490f6a416c0f384350162052c1cc83a908762b42189c3f5081a0984490843302961eb43a4905b016215b42b28b6516ee119c7f48fce8603348c4578b9b06010b6e19b893d1a4629fa145c0510761015e5748023007e06ec5ad85a101d6199466987f50ff233dc69c873710220b6c27a811f02420a2c33b8057092e11fc3e08cfa84fb05441c383730d1a141c35187ea83231f2c0e34183832200263a18008807f008c01f818314522d8c0208b2915920fdc2444183830609f418942b9927a28da13ec023007e345c070856f0fe6276a0f1c3f3017e192c13e85b70ae6132c3e887b50ef6078a13ec3f30fee1ffc3ba87b503c719841e7879a8307008c01f814387fe2ad204ec6651b6100fe011809d007e2d8c5468c71081e09f201fc09d0626027453885a3141a00fc2db87f50fee339c3a48d651c722ccc5898d0706062e3204ec03f051a008c0ee8425049a0c640a18a2916c6010459483f1074e078c0aa8435017a1eb45ba8789013a34620a1c03f03ba0a34212824d080e16cc68b82bd0406050c15c80fb036a0e240c18d6b0cd2199c07e8e69004e195c7f344738ffe1ed4072445d9e52114632b8651004100fe011803f08a228a45b1804116520cdc81f445180460c4c574844314e10c4e2b7893d139108660c08c24807f16cc2148023062628a45b18afd00820eb42068b29086a0fc43d687491a4608648298b7501622df432d8fa1007d0c4e011844f0ade0c4c4f5444f8ade2832226c5a101d6112e3328e4488931ffc1f8876487ff3aac5ad430f87f207a209ec3ff061e04f2222c7b5087b0e8c412443b844e3cc21f7ceab15090c06206830086ef0e541bb42218b4608821ecccd30ea60d421e9ceab15e90cd619a8a4901d62a121dbc0bd01762aea109c0e10425087e2d4826c805f103c10f4003800600ba016c00300590ec6001870e874b000c67c439580061ad2004c00300110e1e001871686f7000c3844373800617121b6c0030e190cde207840d14910cd607380e915e90c4e1308a208603102c56e42d3952e098456042d195e22dbc130c66504c10b3e20687f50ffe33dc3da8f8d05b90ae67e98d0703690a9e12988b0854b1684510429f958a3aac5bb427d8f56339c7ae8b7a84db0e847b342218b422a1210fc40b14c9084612382f101c23eba0e2c42903ba100400d87031e5a0bcc40f8dbc80d316a402dc66501f234f46aa8e448047008c4b3805b133e10a403481c4841f116c29741fb8aea1e7422e833c838f15cc34d8ff90a5e190c70f41c198a2192c0628e85079e3f1c15441af880a190c36881c082f31eb41d7405b80b6008c4b38179035d071602d81af936a16844d6405b8046259c02d89b502f2267c214806980d206bc4ab840500be26220bcc5ad066d01860a1817880b7008c4b3805b0e06267c2b7806112ad05e603781b480b7008c4b381dd00b610a406f84f91b7a16644d885b70fee1d242c78989208a224c06bc6191df63e6418f85d080b725bc02d81bf134d016e011896700b6267c5cf83db080a262402f895701ae1034205897d043e264a06bc05b133e25bc1fd8cb280b7008c4b3834f038e25ba011c1790046267c02d8701136a0fd42078cb280b7008c4cf83f5081e016c20381c5059e25f421980d70f55071602d826b1ead) (q (ReplayFast.packedGroup 6 0x55c7e689c30582297a088c93d006e0fd40058111096210cc523840b028628f416089b8822300dc3d987db091500de08f8cd30fee1d24668905b016207c4005814b051a07742018d1700fe03840858109006e0b0c176811101bd07c61fa811f19a61ffc3da87f70e9233440a5905b01623fc40058eb503e2196c21a8399087507c61308fcd15ad047e0f883f50016345c08f80e10c4e0b6a145c40b081a2b620f8ceb507ea0a2c0f8435180fa0af2145cd1701c2002c3d687b10e921cdc668814b0602067409080751d8d07c6219840b081a159456d41b78aca286208fc425051a07742018d1700fe3f4c085810901f600dc06a880c82231ffc3da87f90e6e100c21a811f073202c480540b99a321a6434a80d88167166c0bb40618ca6070a005c00b016601844c1899b07f215944ce8cd30fea1fdc6738d390e921f2c72a81e9029602c47e889990976101c2cc8ebb08b6131c32180b912be3cdc24f40b98b32101c1b44061816601840db83f1022202e43fb87ff0e921ed471c843909360ea47668721128902e666980b883ab168425d84ee836f02e405983f50222256c66987f50fee1ffc67387490f6a333c6688ecd02f6052c1cc83ad03a90446030850903ba16c42cc85910972101c05c8d170996038465e84790fa502e6059898507e21cc405c84a312c63c6476640b98166018405c82751002263a05cc0b300c2142400589850e6207742d885990b22101c1f88d1704ea132c055898f197a06dc20583af0636187c24186ab1f261eac3d6807908a202c43c484eb0a59018605980b9022201843fb87ff0e921ed42c784ae80c302cc6698060822302cc03085a1017216c425b819d19a61fd43fb87ff1a721d243da858f095a345c0708110817302cc2b2898680c326ac4c2858f0e921eb439880611f5902ce00580b903e202cc14584c919a61fd43fb8ce70e9222ec72a8e3902963f445358a0706a21c8459644c994da168c75388bb1caa2d44244c14b1fa10a2e00580b30a1207c405c81dd0b620a2c66987f70e9222ec72a8e3902963f445038cbd08f216642c884b91fc21f4a145c0b90ade39f450440b383e202e405983130b42334c3fa87f719ce34e43a4858f021e03a41a88f1109122cc2059c1f10172002c246831307f2334c3fb87f90e921cdc72a858f1c7207a40ac814f121202cc68b80e1051507c605c8b0f0b4216dc3fa8ce71a721324203859903e2142458781dd0b62164425c83698a12345c26580e106d1132605c84a58aca2c420f8ca4f01d20d440f88aff091305ec244436986d211e465e44898b5e044205cc00b017224f42648489094a334c3fb87ff0e921ed47f88cd11c7210e40a58fd113861c8452f44a5927a0ea42b789c50e42298420583af18861eb42748a7a891324f42448cd30fee1ffc3a487b519a2163c71c84390296271c2528a62899324f41fa8a5519a61fdc3ff87490f6a3fc466883af14a6052c5268fd114ae414c4dd84a587763bf2134c69301b303f40e540b981b2334c3ff87b50fee1d247f880b9001633440a58fd101ca0ebc75a8b028173036428280d919a61fdc3a48cd120b61ffc3da87f90e6e1fd469c85a107ea16c4005848d1a2e03841d782690376067408880b901662374583815105170a2c09042699d6a2c1c82989ee82231acc80284c90a9d03662d881dd0016345c20384d90a1216642c884cb0156067465e81b70c3e120c09286ab022201e4228828d1d7611b425280d903ae347413482ca89b3136475a84f50aca2cf227ac3a9080e0fd4205813106360ebc6218f930f561eb43d98b6d01621e243ed865b1a3216dc275c68b03f513a63a484eb1fa1136620384d90a1209d42cc8b050996102c1d181b71886049458d44d98aca2c82265cd170b6214240ee8591015609d421482bd1eca069c5db8e0700fd132632f847909e9002e00584cb127a13220eac1d51295132600584c90ada2582264c00b0992268c266c50909d113262da85010999002e00584fd09b2168c2db87f50fee339c3a484c91c7215b45a48a0506a21c8459544c989fa132226cc4fd09b2353a27ec93d09b213f2283c56f137513f625484fd0a0b11cc66944fd8ada2942254c56d14ed002e26c800b19d9043e537858f149d002e49e85b50a02374c27e865b0b36346424587f70e92416c0588ea309ca206c25f800b021e12a227ec48b0fee1d247f88a7d0ac629d20d0c54d0a9206846ee44e985d2345a26dcb4b0b1e2c2a174c19d0b620ba40db44d98b6a140473e84cc89a317ec31844cd9d6a1252029c28d00a5132e2b68996899315b458544b782e6129c75a83c5042a304a259c46d096912be4ce898709322592256c99d075e2642254c091178d0e1e1fa8080819b0e1c066801e894f3c144aa8155130d128e2d185a112c5127e4bb8d3d1335127614882c880ff0a3403f449b931a26044ae8499881e3eb224bc5a11c89125610a83c518c10fbe449886a87a718ec05584c0842b0fbc10a83d28917334c2db85a309131594541447b85a2168c2db87f519ce11ec2b28ae688372b541cf8aca87df08541f743ff8b4629ea1f7c3ad075227ba1e9c9fb07562bfa1e7c56513210f2e2b28964876f15942b78954870f0e1c00f41bd851a06f2122c42504890e9e2378fbe870f20ec40a435f8902008219bc50f0d11021e1e08303044e) (ReplayFast.packedGroup 6 0xf741ae40bf851206ba050ce8512d500ce019856f0142002c4ea89511d56285a050c56f0066037450380a107ea3f544e181071a0627f420580bf19650ffe2d083fe88a714245e944498816103c52f41b78fb2334a06ec0330ade16bc0db40bf8b42285a003c5990bfa001a019c0dd00b2037401985b509fe002c2b78953017e134206ec0330b6a13fc005856f128e03742294447875e2742176cf4719a5078e00d82ed1d1900ce01985b10b760282019c56f0066111c4df8449001625140f189b6889315bc0198447137e028422489b707e6192c25785b719661fe420588110a3626f2224c9bf019a13d44e289bb137a168422485b6888f00cc2b7851f136e01644e240338ade00cc00585a30b6e147427480338ade111c01984948a47045468682fa8a373d141af44958b4606fc28d40338ade168c2db87ff0f6a111c05084270b5e0a341f780cd080e13d41e2821501d612545c7824d0066199c33486e9024e085476789fb13e204c450541278b32009c5db8db88067101c0668307084e16bc08a8e650d561abc7068389020a049c2288032888f028418685af0b46147c7ce8355088e0ef40df89d1139e04c44ec451f81421c0c1f7402d82b2053c016451d8fee1d24742851b927a274a28cc37b0e49145e080850f820a007a124c10504920bea27ec247100a38721f7c4270b5e3a5433381cd0df61aac334840708a2012a066c427060e3f4c5c68427060e0a340668df719c2033c11983ee89eb107c183828d06be19a42038011020a2e3403f8d6b064a08d2100c41d0b5e08040d38bd703ba10043818dc10bb61bec17986ab0a3113be14484150976199473f44eb862a3a320dbc355036d13a62da84ff123902f62b980bc89bf15bc2b289d8892f16842db86650fea34e424b44d98ada15bc4e04033971a0b1c114803289ab0c5467244d181ba2fa211ac04508a20b241638291107608d40104327864e1142265c5a3037d13260398f88859b166416643478ade15b42b28a1285ff1c0c33140a1814216bc381841d0df61aac0f28583184e18641aa840105fe37142e4863d1f7a1a7c1f683471b8104be209812e87fb165c1fe446387f2118a0c1c41f030513162018e66844717a41114385870a1cca109c00b042512e620f871c823b102c08e4365881e31ba1a5ce85156102861a5893d01420d942b789c286cb02841b284b78ade26e2257c5a113890d961a585af014214d42579005096e197c1b2856f0b6e1fe440887f51a7233dc20689c50976332c27680810c560f2426282d8895f12bc25bc5a10ade2712257c56f095d12d61478291098112be2db87ff0f6a0ebc4de449b86220b221a5c34b091715bc4f1434b814215bc1a5447b8b42168c536434b94120aec4df41c7881a1e6a050c34b08f6122c1a580a1038e126c2b78c4113ad071e1a580a106a20b2c0e3849b8ade279a0e3c56f081a101c1fa8081086624843d587ad02961e243e58301038e14242cc8275042a27d429689ff06361a2c36881fa8697126c2d080a1070e15bc4f242cb9b7a1aac35780df08520774203835109f2114437082ff0b3218f46ea8fe306960b2a24dc0a10b4216dc3ff87b50fea34e424d856f070e0ebc4f04351819e03241a8449b8b624014681865f093512b647d8ab2814315bc05043d39a723f8472240a193c62824050800b129a23ec4e940a19d6a02841e944a380fa080224fc3f3104912760228d0e8937038424b43d38b5e077406f8dbd1a2e0af41e985450b22166469940a18b5e07742148d17057a03fc03e8d330ada14242cc8a050b2211b42608ebb1f8a18fc36a80a0891715bc50b447b801611ea241c5b10902150c2a385911ea618ec335447b8b6a13fc18b8c4e817302e45e9443b887619aa22ccd5f09be0b1200ec59708de14aa005c00b003a368a21dc2911f490bfe77d82fe87971b5c3288e2086d3142463c42db9b8a0b6a1afc5af20090d6622c8d0e85b7127433542bf804e120431684b4840f0a440134149844e0afa019c2c70592089c11583e7107600cc0a441578506134413d401d8e06002a007c01d001e038c10240eb8b1a02e2073c0e701d6271206ac2c90c020b0a05ccec507d900ce2878ec51fc60082005c03301aa002c05c8156806700cc10382da848b16c40ce8244840f0354019800b017234cc1608bd10626122c16887f701d23c4c3a483c70826135459640d58016081c118803301aa0b6e2b2899c85770d646694207806603542b7894c81ab002c06a8207046316645df420781aa39f4019847a81ab002c06a869b1a32055a06ac0331a6500de1ae90151aed00ce01b800b017200ca066c5af0ca2195c44981c30229024e18f83b3071d00de1038033006e002c1358e7d1be6196c68c8ff90d32018408989a31fd6033411880d508d2024c7414207806600dc005865b1ff20eda0f8c40b081a25d208fcdb71aed00ce01980370016055c73e893d079500ce019811e82af142434d8ff90b3216bc32886570a5214b40e187fd0a9211f41af411f806e0eda030c6e900c1044634e83a6814f14242a480711b7100de01b800b061200dc019c5090a2a002c19682990b6a1a6c7fc85990ca2195c2d781c3001a13fc5cc8c850b2219f40538c4f17d20aec61a8033040d00de088800b017200dc49e83f50016122c3fb87ff0e921ed47f88cd114fa))) (q (q (ReplayFast.packedGroup 6 0x296c7cd8b291a2e20942d280e10acd019e7b983f505320cb47cd806715be02dc5258e7d057a2bf40bd86a70c2902de56f88d515ee3dcc1fa81ed0b523b3c2ed8f9306ca1eb42d780c3016e05ec0c281890e920dec72a875f02961102033c32d1f3602b41fa84070bc61eb43d887891022061c2d78e7d14ce2a1c18d84450cca332c1888095151619d431285990a12190c373868b02460cf40a5821700ce09fc79087f0830f0c4404a81870b66345c15e84291f3e40dc07f8193021a01145e782290272073c13f804f095613ea0c3c3f50bc61eac3c88d3914ce2a1c54684bb0cca169435384ed0a721eda056c0690bae02b41888c5a805300e42118fbb04ae00a45258ad30582061c5d2835c805300a452d83b5084606ba014c06900520b0459242578072095c57b8a4b0752175212bc50306220eec12b450387ea01a401485e30e421eb44998b7884af0ea465483f50bc61ec44088a870cca332c65186250dd2095a242c6b102ad11160ae85de88770c4404a822707823694651861d087506be188835d035e2eba154c0390bce0aa402c8bf3147216a42078039088a2aac1d783a30f563e4c67380b103ea03841ea4445947217042428ac9154617ac2ab8ac687ab02541858132855317a42d98e7d1a2e33f407080ff07ea0aa454c8ac91556169422584450fb90aa61fa8d1701c210a473e85b303ba12ec062864b1ce21f243e887cd1a721dec73982a915fa0f542d285810f46391457d85030cbe16642c88f53086e13022f4c0590b9228e22f3c1c11585178e1d488248bc30db4773416782c2059c00f42ef99ce0bba2efc68f024515360bd80e10a9a1ba4732448f8b320fe42038e5503d2052c058852d0da2347222ac307051a109c2d286a71a8a08e40ef845505ed0ad61468427081e101c7c98ecf01621eac68e82c301aa2e3467382b503ea038463b8685091e0062014c40f07ea2bdc5bd85a708661eac3d68ce70e923d240f9905b19a203cc09d80b1029600a41d48359164917762ee85d6893b0c1c1468f9b1fa6021e043849c8bbb16a425d8307051a109c207840707ea3e4c767836501621eac3d68d1d171a03546738d390e921f2c03f81f519a203840a58e6518ee197c449868709da147c29c809e88830ebc3d7871b0f5a1e241d183f5065a170c2cc85091b7214b4350868b0d96188c7a540ad881e2d041d783a30f5a3e4c3a480b119a211040a5840702622de42cc8509062214b45c686d1015a2f4a2edc5d700d216f457e45d796f604bc5a041878072061c03485d507320ea456981af862206ba2eac5a9081e0fd401c8f931d9e0d9405887ab0f5a339c3a481f519a203840a5817b062202541dd8135053613ea0c3c40f07ea2bdc5bd85a708661eac3d68ce70e9207d40f9905b01e6061c01483a90883110459240078a12001a2e9c3bb1f61174651c8059150d16ee5618b7b0b762d022e7c5c90256016457b45c9958601a454c45c18e420b0456385c1154512160e08ac300d22a646a583f507523b3c1b287ad02f61d24668814b077612143588714890b2b24561829b09f62ae42428cb486b30c441ac45c5838611f21acc22707820d622e1ca4b15f62b4c2e0c3a90b1e345476745bd95be04bc5254519947204bc5554441880e0c441e0844080ab062428c80548b77327c74245ad818a2ada097c3a3025d16567668431081a292a0d7c1af063e0a442e9453b8a761b2a014c3bb06222ea4014820b041a1e7204fcb7d0b1e2ca2014c09f06220eec04a8bcd0052146430340e781ce279c07489b88b03169474e457b8b4a12ec3ab437f9a2e03846d8420184020dfa251c5b1094513be2d484ee8ad310341cd831b0d7e127a01cce57007200f44ac40398072395c50e8a2300b20bfc4ee4441857211040a442cb8aae28a20c7c6a700ed0026004818e81af10a406f8dbd03ba411444982cb01ad126e1838d1c8073395c50e803912b201044fc8a0f075210d43d687491175121e30789f88073395c5078a1d00722fcc68b89ed14460384095840d0cca0fd44ee8433080e1eac3d687b119ee1d2440882dd20b619d414380b10c86126a01cce57139628742b48e57143a283c2078c5113ba101c43d828d084e0c1c5118487091a15ec4fc83a91f2602c468e82c3171a190c15a8319007115ee50780cd095e28a450185d9025d00e62d484bb07ea103c1d48f931d9e02c405b87ab0f5a0b0c67387490f121f2c10b81f519a2131c19e80f5074a1efc01c44879cae0c1c146840709f6285422c8f29090d15ce1858e1c8923101c2b94487880e121c2bd8490890f35642438dde8af718c42b9c65700950b8e146841f05c515a64f680691445159e3e7844a8ac72fcc4e5455d88461bfc3b9839686b73fe434d863906b60ad46a9454f9b86159a2a5ce4b06fd151e7428aac8a8b0fcc7ea4543876640e205ec0bd037d150621481dd06bb101c1ae452f8852014441342df858a0b7c373451f8b32190c368851f1cb10d7618f835c8a5316cc2148fb88a4f157410945259eca0a3c03580148a3f116c298437f8b6610a481b82bd1a2e0774200801b1b820bcc1bf451d880213d638183151fe913a66ad8f5289a30bdc0378ddb049912be6838307171906be18f8423035d125618f869b06c205b40b2811706ce209a1aecfe3035f0ecc71780730d62093c6b440dd87ce) (ReplayFast.packedGroup 6 0x1e6a15acff9055708cc25c42a9875227e212bc3f50f5a052c175423595fa117c5bd42338c9e195406d42298ac22a3210fcadf08be2d02108ca8116760e8421687ab19ce0d246b2420d95a6117c592420b882e0a5406d86dd0391081e511845f13d9046e18581bc822b070408d8a390856130c00983f504162aac66487ad0e92079c0a5840b207e2a8c0dd85d90b9a2b1c7fc85c70c8635e43d888110f9616cc561851f040e19d428585091532197c35b81148417046c21584c30026070451c83f51586081c54c81071a06344a103c3ad081a199441285cd207e1ec45638aa31022074666d8ff8823710ac261801303a207046a5811b155507f62078b25043e2c220fbc1ed15be06e45a041d188460744207842b0986004c0fb81fd0d66081c25c8aa2840f0d7c32f864b0f36349c3d841fd83fa2b241fa8fa883fb103c1f9879b0f56339c78e8b2916f60eb42d4836502f6091c2a141f7881e17241f9864b0f360eb47d487b11022146c0f5c1ed15fa06e45bd41e1882e1bea0eccb451f662dea0e8c40f039f10ac261903f002506f620f84fc8373300c2ca41af87c206661f3832318ed061e59b818b16d5058607f809502ce074205cc7ab19ce3ffa009c01316ae00e405c8a8102c20fd40c48af3081a39f468b82bd1f762dd4070817b16e22cec33283a30ef9058655e83f317e6345c7dd8af301c22dc47b98b3b0512199416e87810f6210f205cc01316ae02e40cc8b3b02c204bc0d78b7507de2bca0b0c19916760fd41d18fcd025e1eac5ba87910b5e05840668b71163e16a4098831b06ca2dcc0c38fda82c3066459d83f51f9a1eac673816115e506661fa840f00ce2bcc0cc8432835f0fd421e81998f56339c0b0cd3d16e102e600980390332099c55e80b916762d5c20783a31d261eac673879106862dd41d1840f061631245b883c10b522c7c0b881f301c205ec0b040b996ae099c3e387ab19ce02e20ccc01315e62af40bcc45f16e105be18585d282c316bc098831b16e6148c3748db88173109c18583bb16e216a410840ad8746103c2b4831b029e0e9436683770d4a0dca043c3c1010e0584262402987ea082c10688f90e2605e2009c039005202b400940b7880e0a341628d1d084e3f4c119886b0cd2199c449858302ed02b605b816f166a101c18880ad051a109c82e8d1d0922089c0588b151f360c6c0cc8b610b321b9c34980fd03be3a3c12f8caa815b0c4405b8b5d097605bc59a840715d61994056839907822c541fc831b03b206e45b18e7d0d5e29cc2d480f909e61f543c481af16c216643738207037902de3218b5d097605bc59a840706222e3405c839907822c5418d81cf03b22bac1468bf3084e01fc7948a7308a21a1c0f080b716c5078618d8c751ca61e4c07087cb10ae0f520ecc31b082219940dc8b630b5e39f453985a901f213cc3ea87dd0f121d740d7833b03ed06e635381b8839f195c32884070d42070c5b181b903b22baa0dcc5a5082219943c18a731a2e0af4070817b09e61f5c1bc40b986222e3432b865116ba12ec0b78b35080e073c056828d17e6109c03f8f290632114444683290d0e3e6c0dc80b78b5e0fbc08a86d7016e308405c41b994e62cd45b186a70316394c61780e11e0206e2056c09516ba12ec57580ad0822199453985a901f213cc3ee875d1e3e07da0e7c311171a195c328840703862d8c0e781d980fe3ca43428450839f169457580ad0cca29cc07c84f31aaa31520d7c3f91efd06661fc88210d1e07820b7c40708463eec0338a7315d610545ae86650b5203e472287d50fba1d243ae878503ee05ec0b78aeb14e62d7407c8415062202541dd81d10296066405881eb07920fe41708b150472150a0ccc2c902660f9c1478ef5071905be211816f07760e4c1c8824f064d004e0cc8bf314e6004c55b864b0b5a0fec5ae85a91ce21f243e88ce70f221d440f5814b012a0c2c7378b3508262c547cd831b18ea20845b18b610b3214240e9852d02f61a5c34981f706ea03f47fe4013956e192c5ae85ad07f639c43e8877b084e025418582471d920eec13d82170bf60aac009828705f1066655b8aeb051206bc59a8411033229cc73e8d1716c603842bd8b5c83332adc0cc8aea835f2adc5758fbb14e606662778b5c831307f40838193033201141ea4123862204ca056c3111a2e0af47dd8f9f020603fc0c980ac819316cc2148da6805300a415440ad979e007a014c0390052019c5f98427093a048c0568a8d17e6033452d8067080e0a3421380eb07de16bc5338095031208a405b80b10192065c0d78a8b1b720764374825b03bd06be2228d31104102de1838407035d02b621380ad016e296a056ca8709760fd40338a67063602b43d58fcc837b101c16f4123884e019c24e8307051a101c20781230b5e0fbc06680eb1f2602c40d7cd1d171a0f2c08083d483130c1c20381bd20ba03245c683ca830f1a843748d450472077a091c067060e175c2ee85a9056902de7e98086815b34e43c88454810f0c1c146808680cf109c183828d080e00440828b8d05c635ac11a82550cd2077a014c0390052019c0568adf07462b4c7b983af1f261eb4058874919a2052c1ac40ad80ce0fd420380ad016e39f40918a5a816f02dc09185b31a2e0af4214903701fe064c0b3804506b1048e5338a870746199421d40b7964a)) (q (ReplayFast.packedGroup 6 0x109c34c824080870e640ed4029805210ac00983f500ba158c5f98043023a061414a411d97e63dec3cd87ad14ce296c09882eb1516052c08e801d1519047652d8a670d4e01dc2af817b14f2025c27b829b08ce3d64139868b0239010e014842b002601742b18207005210ac009805d0ac6010c20283b5063e0c2c04a84b91d923d0c1c8404380ba00a42b18bf3151a10ac009859b0aae2a2c0218101020a05d40cf8195003e11c40ac8fe90661056632a823303060c2c1dd80fd0439010e014805d0ac62fcc52d83a9008505462d9864f0caa08cc0d48dbd01fa1b446f4405d80520fd40c781591cfa2294525840d051205bc19682c104623e5c5338a8715163f343328f930f5602d467b8151013a017416c416f8052063c1fa81591cfa09547b980290856004c1fa816e82b310ac43d89ed139610343cd87ab0f5a1ec467b881102b20cb45118665013a038407b80f11a06280c2ec815103a2289a0a8c40d0f361eac67b828905b208f43d888110f5a1dd43a48f9303ce03040a8837b0ebe088c3228649072a0c7413e4223a04a088c33841598e9210ac4fc82a90b1e289c13a8159078a2e420c7c0290856004c0c7824b04d23dcc14a8d17057a038407f879b021a1eac67b82a10d3633ba150cf7305422bf42ab8afa854302745bd855716f10a56546855f14f23d0412b42698bd63eec54682578aae2a2a125c02913da272c20681c70f5633dc12589ec8137372c04d418f805210ac00983f504aa3dcc2158f9b085a1eac67b82571ee6345c15e80e102f6063c12fcad3013a2c920c7cf7304be027457e818f15bd097e5bd818f168109763d687490f5633dc10f809d0cf22b4a12bcf7302df10ac7cd816f0859095612a80291f76292c2158013038e05be3d687b11022292c543816f0cca095c12cc4f7199618ac53c4257816219d432182a10b7d09561fa8029139627b420682a9085a1eac67b824b944619941bf41a189c6139423884bf003d05be3a48fa6815b1ef40d04029805210ac00980ad02de06160c2864f0caa03640e1869508f906162cd8f611e5e02cc34c8669039505be1fa816f081e10ac7cd842d0f561eb467387490346086c10f81851eb5086e7fd801d8a12166c296801d04d106162158f9b043501560c281190616025402a8bc08437103c21680e10f5a1d2419e81e883473e6c1e2837682ef1a5c1d3416f8b360d7c35986670cd205bc18f807302ee0cdc32a80d882df103c3cd87ad0e921eac673816f03ea16a45118721043d05be207879b0f5a1d24070821b034605ba10fcb250b1e2de210dc35f0cd2199c35985af13f2163c51381278a12049a103c1a302e902b6014842b00260fd4125840f015a1e6c3d58ce703ea16a45a0825915ed02b605682070746087a103c207081e1e6c3d6874903ce052c10d8af70b520d940bd80951d8d086e103823105be1d240f3815102b60dcc1a480f3023202541e085e1178502b620782f5085a1eac67380ad03ea15d42d4820d168215a457b4159940627b42b489f8815b103c17a842d0f5e1c6c3d687890e921eac3c885af0b360d2410683730b1e07dc16f850905d6052c0ac8fd10a5a1a2c7a58255043603cc2b486cf0159095657b85a906ca05ec6dc86a105462bba125c02904960b04103424b881e1e6c3d58cf706be197c35981ed040e1c840d185c305120b6411c83bb0725090634a839101fa35a414a825500e5061e0bd817587760f52021c30b07760bc4654402988560fd412b824102ea061c01483990bb202541d2840f03ae05ec63f402b884e101479280430bdd00a61d285d7081e07b421687ab19ce0f240f980f501de06042078119061602541e08ba918322f34014813b005617820c3c40f064e1e6a0bac42b1f360ccc207842b002610b43d587ad0f62339c3a488110676163c17184270652175c1d283c901ea03bc1b280e1061605d41ee82f705fa092c32f8667004e3d64819818682eb010c08c830b012a097c12e40438dba166c3338669082e03f40ba80270a16366c37780430a620fa41be425f8dba109c2cd82951d220bec1f383eb049622040ba80270a16366c02185310dd60df212ec40f175230645e68029029e05642f0425985120bba120c2570856004c1fa842306ea101418f825907320904397869504ba03f41c88295071e0954010425d881e09740bd879b0f56339c12f425d880a37ac211903904ba075c1034259881e096421641bd879207cc070817b037909663d58ce7081e09640bd825f874a07ca12cc4050846166c2a183b31bd637ec12f8259082e08cc65043758856004c1ba83cb07320aa413dc095048e0c2c743828304f617ec07e829501b608721eacf2307b60254123830b1d360a0c13d85fb07210f2e1d2840f07ea10b41e58fd6874b169c1d243cb881e0dd41fa842d0f56339c1e480e107960f742b943cb82f6103c215801306ea0fd421687ab19ce0f24070859b03790f267a481f5074b16a45bd43918b36105c14a80da837b091c18581bd082e0bea1bbc30b18910dd61ba83a904190dd620783f5085a081c3d58ce704ae08d42d381f3077639b21b9c0ef01da2bda1a4c8d508be24b219ec0b107a90cee584834316510cce514848714050ca65a1812f16f90bd617a845f06660832193c7ab05c7339c170c2350686087a16fcafb08be2de212bc40f04ae) (ReplayFast.packedGroup 6 0x40408288b0813b00e4012809d14e6100452d83c3062a312472d839f14cd027601c80591c6206ec0128013162a027459a827902622d8c5b0809f8a1205dc2d781cb01b21aac34980ac813b06ec00983bb04f5016601c881900b1024e04c84f70269016601280a515d500e6012805900722adc4ee87031af215ac5634039812600e44e582290b5e082405c403980b2024c01c85af041202741868532813b173c0ac403980b2027404980390e0635e471e82e10a9e0b7a01cc7031af200e4513859b03ca0b2a049c059004a283c04f8aeb01262d5c0c28e1481270094049409f804a0294539409d80b2101427a8059004a29cc04e8b5d08be2bac02ec59b09720ecc119805d1ec10276012809c80b3009402c859b013e2adc51c89dd1546082411f859d0d16147455580f71ac9027e02c859b004a027c0788b1513f2079409340f18b3618cc0f280f10452272a078c59b047e1a2c0f280f10ac207645a280f78eaa1e2423140f1945209e4501409f80b2009428e8a0f14e60294575856116c60d7c3338669013d029622f8b5c813f15c42b58b4f08ee2d8202cc0250072016455b8a391546352c71c874719ce35945558f9d1a25016601c8025014a027c04e8703083a02e41fd805916e22cec2d48d6502de1d5202cc0590b762d042d7841302fe3a6411b40b98ba22a02052cb1f00b22c9204fc0250a3a02765ab809380b22d7203dcb5715d601a45ae402987e610fc3d587ad0f221e240144043881609b2012c04317e60092014cd9f08c5009601480250086045455e83f5155614647e68ac90f5a06143a48aa30436411a012c043005201ec0838d03159200942b089dc80f700a451c8043022a2af41fa807b154604740c289dd1f522b2203dc0291472352c20783f5075210c41b287ad02f61d242c78ac700f627747d48ac90b5e3f0203dc029022a2af402183f514720ea46a5818706c9010e014809315562a642068115157a0fd402189dd074210b43d587ad0f621e443a4878910224154563807b15463fe43218183158501ee206831b08c614843458ac90f7a2ae40548ac28087024c03d84290b6600a45558a99081a0fd473e8d17057a40dc5648ac301c203fc0bd8665021a022c353809d1546059c0218722813b2b24353839b0f6e1e543d7882480f700a404983f514722aac54c83a300f5024e0148115157a2a64206859b07ea024c4ee809d154610141d6842f02861eac3d88ac719ce20447fc8ac31a7a02a451c8ab9099e13dc2338297014a138204ec40d207d024e54c840d07ea3eec51c80b9086501ee0dc8ac28053024c5f9811b012610a42d9809f1ee600a40dd83f5085605d42ec842d0f5633dc0ca85cd00f610140ee80e101fe040c04e8ff91ac60a5c26984d7033e22c204ecafb013a2de203dc42b0376166c2ec84290b66077441381ab034e034403d8ff91ac612fc269819f040901ee4138f730b9a14d421687b110221eb43a487ab19ee077408c8b4315f62de449c82890cca027405482d901e203dc5b4823d09ee120c04c81e702a605341b687270f8601ec23f8bd483471a6c3de419587ea06520cfc59b0d3605b4238882a832b10ac0dd85d91ee6173421687b11022063c7fc86430ac22bf40c18b7a831f15845be41758236027c7b98093005206ec1fa842b0bb210b43d58cf702ea0654070818f04bd06567b9842d0f5a1d2482a859b085216cc0ee8827031e2c9c6b184bd097e081404684710a1206ec2b88bb7057e2c620c7cf730e8105d67b9842b0376176421687ad0ac205bc594411b812616cc04f8f7303ba00a41fa811516762bcc1d0811b093e1eb43a4905516e616647fc856116ea14242c886370bfa197204fc09317e6024c2d981150052027c2cd842103ba0fd40ba8405063e36b414b859101360af40d681a50a263fe436e864f046600847a9818f0c3a1d9c21a418f880a166c2d981dd1b5a0a5c2c882bd035a06942898ff90842190c34d831f0f5a1dd41d9828482eb05d4206817d80be2b4a0bac3ad085a05d4681827501c209720bac8bd024f1584594409f82862dcc13a8340812700a408a8093013e049a0b7c15505d5049e0dd83f5024e05bc0c2818103660c2c611416f9ef60842093c1bb0856068a08dc8bd163d027e0498029022a0fd404f811b024e050c15a8a8a824f06142cd840f0f360e9420784050f56339c0de411b95023ea45ba86b30971027e04f805f14b5027e1fa83ad0376103c216809f0f5a16bc1af86b30e92199c3349055017e049c593409f87ea05d41d2840f037610b40b787ab0f5a02d40608ce70e923c740fa81f320aa2dec04f893f01ea05ec0be837b0f72099c070811b0b3608cc10586e90dd63cbc13281a907021794237846518b905d65408b1f017f103c81f4093805206ec21583f501263dcc0ba85d9085a1eb43d88749102202fc525905515163fe43218a870307199433a40bf9ee610ac0dd85d9085a1eb43ba87490f56339c0c781f71ff235e40bf8d650aea16a40f38af7029607bc18c80be82eb3dcc81f817482f33dcc81f409380520fd408a842302f2060c2d7835f0d66026c0ac8093031e050c545418f82860b7a049c4051ff21b7442f809283070eb41148943046905e6014805f02eb083452d416f87ea22b452d894316510566540817915e504762cd83b500ba0aac7b0405d880a)))) (q (q (q (ReplayFast.packedGroup 6 0x18b47ef40b384a21fc441d85850b5e3b2a056c013037601842ec802506220124113805f1fde38dc058811f202e02a659a8f7b1f25019601283110092089c00981bb04fe02647ef405f804a0c44024822700c2004c0dd84070ca2195c02f80a90366047c2d781c308fa0d8422883e106420e141a6806504fd02a600980a900fa063a054cc29004a195c32881c30d76003203ec1bb0ab2072203dc4070292047c612405f80c2004c0bf805e80d7160c2c481e11ddd01860248423004a024c03083eb06b901860128b8d00d5016e2b0805a80bf2b7c0308a668093009417f804900f6004c0dd8659162a017c59a831b004a0c1c1468013080e109c71c82e70ac21d1c10b8b630eb60b0c1a88a7280f7012402f8013037619640128307051a101c03d840b00fa2c7c59283af07ea3e4c2e687ad03fa02c459387490f96296c24d8b8d0b323344083805309f2052c2978ec50a3d01f6205903f002501ee0128307051a004c0dd8407161240fc1e68f7b05ce07740838053042e14bc1a882c280bf019c01240498092017c5758013004a2cd40dd83c5162a05541fc831b08220e740dd840703ce04c43a3874b16c21e443c585990a42118c5b1868b0a121b9c3288657038601ec5db871e80f729cc0bf8b9103dd017e024805f00262c241d081bb004a0f141888c4880c32cec0348b4080bf01240bc80128093004c03d805f009229ca02fc01300c2017c58f4061802605f400981bb0cb201ec03e8b2514b601843328275086a2ca43d585a507a501f620681ce80f7004c0dd865900f6004c20780a900fa40fc569407d817e01f2054c1ed16e22c7c57983f1037101f60348b2480b72dec1d28afd00b62dd2030cb2715a610342e6403b87c60f9c1dd838c8027004c030802501a6196c1358703141e3fbc01284070cb6034c24d826b0e062bac0548b3508222d743328d190d163e6c58a807d07f20c6c53985a901f2024c16a82c7050e085c7a583d70f0e15e401d40a9804a101c32d80d3093609ac3818d1901ee2d8c04982d5058e0a4430280db0aae2d8401383bb049e378a049c3110049004e01282ff00250186063809301e20184012865b01a63fbc03ecd17057a064c1b385b3004a10a481b8e7d080e196c069849b0b3634640ee8e071fc601f475980ad025a050203ec66b09d101861fa802504d610ac2d98d19080e196c069849b0b36288c4f68a030bb220943d687b10f1220440548a1509ee37d4272860308d2119c2c584bf097a289c2ab8445145227e4030807d0aa6120405940c7812603c4012840701a6196c24d826b1a32166c1fa80c71396299c5438a4b087a1ec440880a904b229e46fa84e50c0611a423384bf1516155c5468061032e0ab2063c3f5004a101c069865b0936130c7bd82990232046c57b88d515be16f42d483a3075e07ac1b287ab0f5a05ec673874903ea03bc08a8afb20b6079c0ad8003018d04562d7811482370094069865b1fde0fd4012842b080e034c32d849b1a321a2c7bd811b1f3616bc0fb8ecf03721eac3d68b2519ce1d243c4831b03f607cc10f817b022b04946dc4093812603c4012865b01a610ac7dd806713da0fd408a88251fde196208ac0251f76019c4f6840d0b36196c06985b30136288c68c842103ba1eac3d88cf7102202a450a84f71bea1394301846708d212fc25e869f1bae045c06d831f050e1572049c025012603c468c802500ce03dc08a89ca81ef0d7c160872101ed024e078802500ce196c1fa8093151a292c543840d08661ec440880a904b229e46fa846704ad024e01280671a321a2c32d80d3024e3fbc57e83a5081e034c1fa8ad3075216541b287ab0f5e339c38d83c90a760384315809315dd049e0128d190d16196c0698fef0237046c08ecd3d01f21d6467387810f5619947ec411b874a034c1fa8b7b164a0ea42f1836502e21ebc070871b0a7618ac5b380938622024a08ac40f07ea288c4f68fab1a7903de7598dd50cd503c6215801281b3040475c40b9864a058c72640ad81a20682052c09703b500e61de8dc080570fec32580c5089634ec7394025805600942758ab6805713ac0128039005602941fd81bb002610140ee8e7d0b6610a45f98fbb1a2e2e7c5ae8b6315d62cd407086650d4e0a24208800d086e1ba47af8b9d05620fb2052c025141e00e401581dd0b6610a45f98d17057a40dc57580ff02562d5c716856b034e01f45b080d11ff2358c269819e80b31ba464580fc807300ac01c8059013b071468b4059805600e40128b1517e600941fb802b15d60a245758e7d1a2e3eec0648b5d16c6038459a866506361a9c208800d0e761ba45ce403989d600e40128a0f00560f14024ceb51c2900ee69c84f2807300ac5f98025141e2c54575803902aa0eac1fb803b166a0c6c098874f16c20cfc345856116c61ef42b88b4e807700ac21485b3004a283c58a81550b362bac1d58d17057a312460990371d6a069401d80a316ba026c096812902e6012433281a118ce19546f2885f050100e6012812b16ad00ae0158025156e00e41df802b004a2adc718802b154600e40128ab7147201642cd8dc107722aac13c81e5159101660158a390b922af2015c02b013a00e401283bf14e500ae04e803900b206ec6718013004a0c2c1e08ce3080a109c0c28b630aae2d8434d816b06c63c9401583e707d2) (ReplayFast.packedGroup 6 0x37c49e805b01e2037a07bc547168d03c615d824304620c4a06fc04700b6037c53880611509038e0a58fce81bf011c02d80e301be08c42b280611505038e02380df04620b4206fc0331ba6068c26c40999e323f3202dc05b01322b2c2ad805b15a2159456780db8b32079204cc04700b624f451d405b80b60efc04c40d782ce076a04cc05b008e026406b85a30ab6031c2b28af90bd6200456e40d78ab6292204cc05b008e026402d8231058215945738adb081e0e8c066c3f50b7102661188565148d016e02d809880cb334c522405f8316373a02dc039008e122c49e84b6808f017c032804700b603340648aca819b34d473e80c78ab62ba2032c05b008e017c0328acb027a011c02d805f00ca02745654065877e020c549877912ed017e02d804700be026469a848a80bf016c02f809880b7011c02d8065018e032638180c8818f39f405fc55b1625019603280bf018e00cc381854a818f0d3c05fc05b008e02ce2b789f080cb020c032805b008e02cc04e89828167019402d8047013a1de454d40ad8d0e0caa032c05b0152019402d8047042602b44f889f50b3e16dc3fa8d39089a124c4f940ad8a4e019602d8065015315bc4a5406580b615bc03240a795363aac5874065939e23ec4fa405b80b60194053406d80da35447a940a7885202a481480a68153016c04e80a780b639f403e40a393361fcc558409b895a2d6202dc04700be10a426a805b0ade156c506405b9a6a00cc02d8d3280bf026c2d9842903ba0804005805e8137011c2d9842903ba345c15e90370a523d9407180ab080a36b40da80331ac634ca047c55b1dd5011e023808f013639f42ad8ad08137011c04780998ade277a047c047013239f4030808e8133011c03080938ade27d2047c55b164500d6238846f006901862d08386808f011c030808f07ea026404984290b6639f468b903701fe059c04d87f70ffe1d243da81e9075e02c456b80c506b22a4204dc55b19a62bd204cc0330131023e032808f013315bc2ad89ea811f016c2b2856f13d1016e2d881dd00b63fe42698d6280c3011c0308065857a16cc21490371a2e03fc086808b02ce39ba030c06100ca07742028dad0ade00cc734808f044e0a3c24a40658ade00cc206855b1cd2286c50083af12423dac3d6814b0321018603083f50ade01ec0404061865e01941fa856f0ada01843d687b30e921f6c0f480b119a60c04508869b07f9024e75883b503360d5c0b0408f8066156c6568c41143501ee2cf82a480cb0ecc1b5405b8b6607746b184bf097a142408881c306e2029c288816d0009011e02d804700ca020c547406580b6011c4b98eab1599011e02d804700ca0fd420289790b4232cc0f8831f076a023a032c05b008e15bc4a4404780b6020c2158065008e01ec03e408f899e066c2bb8dd9104d011e2158eab19ba0dbc754828b0732167c02340658ef2019203dc2310aca2a52032c56f1399016e032805b07ea023c4c2405b80ca020c02d406580f601942b2808504620b0468b83cf135603843328cd307460b3a047c5a1010101961db8d2100ca00ca042c42b00f901ee03d80838ab6084a03dc07b010610ac118807c810715941308cdf157d01ee215807b006601f62ad802e80f7019403d87ff0f6a0fd4258407b99a60c02032c40503ba10a42d982bd0a52345c7b284cf0156358c00a4061838e10d41d6844680bf149415e405b87ea337c25887b30fb6334c54e404999a6254a023c36b005d01160ee842901be36f468b82bd05e62eaa012c08f010a007a009c025008a124c012804501a6196c7f78025008a3464069865b01260b1c30282d5051e0a4402385b30852101c24d801303760124013834d0282128c16982bd034a0f147cf828301323c32024ceb30d3e0b6c3408f52808f009402280d30cb63fbc00981bb0cb200941888d11004a0114069865b06220b1c11582d5051e0a441f183e70282101c68c849b0b36036c0238027049e378c1cb826f1e1204ca023c69f0136161c72f84e709ee11d2022c049008a009406b8046808b009400981bb0092011c2a084290b660c4411384071a2e0af481b805b1fde3c5416280a3008a12d41b086d30b25016e68b80ff0b660c4411386510cae1b4436b84c10b2619341b385c50386023422886131ea5011e02382ff0049011e0248061008e004c0dd8025060e0a342038427019a17640d9818100b62e247aa8f7108b9016e0d98218808f00940248061008e004c0dd85d90622019402f805a80cb41141888227080e1b943708f151e4215f42c186951fc61bf437d86190041017e0098025009201840238d79208a194402f869500e601ec607885f1bca019203dc07d06522d82023c061002606ec2ec802506220124023805b844e101c5398a671ef633242e68f930f5a2a2c05887490d36343c66883e7204d011e01283110092089c203807b0b321a6c7fc805b06c20f841f383230642343c228804504a2020c13f834d0c5a1614023405b804a0c44024807b1ff22e34009816501520d1405682b7008a093437986ed014e016a056c049004a0c445c685990026343c25a845300b502a67fc869b06220ae471780450646020c22882511cc101ee00981bb00c2176401283110092089c20380ad0da23ccc34a86991fde3c8416280b1019e0fac05488ef02fe01ec1a980b300ca)) (q (ReplayFast.packedGroup 6 0x30649e80090182019400280dd01b228aa06ec065000a070452180d980c202d2032c005002e02642ad847300ca334c4908a85091212a2060c009000a005c06c800f018203742058a2f0e42156c51b40dd800a02d419a8cd2818300140e080c108921c842ad8a7e818300143cd87b30fb6030206cc00901b2001404f855b0a0a2a1204ec0050137026c04e40d9800a005c06c840b149a1c842ad8a5881b30fd421987b30fb6035e6698a5481ab0c2c29140d1829602c4418409b8ffe1ed4002801701ca28b2004c009013600142b28a6f15ce02f615d8b58807f016c15d8b0e8013026c0028009007e29bc55984cb16a500fe00b803f0e9a1d243e687f70a6e01665188a6b018a02f202ac3f706360e7c6e78055067d00fe01f80588013026c2b2801716222d6466987f70e920c3c67680b10011032e26d81b71691026e49e809a8183334c05aca7b038228ca01bc00508e60194490815d006d019620680648137001404d84730aca00da04eccd31465026e00b856514ad026602d806114a901de01f8ab300b3163c54d403f9d0a3d8c5a9815d1619003e51681c114a5002604b80ca800b016421480050012077401f8d17033a14240078bb504ee16645e940598012016403b846d031902161a58b5080ef002468b803f0a120ba202cc009000a345c084810b00f20da403b403f800a01da015cfe91a8500162ad8d1701c22fcc7dd8009010a001456e8b3f15521684030802b16660d3c59c40058012156c5f980471a2e03840428005073e0264208809d00b2026c01f8b5481373c9c0308b6e81332fcc0238009010a156c1cf8098800b2fcc02380090ab60af468b80ff021a10a42d9903700f202140c9839f013602740028059956a0184560400588220c6c00285750b420abc02c8b5a800b0e1c04784f70009026e004855b010a2fcc04ccaf505da0274574408583fe040c07f8079033a0a7426640598f5a10e2004c0590aca026400480d7010a3cac04d8ae6810b016403bc55b01a1002604c80470aca01640dd8085001201dc2398cd3157d01de02b80468013345c0708535008e07b44b6884912f60ea420681c705123e4c49087ab018202d40a78cf705ba0b5c32f8f5306be1a844c880770476002204cc56501aa026404e8ab2813301642b280d501ae156c0688f2b0131035e04e899c81ab159402c8017010a067406b80d9153e2afc66987ff0f6a10e406a8aa681b33aac1b783a91641035e00b89870a0a26aa042c05901090356359807281a3027401740999d562d62048c0a7130501ce1dd8e9a80b302745f980591cfa01cc040cb7715f201845af407380b239f4728859f17e6011c1fc8fbb0102026456d4059813a2fcc023858f0e921eb47dd8e7d0fee155402c8cd316b5016621c8add038e2aa201fcb5b0b4200aa00bc32d022a000400b803f06160f040b5869b1ff23c941b18f7d01ba0f841918321045e03f463b80d90a1d00fe00b8001046201cc6bc4017802e016406880f0802f168c0688001007e0b0420c80911002005a01fc55b007d034602c80d101aa2a240e0818519a9035602c80d108320b42068c93d0b46159475485a3000203446718e51037e06145a940d188322672065c4f7061604d2050c5a31d5102462b28aa6811b2a941ec8ab080b32fcc000808d0832024402c807c811b00041e080011a2e042408580d680b337cc122401f8142266200bc5651565000600b832d022a01642578017065a045402c856f003e00cc03d808d0252005c196811500b20c1c2b7828d000216dc3fa87f719ce1d2408f845720b5023601981290ade0004076844f14020e8c2db87ff0f6a3b3a02cc083002d007e2138fd308060c1c00f8b8d00fd007e201828d060e034c05780710592035409e801e806f334c5414017806e04a42ad8016806f00dc02c8d79068d016601b812509ee322201bc32d022a017401b832d022a049421384050d361b740c28059061600040d9850d065a023408a40af8526040425f80cb015d009627b8025026e04e408280d0827b04140cc408d81b20924068801f08e205b4046822c8257167c1104125806e35e41968115030a01ce2ad829e80df1ef41a98fd0806f0cb408a81851cd1005e2b7803301e6113c00ac1c113b5000600a832d022a16d468b810700023d5a00ac1250a6a0cb408a8015080a16cc21281dd19e6080c15e810905ca133c1534015800216d40928535065a04540948015020e414200ac405084a077441380150e6a363c1f68073006e0ecc095822506c206d4816801700de3e0413f8dcd1ff104ae039822f04b6197417d8f610dd219a407e857f099100de202835b006d00561f3831f0a5d000615e832d022a01742d981250a6a109412980151a2e03ec000812b1cd101ce34c869500e603f46c4412d81fa0be2095c5970d363da40a2405187ce014201ac50903ba165c5e984bd006904960928129865a106408a4071860e0a342018edc80db01c4036412785262052092c125065a2fcc08a4125805e0cb408a81850065039e0738e10823f26fc1a189fa82370aec50441158ab6044601c80de81e715bc50d40f18aca28d2076c56f1391037e02d80df01e2044409f84150b4615bc1fa892108661eac3d68ce70e9207d4667905b01da03cc09d8031022a14540af873d124e0dea08ac56516ed044615d8b5a81e3) (ReplayFast.packedGroup 6 0x6c4002800f031200b401f8087149d00fe0168005001e0624033806501ae20b4526402d805a0cb4002800f03120c1c203806708f615945378599003216dc3fb8749091e16346fc807e8033019c2138407051a016437286e300fe006432b86290b56077a016c005001e0624146830705aa019c01683ff08920c12016c00f000a0c1c0c480670aca00b42ad8cd3150a298454183ef0a1210e468a848e805b003c002818900ce101c3fb87ff0e921f2c3da905b19a20ebc058814b14c2298c24d84bb1e52190c32884c7004e083a007c00505fe003c016855b006e00fc49e800f800a34fc0168005001e013c02b8a4e809f0014007855b006e0262016c0051a7e00b4027801f000a0c442b28069017a025c03484150b4616dc78987f50fee038407c8ce70e9207cc1878e5502f602c40a5813503ae0eec597805f16b616bc72384a106d1013e00282ff009e0c44002404f800a101c00f802d0aca0fe4196806915ca2b9c66985990fee1d243c4830f1caa02c40a58b8d08c2156c57485090e422f4c2968ad5083612d43458e3b1e9500b60028d3f003e025c002855b005a1594027806114e229b453780d919a629ac3fb84970e92038418780b1024501862ad802d009e007c0028311081a3eb43d687491caa052c3d987db07523e4c0588565012e04cc5c685b719a604ac54182cd03a614242cc819701562f4a027ca3f0a0a2912016c01f000a345c15e8e7d01fe040c086806d019e00b42b28080805b01e404b846d014a12cc138804e803f15b400f802d0b4600141468307080e019c03282d508b216dc3fb87ff0e921ed474685511d9e032c5858b2b1caa017c0a58369169900b6002818914ee334c3ff87b503120c1c0338a5d075e3a34534401f800a0bfc00f856d005a016c2ad803705762c5a016c01f0ada0464016806105762d22030c069003d00b61fc85a3119a2b84207849907521eb43d983651f2634a43a487db1caa334c016401f800a34fc2b68005003e003c528855b01bd007e196856d00c22b845348d17003e03845a48497168d01862ad808b1cfa2bb40308b64811729040308a7680cb0c1c21380651fa602dc28b8657035e2e3468240898066113a042c03301e501de2e585c480e30fc42f1406b83c6345a032c0cf00e101661ef806a80a707740294057865a045201bc32d022100c60a380ac804b100c0a4401f800a196c06984070936346400f8d17057a03fc081810d00f211c40458ed4803f37542148eb31cfa3eec2d9866b1ab61bfa007c189008d0016492800480132c4c02f8afe800b003c00480e1000a005c23d8025003e3c4c2db8f1107a2104c3fa87f71a721d24042807700622abc55284bb03aa1c843cf853d156900c600b800f003e009400480e11e26001423d85b70fee1d2403b84131d0a2cb4390855b16a9007e007801f006200240028bad1b5e044c07080a30b3600946698f130fee0f1c3a481e903ce052c2c78037013e023c7ac84670d2e1a4c015852b01fa1b442c28e94806f267405d8ab28063005c048401f804a003c002847b0012038478985b71e2210241e38413082a1fdc0bd874903d2079c058814b003e11840188037012e163c598830b048e0eec7648e87007618bc0964037801e005c252403180b6163c573401f804a00240708f13001e105400f80d1013e023a00fc02500120384789800f000a11ec2db87f70e923c440bd84150826005c00f858f15ce2cc404a830b048e0eec2428072803f03847898413007e2bfc080801e804b003c002847b002e28c40df85b714d61fdc3a480dd021d007e04a830b07761ddc123802502ae19a4018400f927a001404d800f000a005c02b400f8012003c0708d8a801f001400f8017001e001428280b4803f007c02c8065006d016600280170131007e0028017003e01643d687b30e921f6c2c78cd31506156c04f8a8480b3005c00280e5003d00c6358821c803f0fd452a82ed0b420e64659840b04f62932004c005001200c402c847b0b6e1fdc3a4801f1d4a015445d8aae80d3103c2d1830480ab005c0534031800a16d4004801700b200c402a896b15362ac4046844319a603a41fc8a930fee300478887490a0205ec2c781e903ce2acc058814b0172049c04481d280ab001423d8055000a00c400b8eab1306117c66989770fee1d242c7899d013e156c0114059801224f40028017013a015e02c896300ae295202cceab0a0a256a02acea9133500c65188a6d1d56257a004c009006201640608055155e2a4c0348ab080ab168c0df8ae308be2d42004c03100b203040048a9305762ac2004c03100b20304004855b00aa03645ad845f018d03462b68ae080ab15b4570845f169100c602c85a30182002400b80d100622abc54d85b707f21fd43fb87910e9216640f3814b0ab615b455a80f70a1216bc39083690a5a3e8c235869308260c6c1cf80fd01a900c62d181bf0ab62d542848721165a104c4808017161a168c5a885b71e2616643fb80ef0e921e247b18fa7029600c402a852c81a30304004801701a22a6c1fc8ab119a61fdc3a481e903ce02c40a584610ada2ab2068c0c10012027c047846709ee156c5ad8cd30fee1d247b180d11f4d0156345805480b30304004800514620374535833900b103765368cd30fee1d247b1814b0ab615b45388fd114d1036604b84f702d1))) (q (q (ReplayFast.packedGroup 6 0x643d58d39007a1ba400686a7005e1424037801d0a9200cc23c84bb09e100f600a83c1003615ac01ccd790061006600d80190cbe00d42b5803100760ebc3d888110c562f143374021803600842b88018804300ec15e817b00023d4c350803508160ebc3d5879106f20c643d68749003615ac0188d17004210a40ee806f00663a1400f84031a0a013200ac00f00560f1473e80350076009c1d787ab0f220054011402b8776009600d8eb500431584011400f8072003c00d802702aa16cc1a7870306aa05cc27f8c1c801f01ac064400581760314019400383ba0b9481880fa800300840008025005500060078399000200f4001831f000a00cc1fa81c1003e100c11380631bd600dc0a5840d0e5900f60018001007a003c002802d00ba00dc08e801c801f002c007403d9f760006000803d000a00d201ec0010746001401d402580360ea4002802480430eb41d58021000a004c1d68034800300047cd403b8002265201bc00112fd00d600089a0806700044d44031800226ca016c00112d100ae0008a0e804f00044c54025800227e2010c0011629007e0008970803b00044d7401b8002256200cc0011349005e3578ee0802700040094015857a1a9c26e400f8002262c1d489a08017000401e400981c205ec20f824700e600ec131400580020102001c001007a2682000c009000a005c213828d0806003c0028009002e0004001828d0806109c11383031a1e002c82e838b07ca3dc2008c3c106060092007c1dd1ee2002e20182271e52114482e4005800a002400a893d001e000c005801b0a0e024c08385a10b6e1fdc3ff87490f6a334482d8435029602c410a8d03002239a2002c083000a002c00c80931d5615bc4e74019800a002c05440158016006c00c8a4f00122fcc005801b0032293c0048983002a015432d80531a323cbc341801d1e52008200ec65b080e012a00cc01b0016006400180b28033168c005801b13060064754852715350066005801b003e27c200ac01b001600c405f40098016006400180150ade002200ac56f0032000c02b800b002900662b7800b0032007c00440198016016c00c80830b46005c00289cf1206252a00cc00b003600640018057016500662b7855b0016006c01b8213000a27c2005c00b00320074015856f001e000c07287b30fb600b42d981dd0a12358c0bb84bd097e070c01a8f531b923f1430d8026805b01ec2db402b8ade006400e800f0016000c2d981dd0036156c5048a0d0b42358c2db84bf0fee00d43a48e5502960da200ec56f0032002c2d981dd065a006c2da802b075200740418005086a345c3d887b301c21cdc3ed80490ab600bc13a8d63078a12f425f8c61024200d42808075057e1ef2015c00b003600ac04180050ef2274a015c01b129a007e0418004803b006c01940198ade006c00c8003195e0ea400182ed0601006600c83a900160cb400d855b005e084c68b800501c205cc75a83c51826129c39c80bb09bd006600d855b04260014699400b8ade002c0018019075201a417689c48033002c0078003003626fc00c89d30ab628342b28a0b1412117c66989e30fee1d2472a814b0039006600189bf001e101c069865b0936007a005c01b006600b41d480190016156c10980050aca255200cc02d0752006c00c800b8056002c002893d06de26da00cc55b005e084c2848005128a12643d687490032253a019c07d006300cc0058004805b006c015800b000a274c4df80a1129900ae00d807c803f046c4f1401b8e061004403801b008e15bc00f401b8ade0cb4381841d00b2100400f801b069e36f400786191b823a3415e8d17008a0e0c1c4800b1ab609341598fbc803f13ac381841d003e3684002401f81ce07e200cc0e31ca900460838827015e054408b84710055003e001800100221c0c00785a3006615bc2ad80850aca06fc51289db0b32006400f4011800615bc0088a07001e168c0f680890b6e1fd4673811f005a278c03381bf13a500b6001856f0022046c0074011805a003c20780030002168c019856f006227dc2db85451e261fd44e780e119ce00441a189ee806301a4007402d8006003c019856f0ab6007e4f582bb1441005602d82bb13e9003e275800f000615bc019855b1391003e00f8107084a000c019856f001e281c044859f037e274c0088053060e0144413400f800600cc2b7800f0ab60054042400f820e10940ee800300660c1c0078826803f15bc00180090006007c2ad8088803f000c019856f00f616dc3ff87b50ab601c44f5400f851a0044268400980ae011c4dd4003800a003c0d8802d000a003c1468407084e01940338003003e2bfc00484131b9e16bc1f780eb0a9a3c4a00fc02d0b46003c0028307051a0b5400185b70ff220443fb87cb0f121d243fa879100ce0194213840707f215941878e550162052c5c682c3093601fc10b8643063200c400f8413073e39e478980e11cca0bdc32f82390d7219ba00fcb2f165a2cc472c859908b614aa001c005001e019c00f830700ca109c14682d5080e00b42d18097091a06ec2078069019a0e8c58288dd1606334c25d84910fea1fdc3fc8d8b19ce34e43a487cb1022038407a80ef199e416c6688e650162030c09d865f01fa2e3424d8003076213b433d8e7500fe190c3dc853f1046381c72c866f16022f62016c005001e) (ReplayFast.packedGroup 4 0x35bc01d83f50b5234f402180370036244c2138667039a001c018858f0782009a002c003005a1c0c01a8001081e0fd40078009004e1c0c0008003005a00d420783f508621eb43a4800d006241547c981e70036004400f8005030a155c011401182960042006c027000200d420783f508621eb43a4800d005e16bc00b818500663a1400f869b1ff2194403b8450801b009c20783f508621eac6738f850686006c2f5803a80131c0c0008003005a00d420783f508621eb43a4858f0062002401d812f005e003401b8015043600ca00ac03507ea10c43d687490b1e00c42848e85003e0c0c247400d881e0fd400640098e060004001802d006a103c1fa8009001f00dc006cef3003900263818001000600b401a840f07ea10c43d687490b1e00c43d58ce7001a008c7c28f391e92002400d400d8e4240fc00d4003800600947dd8003801e00d401d840b001a000415e817b002a006c2b5803119921eac3d687910f12000c00c8027185a1aec23140198612406a001c035057a05ec2b580311a2e10a400f8029004e3124202869b062e0d8c0014015801a003c01d8e7d00461a9c15e817b006a102c0008015006a331c01d40158f561e4472e8379004e0c647928557006100362d9802b0076003c01a80150782006c68b80e10ad600c4010865f075e)) (q (ReplayFast.packedGroup 2 0x400287710002000c003803b004e04c406d8030800f000c0028d6e8007008c0028003004e155c01c40038046000c0168001000a100413c803b1c32158400d4001800a000c01680350002001c01183f518da250c097801b077600ea003c03507ea000c016840f0002001463684310f561eb46738749003a) (ReplayFast.packedGroup 0 0x72b80130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27059 : (runProg 6 (evenMask 217) (s27059,get4 s27059 0) p27059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h44 h46 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4996,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z167 u20 20),Z4104,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1039 84),Z5280,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1799,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1799,Z1799⟩,(R u113 Z2921 113)⟩,⟨⟨Z329,Z4517,Z329,Z329⟩,⟨Z1200,Z5588,Z1200,Z1200⟩,(R (R Z2081 u103 103) u120 120),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z519,Z4826,Z519,Z519⟩,⟨Z1395,(R (R Z6042 u16 16) u80 80),Z1395,Z1395⟩,(R u109 Z2315 109),Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R Z5030 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z207 1),Z4231,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1114,Z5437,Z1114,Z1114⟩,⟨Z1845,(R Z7638 u24 24),Z1845,Z1845⟩,Z2999⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4572,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),(R Z5625 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2170,Z3339⟩,⟨⟨Z547,Z4854,Z547,Z547⟩,⟨Z1419,(R (R Z6342 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2384 45),Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),Z5225,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1654,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1654,Z1654⟩,(R Z2731 u125 125)⟩,⟨⟨(R u14 Z264 14),Z4351,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1139,(R Z5482 u103 103),Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R Z7786 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u65 Z440 65),Z4675,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1332,(R Z5682 u103 103),Z1332,Z1332⟩,Z2215,Z3424⟩,⟨⟨Z573,Z4927,Z573,Z573⟩,⟨(R u84 Z1453 84),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u49 Z2490 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1020 84),(R Z5250 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1735,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1735,Z1735⟩,(R u56 Z2791 56)⟩,⟨⟨Z300,Z4427,Z300,Z300⟩,⟨Z1174,Z5532,Z1174,Z1174⟩,Z1972,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z488,Z4774,Z488,Z488⟩,⟨Z1358,Z5733,Z1358,Z1358⟩,(R u60 (R u44 Z2252 44) 60),Z3489⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4967,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2519 113),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5004 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R (R Z7080 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2579 49)⟩,⟨⟨Z176,Z4206,Z176,Z176⟩,⟨(R u29 Z1044 29),Z5292,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z1815,Z1815⟩,(R Z2942 u125 125)⟩,⟨⟨Z340,Z4525,Z340,Z340⟩,⟨(R u84 Z1232 84),Z5593,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u109 Z2110 109),Z3317⟩,⟨⟨Z529,Z4832,Z529,Z529⟩,⟨Z1402,(R (R Z6234 u16 16) u80 80),Z1402,Z1402⟩,(R u109 Z2321 109),Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z921 84),Z5042,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7304 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R u65 Z232 65),Z4235,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1119 u24 24),Z5448,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,(R (R Z7642 u24 24) u64 64),Z1854,Z1854⟩,(R Z3025 u63 63)⟩,⟨⟨Z385,(R Z4627 u103 103),Z385,Z385⟩,⟨(R u93 Z1299 93),Z5638,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2183 u108 108),Z3357⟩,⟨⟨Z555,Z4871,Z555,Z555⟩,⟨(R u60 Z1426 60),(R Z6451 u24 24),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2397 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),Z5229,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1658 u80 80),(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u56 Z2747 56)⟩,⟨⟨Z276,Z4378,Z276,Z276⟩,⟨Z1145,Z5494,Z1145,Z1145⟩,(R (R Z1946 u40 40) u46 46),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z455,Z4737,Z455,Z455⟩,⟨Z1341,(R Z5709 u103 103),Z1341,Z1341⟩,(R Z2236 u108 108),Z3452⟩,⟨⟨(R u44 Z581 44),Z4931,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1470 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2507 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4079,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1026 84),Z5258,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1751,(R (R Z7441 u16 16) u80 80),Z1751,Z1751⟩,(R u127 Z2831 127)⟩,⟨⟨Z309,Z4447,Z309,Z309⟩,⟨Z1179,Z5536,Z1179,Z1179⟩,Z1976,(R u127 Z3242 127)⟩,⟨⟨Z500,Z4779,Z500,Z500⟩,⟨Z1368,Z5769,Z1368,Z1368⟩,(R u60 (R u44 Z2256 44) 60),Z3496⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4972,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1494 93),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2526 49),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5013 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u84 Z181 84),Z4211,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1077 93),Z5419,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,(R (R Z7481 u16 16) u80 80),Z1821,Z1821⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z349 u103 103),Z4531,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1239 84),Z5601,(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 Z2122 109),Z3321⟩,⟨⟨Z536,Z4842,Z536,Z536⟩,⟨Z1409,(R (R Z6307 u16 16) u80 80),Z1409,Z1409⟩,(R (R u109 Z2328 109) u125 125),Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z5211,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z247,Z4320,Z247,Z247⟩,⟨Z1124,(R Z5456 u103 103),Z1124,Z1124⟩,⟨(R Z1865 u108 108),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u127 Z3043 127)⟩,⟨⟨Z395,(R Z4631 u103 103),Z395,Z395⟩,⟨Z1315,Z5656,Z1315,Z1315⟩,Z2187,Z3385⟩,⟨⟨Z560,Z4883,Z560,Z560⟩,⟨Z1440,Z6534,Z1440,Z1440⟩,(R u109 Z2421 109),Z3617⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,⟨(R u84 Z972 84),Z5237,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u126 Z2769 126)⟩,⟨⟨Z286,(R Z4392 u103 103),Z286,Z286⟩,⟨Z1160,Z5515,Z1160,Z1160⟩,Z1951,(R u126 Z3195 126)⟩,⟨⟨(R u14 Z466 14),Z4742,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1348,(R Z5717 u103 103),Z1348,Z1348⟩,(R Z2240 u108 108),Z3458⟩,⟨⟨(R Z612 u80 80),Z4954,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1476 29),Z6839,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2511 113),Z3679⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1030 84),Z5262,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1756,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1756,Z1756⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z316,Z4470,Z316,Z316⟩,⟨Z1187,Z5553,Z1187,Z1187⟩,(R Z2000 u40 40),(R u127 Z3246 127)⟩,⟨⟨(R Z507 u78 78),Z4808,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1375,(R Z5791 u103 103),Z1375,Z1375⟩,(R u60 (R u44 Z2262 44) 60),Z3506⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4980,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2531 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z5022,Z900,Z900⟩,⟨(R u93 Z1581 93),(R Z7227 u24 24),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u84 Z186 84),(R Z4223 u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1095,Z5426,Z1095,Z1095⟩,⟨(R u44 Z1832 44),(R (R Z7486 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 Z2990 126)⟩,⟨⟨Z353,Z4536,Z353,Z353⟩,⟨Z1254,Z5612,Z1254,Z1254⟩,(R u44 Z2150 44),Z3328⟩,⟨⟨Z543,Z4850,Z543,Z543⟩,⟨Z1413,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1413,Z1413⟩,(R u126 (R u109 Z2361 109) 126),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z5217,Z936,Z936⟩,⟨Z1641,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1641,Z1641⟩,(R u113 Z2714 113)⟩,⟨⟨(R u14 Z258 14),(R Z4338 u103 103),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1133,Z5468,Z1133,Z1133⟩,⟨Z1871,Z7738,Z1871,Z1871⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z405 u80 80),Z4653,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,Z5674,Z1322,Z1322⟩,(R u44 Z2198 44),Z3397⟩,⟨⟨Z564,Z4923,Z564,Z564⟩,⟨Z1445,(R (R Z6716 u16 16) u80 80),Z1445,Z1445⟩,Z2469,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),Z5241,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2779⟩,⟨⟨(R Z295 u78 78),Z4403,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1170 u24 24),(R Z5524 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1962,(R u126 Z3199 126)⟩,⟨⟨(R u14 Z476 14),Z4746,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1354,(R Z5725 u103 103),Z1354,Z1354⟩,(R u44 Z2246 44),Z3464⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4959,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z6881,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2515 113),Z3684⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4100,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1035 84),Z5272,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1765,(R (R Z7455 u16 16) u80 80),Z1765,Z1765⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z320,Z4493,Z320,Z320⟩,⟨Z1196,Z5566,Z1196,Z1196⟩,Z2071,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z511 u78 78),(R Z4818 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1383,(R Z5818 u103 103),Z1383,Z1383⟩,(R u45 Z2309 45),Z3533⟩,⟨⟨Z767,Z4986,Z767,Z767⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7069 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2551 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z774 u80 80),Z4997,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u84 Z173 84),Z4194,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1040 84),(R Z5285 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1800,(R (R (R Z7464 u16 16) u40 40) u80 80),Z1800,Z1800⟩,(R u113 Z2928 113)⟩,⟨⟨Z331,Z4518,Z331,Z331⟩,⟨(R u84 Z1228 84),Z5589,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2083,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z522,Z4827,Z522,Z522⟩,⟨Z1396,(R Z6055 u24 24),Z1396,Z1396⟩,(R u109 Z2317 109),Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R Z5031 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z5438,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R Z7639 u24 24),Z1847,Z1847⟩,(R u60 Z3003 60)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4603,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),(R Z5626 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2171,Z3341⟩,⟨⟨Z548,Z4861,Z548,Z548⟩,⟨(R u60 Z1420 60),(R (R Z6343 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2386 45),Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z5226,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z7417 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2734⟩,⟨⟨(R u14 Z265 14),Z4352,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1142,(R Z5483 u103 103),Z1142,Z1142⟩,⟨Z1924,(R (R Z7814 u40 40) u64 64),Z1924,Z1924⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z5688,Z1335,Z1335⟩,Z2230,Z3427⟩,⟨⟨(R u44 Z574 44),Z4928,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1456 84),(R (R Z6782 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u49 Z2497 49),Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1022 84),Z5251,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1736,(R (R Z7438 u16 16) u80 80),Z1736,Z1736⟩,(R u56 Z2794 56)⟩,⟨⟨Z304,Z4428,Z304,Z304⟩,⟨Z1175,Z5533,Z1175,Z1175⟩,Z1973,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z489,(R Z4776 u103 103),Z489,Z489⟩,⟨Z1359,Z5738,Z1359,Z1359⟩,(R u44 Z2253 44),Z3491⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4968,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2521 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5005,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49)⟩,⟨⟨Z178,Z4207,Z178,Z178⟩,⟨(R u29 Z1057 29),Z5293,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),(R (R Z7476 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2946⟩,⟨⟨Z343,Z4527,Z343,Z343⟩,⟨(R u84 Z1233 84),Z5598,(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u109 Z2115 109),Z3318⟩,⟨⟨Z531,Z4833,Z531,Z531⟩,⟨Z1406,(R (R Z6235 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2322 109),Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z922 84),Z5208,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,(R (R Z7305 u16 16) u80 80),Z1606,Z1606⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u65 Z233 65),Z4236,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,Z5449,Z1120,Z1120⟩,⟨Z1856,(R (R Z7661 u24 24) u40 40),Z1856,Z1856⟩,(R u127 Z3037 127)⟩,⟨⟨Z386,(R Z4628 u103 103),Z386,Z386⟩,⟨Z1304,Z5653,Z1304,Z1304⟩,(R Z2184 u108 108),Z3359⟩,⟨⟨Z556,(R Z4876 u103 103),Z556,Z556⟩,⟨(R u60 Z1429 60),(R Z6471 u24 24),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u127 (R u109 Z2411 109) 127),Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z969 84),Z5230,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2750 56)⟩,⟨⟨Z277,Z4379,Z277,Z277⟩,⟨Z1146,Z5510,Z1146,Z1146⟩,(R (R Z1948 u40 40) u46 46),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z459,Z4738,Z459,Z459⟩,⟨Z1342,Z5710,Z1342,Z1342⟩,(R Z2237 u108 108),Z3454⟩,⟨⟨(R u44 Z585 44),Z4932,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1472 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2508 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),Z5259,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1752,(R (R Z7442 u16 16) u80 80),Z1752,Z1752⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z310,Z4450,Z310,Z310⟩,⟨Z1180,Z5537,Z1180,Z1180⟩,Z1996,(R u127 Z3243 127)⟩,⟨⟨Z501,Z4802,Z501,Z501⟩,⟨Z1369,Z5774,Z1369,Z1369⟩,(R u60 (R u44 Z2258 44) 60),Z3498⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4973,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1496 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2528 49),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5014,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2602 113)⟩,⟨⟨Z182,Z4212,Z182,Z182⟩,⟨(R u93 Z1082 93),Z5420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1826 44),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z350 u103 103),Z4533,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1241,Z5602,Z1241,Z1241⟩,Z2133,Z3323⟩,⟨⟨Z539,Z4843,Z539,Z539⟩,⟨Z1410,(R (R Z6311 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2357 109),Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3974,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R Z5214 u103 103),Z927,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7400 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u14 Z249 14),Z4322,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1125,Z5457,Z1125,Z1125⟩,⟨(R Z1866 u108 108),(R Z7676 u24 24),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z400 u80 80),(R Z4632 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,Z5657,Z1316,Z1316⟩,(R Z2188 u108 108),Z3392⟩,⟨⟨Z561,Z4884,Z561,Z561⟩,⟨(R u84 Z1441 84),Z6546,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u127 (R u109 Z2424 109) 127),Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z5238,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2770⟩,⟨⟨Z289,Z4399,Z289,Z289⟩,⟨Z1165,Z5516,Z1165,Z1165⟩,Z1953,(R u126 Z3196 126)⟩,⟨⟨(R u14 Z470 14),(R Z4743 u103 103),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1349,Z5718,Z1349,Z1349⟩,Z2241,Z3460⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4955,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z6842,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2512 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1032 84),Z5263,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1761,(R (R Z7451 u16 16) u80 80),Z1761,Z1761⟩,(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩,⟨⟨Z317,Z4471,Z317,Z317⟩,⟨Z1190,Z5554,Z1190,Z1190⟩,(R Z2001 u40 40),(R u127 Z3247 127)⟩,⟨⟨(R Z508 u78 78),Z4813,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1380,Z5797,Z1380,Z1380⟩,(R u45 Z2303 45),Z3527⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4982,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7038 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2532 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,Z5023,Z901,Z901⟩,⟨(R u93 Z1582 93),(R Z7240 u40 40),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u84 Z187 84),(R Z4224 u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1101,Z5432,Z1101,Z1101⟩,⟨(R u44 Z1833 44),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 Z2991 126)⟩,⟨⟨Z354,Z4564,Z354,Z354⟩,⟨(R u29 Z1255 29),(R Z5617 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u44 Z2151 44),Z3333⟩,⟨⟨Z544,(R Z4851 u103 103),Z544,Z544⟩,⟨Z1414,(R (R Z6326 u16 16) u80 80),Z1414,Z1414⟩,(R u126 (R u109 Z2363 109) 126),Z3582⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,Z5222,Z953,Z953⟩,⟨Z1647,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1647,Z1647⟩,(R u113 Z2719 113)⟩,⟨⟨(R u14 Z261 14),Z4346,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1134,Z5475,Z1134,Z1134⟩,⟨(R u45 Z1873 45),(R Z7740 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u1 Z408 1),Z4655,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,Z5675,Z1328,Z1328⟩,(R u44 Z2199 44),Z3401⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u84 Z1447 84),(R (R Z6733 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2475,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4055,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),Z5242,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1712,Z1712⟩,(R u126 Z2780 126)⟩,⟨⟨Z296,Z4404,Z296,Z296⟩,⟨(R Z1171 u24 24),Z5525,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1963,(R u126 Z3200 126)⟩,⟨⟨(R u14 Z477 14),Z4771,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1355,(R Z5726 u103 103),Z1355,Z1355⟩,(R u60 (R u44 Z2248 44) 60),Z3465⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4960,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2516 113),Z3686⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4101,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1036 84),(R Z5277 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1770,(R (R Z7458 u16 16) u80 80),Z1770,Z1770⟩,Z2893⟩,⟨⟨Z323,Z4494,Z323,Z323⟩,⟨Z1197,Z5567,Z1197,Z1197⟩,(R (R Z2077 u103 103) u120 120),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z512,Z4819,Z512,Z512⟩,⟨Z1384,(R Z5823 u103 103),Z1384,Z1384⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3534⟩,⟨⟨Z768,Z4991,Z768,Z768⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2552 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3774,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z776,Z5002,Z776,Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7077 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2557 113)⟩,⟨⟨Z174,Z4198,Z174,Z174⟩,⟨(R u84 Z1041 84),(R Z5286 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1812 u103 103),(R (R (R Z7465 u16 16) u40 40) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z332,(R Z4522 u103 103),Z332,Z332⟩,⟨Z1229,(R Z5590 u103 103),Z1229,Z1229⟩,(R u45 Z2084 45),(R u127 Z3300 127)⟩,⟨⟨Z524,(R Z4830 u103 103),Z524,Z524⟩,⟨Z1400,(R (R Z6110 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2318 109),Z3543⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z5036,Z908,Z908⟩,⟨(R u93 Z1593 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2628⟩,⟨⟨(R u65 Z226 65),Z4233,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z5443,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R Z7640 u24 24),Z1848,Z1848⟩,(R u60 Z3008 60)⟩,⟨⟨Z382,Z4604,Z382,Z382⟩,⟨(R u93 Z1292 93),(R Z5627 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2180,Z3351⟩,⟨⟨Z550,Z4863,Z550,Z550⟩,⟨(R u60 Z1423 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2393 45),Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),(R Z5227 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),(R (R Z7421 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 Z2738 56)⟩,⟨⟨(R u14 Z267 14),Z4370,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1143,Z5488,Z1143,Z1143⟩,Z1943,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z447 65),Z4734,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z5693,Z1336,Z1336⟩,Z2231,Z3430⟩,⟨⟨Z579,(R Z4929 u103 103),Z579,Z579⟩,⟨(R Z1462 u124 124),(R (R Z6784 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2505 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1024 84),Z5252,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1737,(R (R Z7439 u16 16) u80 80),Z1737,Z1737⟩,(R u56 Z2797 56)⟩,⟨⟨Z307,(R Z4438 u103 103),Z307,Z307⟩,⟨Z1177,(R Z5534 u103 103),Z1177,Z1177⟩,Z1974,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z495,Z4777,Z495,Z495⟩,⟨Z1360,(R Z5762 u103 103),Z1360,Z1360⟩,(R u60 (R u44 Z2254 44) 60),Z3493⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4970,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1491 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2522,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z7151 u40 40) u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u84 Z179 84),Z4208,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),Z5298,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z7477 u16 16) u80 80),Z1818,Z1818⟩,(R u60 Z2949 60)⟩,⟨⟨Z347,Z4528,Z347,Z347⟩,⟨Z1235,Z5599,Z1235,Z1235⟩,(R u109 Z2116 109),Z3319⟩,⟨⟨Z532,Z4838,Z532,Z532⟩,⟨Z1407,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1407,Z1407⟩,(R u109 Z2324 109),Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z923 84),Z5209,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7345 u40 40),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u65 Z239 65),Z4314,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1121 u24 24),Z5454,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1857,(R (R Z7662 u24 24) u40 40),Z1857,Z1857⟩,(R u127 Z3038 127)⟩,⟨⟨Z389,(R Z4629 u103 103),Z389,Z389⟩,⟨Z1307,Z5654,Z1307,Z1307⟩,(R Z2185 u108 108),Z3372⟩,⟨⟨Z557,(R Z4877 u103 103),Z557,Z557⟩,⟨(R u60 Z1432 60),(R Z6487 u24 24),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2412 109),Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z970 84),Z5235,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2759 u62 62)⟩,⟨⟨Z283,Z4381,Z283,Z283⟩,⟨Z1147,(R Z5513 u103 103),Z1147,Z1147⟩,(R Z1949 u46 46),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u14 Z460 14),Z4740,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1343,Z5711,Z1343,Z1343⟩,(R Z2238 u108 108),Z3455⟩,⟨⟨Z593,Z4952,Z593,Z593⟩,⟨(R u29 Z1473 29),(R Z6818 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2509 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4090 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1028 84),(R Z5260 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1753,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1753,Z1753⟩,(R u56 Z2841 56)⟩,⟨⟨Z314,Z4451,Z314,Z314⟩,⟨Z1184,Z5545,Z1184,Z1184⟩,(R Z1998 u40 40),(R u127 Z3244 127)⟩,⟨⟨Z505,Z4806,Z505,Z505⟩,⟨Z1370,(R Z5789 u103 103),Z1370,Z1370⟩,(R u60 (R u44 Z2259 44) 60),Z3500⟩,⟨⟨Z724,Z4974,Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6943 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2529 49),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5016,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u84 Z184 84),Z4218,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),Z5424,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1827 44),(R (R Z7484 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z351 u103 103),Z4534,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u84 Z1244 84),Z5603,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2136,Z3325⟩,⟨⟨Z541,Z4844,Z541,Z541⟩,⟨Z1411,(R (R Z6314 u16 16) u80 80),Z1411,Z1411⟩,(R u126 (R u109 Z2358 109) 126),Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z5215,Z928,Z928⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z255 14),Z4326,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1128,Z5458,Z1128,Z1128⟩,⟨(R Z1868 u108 108),(R Z7697 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3045⟩,⟨⟨Z402,Z4651,Z402,Z402⟩,⟨Z1318,Z5658,Z1318,Z1318⟩,Z2189,Z3393⟩,⟨⟨Z562,Z4889,Z562,Z562⟩,⟨Z1442,Z6578,Z1442,Z1442⟩,Z2435,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4031,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R Z5239 u103 103),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2777 126)⟩,⟨⟨Z292,Z4401,Z292,Z292⟩,⟨Z1167,Z5521,Z1167,Z1167⟩,Z1956,(R u126 Z3197 126)⟩,⟨⟨(R u14 Z471 14),Z4744,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1352,Z5719,Z1352,Z1352⟩,(R u44 Z2243 44),Z3462⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4957,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1481 29),(R Z6848 u40 40),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u113 Z2513 113),Z3682⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,⟨(R u84 Z1033 84),Z5268,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1762,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1762,Z1762⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z318,(R Z4482 u103 103),Z318,Z318⟩,⟨Z1193,(R Z5560 u103 103),Z1193,Z1193⟩,(R Z2002 u40 40),(R u127 Z3255 127)⟩,⟨⟨Z509,Z4814,Z509,Z509⟩,⟨Z1381,Z5802,Z1381,Z1381⟩,(R u45 Z2304 45),Z3528⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4983 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7053 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2549 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3856,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z904 u20 20),Z5024,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7271 u40 40) u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2614 113)⟩,⟨⟨Z189,Z4227,Z189,Z189⟩,⟨Z1102,(R Z5435 u103 103),Z1102,Z1102⟩,⟨Z1834,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1834,Z1834⟩,Z2992⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4568,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1267 29),Z5619,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2156,Z3335⟩,⟨⟨Z545,Z4852,Z545,Z545⟩,⟨Z1416,(R (R Z6335 u16 16) u80 80),Z1416,Z1416⟩,Z2382,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z5223,Z954,Z954⟩,⟨Z1650,(R (R Z7412 u16 16) u80 80),Z1650,Z1650⟩,(R u113 Z2720 113)⟩,⟨⟨(R u14 Z262 14),Z4349,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1135,Z5476,Z1135,Z1135⟩,⟨(R u109 Z1905 109),(R Z7758 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R Z429 u13 13),Z4656,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1329,(R Z5680 u103 103),Z1329,Z1329⟩,Z2204,Z3412⟩,⟨⟨Z567,Z4925,Z567,Z567⟩,⟨(R u84 Z1450 84),(R Z6756 u40 40),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R Z2484 u80 80) u108 108),Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1018 84),Z5248,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1723,(R (R Z7434 u16 16) u80 80),Z1723,Z1723⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z297 u78 78),Z4421,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1172 u24 24),Z5526,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1967,(R u126 Z3202 126)⟩,⟨⟨(R u14 Z478 14),Z4772,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1356,(R Z5727 u103 103),Z1356,Z1356⟩,(R u44 Z2249 44),Z3467⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4961,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2517 113),Z3688⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4102,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1037 84),Z5278,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1788,(R (R Z7459 u16 16) u80 80),Z1788,Z1788⟩,(R u49 Z2895 49)⟩,⟨⟨Z326,Z4495,Z326,Z326⟩,⟨Z1198,Z5572,Z1198,Z1198⟩,(R (R Z2079 u103 103) u120 120),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z513,Z4820,Z513,Z513⟩,⟨Z1385,Z5838,Z1385,Z1385⟩,(R u109 Z2313 109),Z3536⟩,⟨⟨(R Z771 u80 80),Z4993,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2553 113),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5003,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u84 Z175 84),Z4202,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1042,(R Z5287 u103 103),Z1042,Z1042⟩,⟨(R Z1814 u103 103),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z334,(R Z4523 u103 103),Z334,Z334⟩,⟨Z1230,Z5591,Z1230,Z1230⟩,(R u45 Z2089 45),(R u126 Z3306 126)⟩,⟨⟨Z525,Z4831,Z525,Z525⟩,⟨Z1401,(R (R Z6111 u16 16) u80 80),Z1401,Z1401⟩,(R u109 Z2319 109),Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z920 84),Z5037,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7298 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u65 Z227 65),Z4234,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1118 u24 24),Z5447,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1850,(R Z7641 u24 24),Z1850,Z1850⟩,(R u60 Z3009 60)⟩,⟨⟨Z383,(R Z4625 u103 103),Z383,Z383⟩,⟨(R u93 Z1293 93),Z5633,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2182,Z3352⟩,⟨⟨Z551,Z4870,Z551,Z551⟩,⟨Z1425,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1425,Z1425⟩,(R u45 Z2395 45),Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4020 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z967 84),Z5228,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1657 u80 80),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2744⟩,⟨⟨Z270,Z4374,Z270,Z270⟩,⟨Z1144,Z5489,Z1144,Z1144⟩,(R (R Z1945 u40 40) u46 46),(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u65 Z452 65),Z4736,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,Z5708,Z1337,Z1337⟩,Z2235,Z3451⟩,⟨⟨(R u44 Z580 44),Z4930,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2506 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),Z5253,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1749,(R (R Z7440 u16 16) u80 80),Z1749,Z1749⟩,(R u127 Z2828 127)⟩,⟨⟨Z308,Z4446,Z308,Z308⟩,⟨Z1178,Z5535,Z1178,Z1178⟩,Z1975,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z499,Z4778,Z499,Z499⟩,⟨Z1365,(R Z5763 u103 103),Z1365,Z1365⟩,(R u44 Z2255 44),Z3495⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4971 u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1493 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z7180 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49)⟩,⟨⟨Z180,Z4210,Z180,Z180⟩,⟨(R u93 Z1076 93),Z5418,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1820 44),(R (R Z7480 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z348 u103 103),Z4529,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u84 Z1238 84),(R Z5600 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u109 Z2121 109),Z3320⟩,⟨⟨Z534,(R Z4841 u103 103),Z534,Z534⟩,⟨Z1408,(R (R Z6306 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2326 109),Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z924 84),Z5210,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7351,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u84 Z2670 84)⟩,⟨⟨Z244,Z4318,Z244,Z244⟩,⟨Z1122,Z5455,Z1122,Z1122⟩,⟨Z1863,(R (R Z7663 u24 24) u40 40),Z1863,Z1863⟩,(R u127 Z3042 127)⟩,⟨⟨Z391,(R Z4630 u103 103),Z391,Z391⟩,⟨Z1309,(R Z5655 u103 103),Z1309,Z1309⟩,(R Z2186 u108 108),Z3382⟩,⟨⟨Z559,(R Z4878 u103 103),Z559,Z559⟩,⟨(R Z1434 u20 20),(R (R Z6490 u24 24) u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u127 (R u109 Z2420 109) 127),Z3616⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,⟨(R u84 Z971 84),Z5236,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u126 Z2768 126)⟩,⟨⟨Z285,(R Z4390 u103 103),Z285,Z285⟩,⟨Z1148,Z5514,Z1148,Z1148⟩,(R (R Z1950 u40 40) u46 46),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u14 Z465 14),Z4741,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1347,Z5712,Z1347,Z1347⟩,(R Z2239 u108 108),Z3456⟩,⟨⟨Z594,Z4953,Z594,Z594⟩,⟨(R u29 Z1474 29),(R Z6831 u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2510 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4091 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1029 84),Z5261,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1755,(R (R Z7444 u16 16) u80 80),Z1755,Z1755⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z315,Z4452,Z315,Z315⟩,⟨Z1186,Z5546,Z1186,Z1186⟩,(R Z1999 u40 40),(R u127 Z3245 127)⟩,⟨⟨(R Z506 u78 78),Z4807,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1374,(R Z5790 u103 103),Z1374,Z1374⟩,(R u60 (R u44 Z2261 44) 60),Z3505⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4979,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1500,(R (R Z6944 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2530 49),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z5021 u103 103),Z883,Z883⟩,⟨(R u93 Z1580 93),Z7211,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2604 113)⟩,⟨⟨Z185,(R Z4222 u103 103),Z185,Z185⟩,⟨Z1091,Z5425,Z1091,Z1091⟩,⟨Z1828,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1828,Z1828⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z352 u103 103),Z4535,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1251 u120 120),(R Z5609 u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2145,Z3327⟩,⟨⟨Z542,Z4849,Z542,Z542⟩,⟨Z1412,(R (R Z6315 u16 16) u80 80),Z1412,Z1412⟩,(R u109 Z2360 109),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5216,Z934,Z934⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7409 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z256 14),Z4330,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1131,Z5459,Z1131,Z1131⟩,⟨(R Z1870 u108 108),Z7735,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z404 u80 80),Z4652,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,Z5667,Z1321,Z1321⟩,(R u44 Z2197 44),Z3395⟩,⟨⟨Z563,Z4922,Z563,Z563⟩,⟨(R u84 Z1444 84),Z6655,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z5240,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z294 u78 78),Z4402,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1169 u24 24),Z5523,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1960,(R u126 Z3198 126)⟩,⟨⟨(R u14 Z472 14),Z4745,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1353,Z5720,Z1353,Z1353⟩,(R u60 (R u44 Z2245 44) 60),Z3463⟩,⟨⟨(R Z615 u108 108),(R Z4958 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6850,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2514 113),Z3683⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,⟨(R u84 Z1034 84),(R Z5269 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1763,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1763,Z1763⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z319,Z4491,Z319,Z319⟩,⟨Z1195,(R Z5561 u103 103),Z1195,Z1195⟩,Z2069,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z510 u78 78),Z4815,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1382,(R Z5817 u103 103),Z1382,Z1382⟩,(R u45 Z2306 45),Z3531⟩,⟨⟨(R Z750 u13 13),Z4985,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2550 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3857,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z905 u20 20),(R Z5029 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z7283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u1 Z195 1),Z4228,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨(R u44 Z1838 44),(R Z7637 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4571,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1281 93),Z5620,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2161 u46 46),Z3337⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨(R u60 Z1417 60),(R (R Z6338 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2383 45),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u20 20),Z5224,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z7414 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2726 113)⟩,⟨⟨Z263,Z4350,Z263,Z263⟩,⟨Z1137,(R Z5481 u103 103),Z1137,Z1137⟩,⟨(R u109 Z1906 109),(R (R Z7775 u40 40) u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z434 65),Z4673,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z5681 u103 103),Z1330,Z1330⟩,Z2209,Z3413⟩,⟨⟨Z568,Z4926,Z568,Z568⟩,⟨Z1451,(R Z6771 u40 40),Z1451,Z1451⟩,(R Z2485 u80 80),Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),Z5249,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1729,(R (R Z7435 u16 16) u80 80),Z1729,Z1729⟩,Z2787⟩,⟨⟨(R Z299 u78 78),Z4426,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1173 u24 24),Z5527,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1969,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z483,Z4773,Z483,Z483⟩,⟨Z1357,Z5732,Z1357,Z1357⟩,(R u60 (R u44 Z2250 44) 60),Z3488⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4966,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2518 113),Z3708⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4103,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1038 84),Z5279,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1789,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1789,Z1789⟩,Z2916⟩,⟨⟨Z328,Z4496,Z328,Z328⟩,⟨Z1199,Z5587,Z1199,Z1199⟩,(R (R Z2080 u103 103) u120 120),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z518,Z4821,Z518,Z518⟩,⟨Z1389,(R (R Z5970 u16 16) u80 80),Z1389,Z1389⟩,(R u109 Z2314 109),Z3538⟩,⟨⟨(R Z772 u80 80),(R Z4994 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2554 113),Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27059 ok27059)
