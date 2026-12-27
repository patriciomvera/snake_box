import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200834072) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 81372987424776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 8707755023276515573828) (lf 1564861) (lf 1564861)) (lf 6778560549)) (node (node (lf 79791760533807327459983364) (lf 9664004112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 130851279847436) (lf 57727112224777) (lf 57727112224777)) (lf 98531217821732469624815622) (lf 7315726385)) (node (node (lf 87420906365063) (lf 954848888546983964) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 101166210285606) (lf 131404458746023) (lf 131404458746023)) (lf 61028197523471) (lf 3522827)) (node (node (lf 47830836387863) (lf 810742495222071340) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 8560172045895129923620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 95668450885678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 129751499767816) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 129756868477016) (lf 12684992669) (lf 12684992669)) (lf 16040927463)) (node (node (lf 1006739467) (lf 954842291477528592) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 82473304375316) (lf 11745452171) (lf 11745452171)) (lf 57730333745221) (lf 134706416615636)) (node (node (lf 79724190736521) (lf 954849988058611742) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622097) (lf 107764488110136) (lf 35737416622097) (lf 35737416622097)) (lf 48933972369429) (lf 3391773)) (node (node (lf 118208171532435) (lf 11677581358) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 127554489745446) (lf 105015777091751) (lf 105015777091751)) (lf 119311307448473) (lf 3539279))) (node (node (node (lf 10000375941) (lf 117653516173379) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 7231916385199915925512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 9076897090125446414440) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 128108541542600)) (node (node (lf 42333143932933) (lf 963853888912687128) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 129752305074196) (lf 130304007577765) (lf 130304007577765)) (lf 128107668906121) (lf 7986913337)) (node (node (lf 945853788350218387) (lf 109961766567966) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11879694480) (lf 118760544075846) (lf 11879694480) (lf 11879694480)) (lf 121510599237781) (lf 3309863)) (node (node (lf 31337759301641) (lf 7896107283534492270646) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 129754184122416) (lf 1515577) (lf 1515577)) (lf 1810637) (lf 3490139))) (node (node (node (lf 11208302727) (lf 702640709391581200) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 108860778528776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681115941660810297348) (lf 130307497500845)) (node (node (lf 112710479093893) (lf 100065759117336) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169894) (lf 7969822184643240591382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12249052438445024641036) (lf 3162371)) (node (node (lf 117108525703317) (lf 100059853537320) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 135255500439656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 65426915254295) (lf 3522871)) (node (node (lf 101715094446217) (lf 116561655005256) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 127555697705016) (lf 4362543145) (lf 4362543145)) (lf 1925351) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954852741669879836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 120958896808084) (lf 7231799291609604079624) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564843) (lf 135253084520516) (lf 1564843) (lf 1564843)) (lf 15638241445)) (node (node (lf 110510650499207) (lf 94567664025616) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 82472901722126) (lf 57728185999369) (lf 57728185999369)) (lf 1035945575462789314) (lf 202317522337840)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 129753513033766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12322920488879339913230) (lf 3440913)) (node (node (lf 47832447049751) (lf 109962706092076) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 9076843009546522525732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5973401673) (lf 3457353))) (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 6493992579054663139336) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 129757942218856) (lf 4362592303) (lf 4362592303)) (lf 16040911047)) (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 107762072190996) (lf 1417261) (lf 1417261)) (lf 12101532535098123534404) (lf 2023543)) (node (node (lf 79724123619464) (lf 94568603549726) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941055115281) (lf 127555697705016) (lf 26941055115281) (lf 26941055115281)) (lf 64327403610133) (lf 3359007)) (node (node (lf 118209782210711) (lf 7379517383576880857140) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 9003056034351061729318) (lf 135802102669479) (lf 135802102669479)) (lf 761939) (lf 3490133))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8560081958509419560968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187618913452080) (lf 16040960235)) (node (node (lf 95117487743115) (lf 7379472332187444281368) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884133) (lf 108861718052886) (lf 130304812884133) (lf 130304812884133)) (lf 1044953874296258696) (lf 7852597337)) (node (node (lf 46731190542357) (lf 116558836432926) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 135253218738246) (lf 3557187603) (lf 3557187603)) (lf 134705007206597) (lf 3457325)) (node (node (lf 48929945329673) (lf 12214452278) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558569) (lf 8560262124484747264048) (lf 35737953558569) (lf 35737953558569)) (lf 14832738461) (lf 3162467))) (node (node (node (lf 13355835527) (lf 711647908646338576) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 127552476479496) (lf 57727112241189) (lf 57727112241189)) (lf 117111478853765) (lf 130307833036972)) (node (node (lf 7526974222789667537028) (lf 900803493592891416) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524510375) (lf 129752439291926) (lf 97318524510375) (lf 97318524510375)) (lf 130305886871749) (lf 3252619)) (node (node (lf 99516339626117) (lf 116553870213160) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 135255903092846) (lf 99517816152213) (lf 99517816152213)) (lf 103367511432038939215151126) (lf 3408193)) (node (node (lf 828746454143238280) (lf 116561923440716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717040857240) (lf 135252279214136) (lf 101717040857240) (lf 101717040857240)) (lf 1990891) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 10603487262) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470870) (lf 90169080578056) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362575925) (lf 127556637229126) (lf 4362575925) (lf 4362575925)) (lf 16443547845)) (node (node (lf 110511187370117) (lf 98965710602256) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 8560027918612425900046) (lf 1400875) (lf 1400875)) (lf 1035945575395639430) (lf 16443662547)) (node (node (lf 783713206245908614) (lf 112160655638556) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450033) (lf 107763951239216) (lf 1450033) (lf 1450033)) (lf 16309199059) (lf 3195157)) (node (node (lf 118207768879251) (lf 117659287601196) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 8560081975002093977638) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5973385241) (lf 3440973))) (node (node (node (lf 4630618117) (lf 12214362166) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 9002749773083725561864) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 130857722298476) (lf 4228243487) (lf 4228243487)) (lf 15503777959)) (node (node (lf 13624500363) (lf 711652309242986520) (lf 13624500363) (lf 13624500363)) (node (lf 90673421238059478307651596) (lf 129752305074196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 128106595147973) (lf 135805995245751)) (node (node (lf 96766755176584) (lf 98966650126366) (lf 96766755176584) (lf 96766755176584)) (node (lf 3288702993) (lf 135252279214136) (lf 3288702993) (lf 3288702993)) (lf 102762974708232082422267924) (lf 3522847)) (node (node (lf 7896026205551489900690) (lf 109963242962996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 107763951239216) (lf 105015642742935) (lf 105015642742935)) (lf 1810635) (lf 3424599))) (node (node (node (lf 1543577607) (lf 684626310882066448) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7969822176946659196936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 680003) (lf 16040943787)) (node (node (lf 112711552835723) (lf 95667712540696) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 130851950936086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5302214667) (lf 1693418338862825528)) (node (node (lf 86321931657363) (lf 963864884028997672) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 1949806) (lf 16308936883) (lf 16308936883)) (lf 8117540287063797563540) (lf 3375413)) (node (node (lf 10330573028832560988168) (lf 13422362688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 7305793459875714990136) (lf 3825655833) (lf 3825655833)) (lf 1810649) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 7526983229984559317008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 9003056017858387312648) (lf 31338833174537) (lf 31338833174537)) (lf 8412670172896167502018) (lf 7449927727)) (node (node (lf 7527046286980976582788) (lf 10201186328) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 107763145932836) (lf 97318524477583) (lf 97318524477583)) (lf 121509793800333) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 112155421147176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 8560036937906308562980) (lf 103916265447573) (lf 103916265447573)) (lf 119311441649815) (lf 3522881)) (node (node (lf 972878684850667656) (lf 117661971955796) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416614552) (lf 9076770962947600744504) (lf 12416614552) (lf 12416614552)) (lf 8929278100447367282850) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 1335336) (lf 1597575) (lf 1597575)) (node (lf 10671538318) (lf 107761266884616) (lf 10671538318) (lf 10671538318)) (node (lf 4094074909) (lf 9002983994349209714758) (lf 4094074909) (lf 4094074909)) (lf 7047274535)) (node (node (lf 900799099506311300) (lf 954842291477413904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7181033515) (lf 101164599672846) (lf 7181033515) (lf 7181033515)) (lf 40136939708425) (lf 1108019665060905138)) (node (node (lf 1224988445433233416) (lf 783713199668396062) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3288719405) (lf 127555160834096) (lf 3288719405) (lf 3288719405)) (lf 16309182611) (lf 3408153)) (node (node (lf 100615582834823) (lf 11677466670) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 8560118003799113007142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564384969) (lf 3408207))) (node (node (node (lf 9463472261) (lf 13422362691) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 7969741112153366380552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 9076843038133824847960) (lf 12819226783) (lf 12819226783)) (lf 860233)) (node (node (lf 42333143932939) (lf 810731499300388888) (lf 42333143932939) (lf 42333143932939)) (node (lf 95119232770189) (lf 7969822183543728963604) (lf 95119232770189) (lf 95119232770189)) (lf 128106595147913) (lf 135805189939383)) (node (node (lf 12013707411) (lf 954849988058808350) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 127556503011396) (lf 4362477585) (lf 4362477585)) (lf 119311307530389) (lf 3309861)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 7969885249331675054128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 3359067))) (node (node (node (lf 2617434119) (lf 684626313432203280) (lf 2617434119) (lf 2617434119)) (node (lf 819750800901554310) (lf 7969876220142187741192) (lf 819750800901554310) (lf 819750800901554310)) (lf 1728707) (lf 7315742765)) (node (node (lf 95118293082253) (lf 7896017195049270280216) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8560036930209727168534) (lf 1433647) (lf 1433647)) (lf 1053954476615417994) (lf 2023663)) (node (node (lf 117108525670547) (lf 819754091852234792) (lf 117108525670547) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 129756868477016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9003002018649834291348) (lf 3359031)) (node (node (lf 119307280507029) (lf 14227767360) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638497305) (lf 7969885253729721565240) (lf 31339638497305) (lf 31339638497305)) (lf 1925349) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 810727101253877776) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 108861046964236) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172895966150788) (lf 131407344877742)) (node (node (lf 43433863553039) (lf 7526983236581629083676) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 127554355527716) (lf 131403519221903) (lf 131403519221903)) (lf 990904631520952460) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 14227767336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 8707655926492527198244) (lf 134702591025301) (lf 134702591025301)) (lf 972895731106496662) (lf 3227973)) (node (node (lf 1279072873654419468) (lf 8559928836122088685576) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516147) (lf 9076897063737167347768) (lf 516147) (lf 516147)) (lf 7047258149) (lf 734172511369134104))))) (node (node (node (node (node (lf 90119) (lf 10939990040) (lf 90119) (lf 90119)) (node (lf 121506572181645) (lf 7969660047360073564168) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 118760409858116) (lf 1548467) (lf 1548467)) (lf 15906709733)) (node (node (lf 79791760605864921497911300) (lf 6420241635954756255760) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 101164465455116) (lf 31339370061833) (lf 31339370061833)) (lf 127008023060679) (lf 202317522370664)) (node (node (lf 96216999387271) (lf 10469310492) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 1359910) (lf 131403384938639) (lf 131403384938639)) (lf 12322920488879339946054) (lf 3244301)) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 8560262117887677497380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 48934106603593) (lf 3293511))) (node (node (node (lf 1089541) (lf 11678277678) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 134149546344456) (lf 319523) (lf 319523)) (node (lf 103915929829532) (lf 130856380121176) (lf 103915929829532) (lf 103915929829532)) (lf 16577798375)) (node (node (lf 2885787659) (lf 9664315408) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 7969669061156398088212) (lf 15772016811) (lf 15772016811)) (lf 48933166948361) (lf 134706416615604)) (node (node (lf 97316511015053) (lf 963857187447570462) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477615) (lf 108863999754296) (lf 4362477615) (lf 4362477615)) (lf 64327135158341) (lf 3440925)) (node (node (lf 118209782145171) (lf 116559910174766) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 135251071254566) (lf 105015777091735) (lf 105015777091735)) (lf 14564270233) (lf 3375445))) (node (node (node (lf 11074117765) (lf 1335374) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 7305703361494888349704) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1441187619047702584) (lf 15638249700)) (node (node (lf 42334217805837) (lf 10200875032) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 134150351650836) (lf 103915728511117) (lf 103915728511117)) (lf 1044953874296258756) (lf 7986815065)) (node (node (lf 1220629) (lf 7822338308443889827870) (lf 1220629) (lf 1220629)) (node (lf 11879678096) (lf 127556637229126) (lf 11879678096) (lf 11879678096)) (lf 134704738771141) (lf 3326247)) (node (node (lf 48929945346057) (lf 109963377180726) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558581) (lf 130853695766576) (lf 35737953558581) (lf 35737953558581)) (lf 1810589) (lf 3539291))) (node (node (node (lf 13355786375) (lf 6715317483540607893520) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 7969885227341442498568) (lf 26940786663461) (lf 26940786663461)) (lf 117111747322053) (lf 130307833233612)) (node (node (lf 112711552835717) (lf 900803493190172696) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957880799342247591950) (lf 9002839852772854530070) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12249124496039062568972) (lf 3187075)) (node (node (lf 99516071190661) (lf 12214255656) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 130857722298476) (lf 101716973740197) (lf 101716973740197)) (lf 65426780905495) (lf 3359035)) (node (node (lf 119307280490633) (lf 117661166649416) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 129754720993336) (lf 4362543129) (lf 4362543129)) (lf 1990887) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (node (lf 120958896808076) (lf 82472499068936) (lf 120958896808076) (lf 120958896808076)) (node (lf 1466539) (lf 8560262135479863541828) (lf 1466539) (lf 1466539)) (lf 16443613413)) (node (node (lf 110511187370119) (lf 783705504295010320) (lf 110511187370119) (lf 110511187370119)) (node (lf 89464347826477860678582308) (lf 1163278) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 963880284776317062) (lf 202317388120112)) (node (node (lf 711647915559436422) (lf 100066027552796) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715651726) (lf 130853024677926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1728595) (lf 3457297)) (node (node (lf 84023517438318590189256710) (lf 112161729380396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 6789194543922755797030) (lf 1499191) (lf 1499191)) (lf 5973401625) (lf 3539273))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 6789140484234552836104) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 130857453863016) (lf 4362592287) (lf 4362592287)) (lf 16040911015)) (node (node (lf 13624254603) (lf 711652306692849688) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 1212436) (lf 59926672416805) (lf 59926672416805)) (lf 12101532535098123534344) (lf 7986667575)) (node (node (lf 792713258540826760) (lf 783713200876404766) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288703017) (lf 129754720993336) (lf 3288703017) (lf 3288703017)) (lf 64327135043605) (lf 3408159)) (node (node (lf 118209782145159) (lf 100067638165556) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 9076843010646034153510) (lf 135802102669463) (lf 135802102669463)) (lf 761931) (lf 3539285))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 7231952413996934955016) (lf 30239724216359) (lf 30239724216359)) (lf 565315) (lf 15906726091)) (node (node (lf 112709673787531) (lf 94568200896536) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 1228822) (lf 130303739076749) (lf 130303739076749)) (lf 1044953874296242312) (lf 7852597305)) (node (node (lf 46732801155093) (lf 117658348077086) (lf 46732801155093) (lf 46732801155093)) (node (lf 7717953587) (lf 1769560) (lf 7717953587) (lf 7717953587)) (lf 121510330671253) (lf 3359023)) (node (node (lf 48932092846101) (lf 116560447045686) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 8707836077074692112432) (lf 35737953558553) (lf 35737953558553)) (lf 6376054863) (lf 3342691))) (node (node (node (lf 11208417415) (lf 6346391609265000529936) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 8560262102494514708488) (lf 31339370061863) (lf 31339370061863)) (lf 125908377247941) (lf 130307430383788)) (node (node (lf 7527046280383705464964) (lf 7896107267041817853976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 91270471270436) (lf 97318524510351) (lf 97318524510351)) (lf 112713566560397) (lf 3318163)) (node (node (lf 117108525670533) (lf 117653516058664) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 6494001601647080685604) (lf 134702322573477) (lf 134702322573477)) (lf 119311441748167) (lf 3440961)) (node (node (lf 972861642219094152) (lf 117661435084876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416630964) (lf 8560262128882793775160) (lf 12416630964) (lf 12416630964)) (lf 1925283) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (node (lf 1288081174635470862) (lf 91268592222216) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362575917) (lf 134153707094086) (lf 4362575917) (lf 4362575917)) (lf 16443547813)) (node (node (lf 110511187435657) (lf 819734301314039824) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 8560036925811680657422) (lf 3154485291) (lf 3154485291)) (lf 1646665) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 10469621788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365801) (lf 108863462883376) (lf 26941189365801) (lf 26941189365801)) (lf 14295916691) (lf 3211543)) (node (node (lf 87421443301511) (lf 98967723868206) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 9002803832771928522790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973286937) (lf 3457357))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 6494001586253917896712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 8707908156658962727000) (lf 12819292335) (lf 12819292335)) (lf 1908841)) (node (node (lf 909820592747806859) (lf 86871619387416) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318390292645) (lf 134150351650836) (lf 97318390292645) (lf 97318390292645)) (lf 110514274869385) (lf 16577781975)) (node (node (lf 1204243) (lf 819741997895434270) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 108864805060676) (lf 35737416572945) (lf 35737416572945)) (lf 102762974726248130400518164) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 112162266251316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 7969876242132420296752) (lf 135801968320663) (lf 135801968320663)) (lf 1728715) (lf 3473751))) (node (node (node (lf 2617319431) (lf 6420151563962208682000) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 8560117987306438590472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1614019) (lf 15772246187)) (node (node (lf 86321394720901) (lf 6715425574329711493144) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 134150485868566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15772262603) (lf 1693418338862694456)) (node (node (lf 99516071190675) (lf 11543085096) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 1998964) (lf 12282388627) (lf 12282388627)) (lf 9003002018649834406036) (lf 3391797)) (node (node (lf 10330573028832560971784) (lf 13690830912) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 107764488110136) (lf 35737953542185) (lf 35737953542185)) (lf 1802456) (lf 3441009))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 9076842994153359736840) (lf 57728185999399) (lf 57728185999399)) (lf 7822338331541218279556) (lf 7449731119)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 108862657576996) (lf 131403519221927) (lf 131403519221927)) (lf 130305886822541) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 13690830888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859493557) (lf 9002758795676143108132) (lf 134702859493557) (lf 134702859493557)) (lf 135804250415255) (lf 3547567)) (node (node (lf 972878684850651272) (lf 76974940848136) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 9003056044246666379320) (lf 516157) (lf 516157)) (lf 1876069) (lf 9663963152)))) (node (node (node (node (lf 1204363) (lf 548904) (lf 1204363) (lf 1204363)) (node (lf 12751986838) (lf 1114120) (lf 12751986838) (lf 12751986838)) (node (lf 4094009373) (lf 8707908146763358076998) (lf 4094009373) (lf 4094009373)) (lf 7986798663)) (node (node (lf 900803497552822404) (lf 9664200720) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468587) (lf 118756785979406) (lf 11745468587) (lf 11745468587)) (lf 57730333745223) (lf 2007157)) (node (node (lf 1225005488064806924) (lf 819741997224230942) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 35737416622121) (lf 129754184122416) (lf 35737416622121) (lf 35737416622121)) (lf 8929188018558074372242) (lf 3424537)) (node (node (lf 118207768879239) (lf 109962840309806) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 9076626837863919976486) (lf 101717107957927) (lf 101717107957927)) (lf 14564384921) (lf 3440975))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 8560036922513145774088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 8781713147352444665944) (lf 1564847) (lf 1564847)) (lf 860201)) (node (node (lf 24740957921293) (lf 819738698689347608) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 8560117993903508357140) (lf 130303739125925) (lf 130303739125925)) (lf 128107668906181) (lf 1112522164304265398)) (node (node (lf 14161191059) (lf 963857187447767070) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526737) (lf 129755526299716) (lf 97318524526737) (lf 97318524526737)) (lf 134704470319301) (lf 3326245)) (node (node (lf 13745439023113) (lf 900819985864589366) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 8560181059691454447664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3391835))) (node (node (node (lf 4765048839) (lf 7895891089861657165840) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 8560172030501967134728) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1613893) (lf 7315497005)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 96767089967126) (lf 61026184060967) (lf 61026184060967)) (lf 1679437) (lf 2023615)) (node (node (lf 117110136283283) (lf 98960341893160) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 134154915053656) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 3424567)) (node (node (lf 101715094462601) (lf 14362001472) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639465) (lf 8560181064089500958776) (lf 3825639465) (lf 3825639465)) (lf 1990885) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 819734300642836496) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 1146892) (lf 57727649128485) (lf 57727649128485)) (lf 1630279) (lf 7449976937)) (node (node (lf 43433863667727) (lf 86871887822876) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 130852890460196) (lf 96218744414351) (lf 96218744414351)) (lf 1062970472097464460) (lf 3211529)) (node (node (lf 7822230220957885309060) (lf 14362001448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 9002803831672416895012) (lf 134702859460757) (lf 134702859460757)) (lf 1108004270019068054) (lf 3293509)) (node (node (lf 1279072875734867988) (lf 5534689829625983565832) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516139) (lf 108864805060676) (lf 516139) (lf 516139)) (lf 7852630117) (lf 810737553325326360))))) (node (node (node (node (node (lf 286727) (lf 10201096216) (lf 286727) (lf 286727)) (node (lf 103364630315148) (lf 82472499068936) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548459) (lf 127556503011396) (lf 1548459) (lf 1548459)) (lf 16443580645)) (node (node (lf 79791760605869319544422404) (lf 774698305040252944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 118756651761676) (lf 57728186064937) (lf 57728186064937)) (lf 118210990497927) (lf 1657385143260479536)) (node (node (lf 96217938927759) (lf 94568469331996) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 118758396592166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12322920480632667160590) (lf 3375377)) (node (node (lf 30238650327059) (lf 100067101294636) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 8707908128071660404772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401685) (lf 3342663))) (node (node (node (lf 872488965) (lf 11677491246) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 135249057988616) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 134154915053656) (lf 1564735) (lf 1564735)) (lf 15638257863)) (node (node (lf 9814001136676590682123) (lf 116557896908816) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 15771984011) (lf 96766955749396) (lf 15771984011) (lf 15771984011)) (lf 57729259970569) (lf 134706416484532)) (node (node (lf 97316511015049) (lf 10603528222) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719377) (lf 1507384) (lf 3288719377) (lf 3288719377)) (lf 64327403610181) (lf 3473693)) (node (node (lf 100615985488007) (lf 117659421818926) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 8560262118987189125158) (lf 135802505339063) (lf 135802505339063)) (lf 977398781112287384) (lf 3391829))) (node (node (node (lf 13221601413) (lf 639043) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 96766150443016) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1441187619047702576) (lf 15638249672)) (node (node (lf 81000834017446539126980612) (lf 6420241640352802766872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 96767089967126) (lf 130304812916909) (lf 130304812916909)) (lf 972888033719779464) (lf 7986815033)) (node (node (lf 15944596496403) (lf 112160789856286) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 129755660517446) (lf 1466419) (lf 1466419)) (lf 119311307415701) (lf 3457321)) (node (node (lf 48932092846103) (lf 918834384776822838) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 134152230699056) (lf 31339772813337) (lf 31339772813337)) (lf 14832804045) (lf 3318163))) (node (node (node (lf 10134610055) (lf 702640711941718032) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 8707754990291166740488) (lf 31338833174565) (lf 31338833174565)) (lf 125907840344261) (lf 130307833233580)) (node (node (lf 112711552966797) (lf 963853888912883736) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 9076626829067826954262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12249124504285601153036) (lf 3195139)) (node (node (lf 117108257235077) (lf 112155286831144) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 134156257230956) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215151174) (lf 3350935)) (node (node (lf 119309428007061) (lf 954875276826361932) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 130854232637496) (lf 3825541145) (lf 3825541145)) (lf 1892547) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 10469531676) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 7969669054559328321544) (lf 1302559) (lf 1302559)) (node (lf 104466222563498) (lf 8707836088069808390212) (lf 104466222563498) (lf 104466222563498)) (lf 15906676933)) (node (node (lf 84122371432581) (lf 7379481334988652527632) (lf 84122371432581) (lf 84122371432581)) (node (lf 89464347826477860678582280) (lf 118756785979406) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1035937878814244998) (lf 7986913395)) (node (node (lf 783705509597364358) (lf 10469507100) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 134151559610406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5839167571) (lf 3490065)) (node (node (lf 87421443301523) (lf 11543363628) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 7231916401692590342182) (lf 65424767508519) (lf 65424767508519)) (lf 5973385289) (lf 3375437))) (node (node (node (lf 1409392645) (lf 100066497396790) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 7969732104954111623176) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 134155988795496) (lf 4228309039) (lf 4228309039)) (lf 16577781959)) (node (node (lf 11476787339) (lf 6420178589958019465240) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 118757188632596) (lf 59926403915789) (lf 59926403915789)) (lf 12101532535098123517960) (lf 16577880279)) (node (node (lf 96766755192972) (lf 7527055295275178770462) (lf 96766755192972) (lf 96766755192972)) (node (lf 35737416605713) (lf 130854232637496) (lf 35737416605713) (lf 35737416605713)) (lf 102762089264516544363790356) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 900818886352961588) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 101166881374256) (lf 100617327796375) (lf 100617327796375)) (lf 1558297154291384394) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 7305739390291907379208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 581699) (lf 15906726059)) (node (node (lf 95118293049483) (lf 783709902341521432) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 118757322850326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1663051) (lf 7852466233)) (node (node (lf 46732801187861) (lf 783720896249823272) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 1900648) (lf 12282405043) (lf 12282405043)) (lf 134704470204565) (lf 3457327)) (node (node (lf 48932092846089) (lf 117659958689846) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 8781623053369664536624) (lf 4362543159) (lf 4362543159)) (lf 6376054815) (lf 3342701))) (node (node (node (lf 13355901063) (lf 6420178585559972954128) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 8707836055084459556872) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289221) (lf 1957999)) (node (node (lf 7527046286980976582794) (lf 109961363914776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403519221931) (lf 96768029491236) (lf 131403519221931) (lf 131403519221931)) (lf 130305886871693) (lf 3350935)) (node (node (lf 117110136348821) (lf 524328) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 6789149506826970382372) (lf 134702322573461) (lf 134702322573461)) (lf 119311441748119) (lf 3473729)) (node (node (lf 972878684850667668) (lf 14227767374) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717040857240) (lf 8707836081472738623544) (lf 101717040857240) (lf 101717040857240)) (lf 1990851) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 96766150443016) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 8560262136579375169606) (lf 4362575901) (lf 4362575901)) (lf 15369543845)) (node (node (lf 684626317392527492) (lf 100065222246416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251147) (lf 7969786151448175050766) (lf 3020251147) (lf 3020251147)) (lf 48933166964805) (lf 16577880275)) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 1441840) (lf 35737416622125) (lf 35737416622125)) (lf 16309215443) (lf 3293463)) (node (node (lf 100615985504407) (lf 7379517380278345973806) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 9076590809066900946982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564384981) (lf 3539277))) (node (node (node (lf 4630683653) (lf 548928) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 6789149491433807593480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292319) (lf 8781695132953935151192) (lf 12819292319) (lf 12819292319)) (lf 860263)) (node (node (lf 1155085) (lf 774702701744554008) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 96766955749396) (lf 97318390292621) (lf 97318390292621)) (lf 128107668906183) (lf 16577781943)) (node (node (lf 1543675923) (lf 7379517371482252951582) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 1605700) (lf 4362477609) (lf 4362477609)) (lf 119311307530437) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 12080234548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 8560172052492199690288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14765670602) (lf 3490135))) (node (node (node (lf 4764803079) (lf 6715299469142098378768) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 7305793433487435923464) (lf 100617059360903) (lf 100617059360903)) (lf 1630403) (lf 1071986469458493610)) (node (node (lf 95117487743109) (lf 810731500105793560) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 135249997512726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 13758980235) (lf 1693418338057388088)) (node (node (lf 117108257235091) (lf 95661806960680) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 2015350) (lf 16308953267) (lf 16308953267)) (lf 9002984002601856041108) (lf 3424565)) (node (node (lf 84122774184073) (lf 116553870327872) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 8560172056890246201400) (lf 35737953542169) (lf 35737953542169)) (lf 106994141370981130044981282) (lf 3457393))) (node (node (node (lf 13745036271623) (lf 774698303698042896) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 81373255860236) (lf 57727112241161) (lf 57727112241161)) (lf 8412634141899923931268) (lf 16040943791)) (node (node (lf 25840603766799) (lf 117657945423896) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155279) (lf 1343524) (lf 105015240155279) (lf 105015240155279)) (lf 130306960629901) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 116553870327848) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 6789194542823244169252) (lf 101716973625493) (lf 101716973625493)) (lf 135804116066455) (lf 3178821)) (node (node (lf 1286173) (lf 6051171642093026263048) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 9076843020541638803512) (lf 499763) (lf 499763)) (lf 7315726437) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 12751986830) (lf 118756383326216) (lf 12751986830) (lf 12751986830)) (node (lf 12685058221) (lf 8781695123058330501190) (lf 12685058221) (lf 12685058221)) (lf 7986798631)) (node (node (lf 900803498022609030) (lf 109960827043856) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234443) (lf 82473304375316) (lf 11611234443) (lf 11611234443)) (lf 48933166964745) (lf 7852433461)) (node (node (lf 1225005488064806920) (lf 86865713889310) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 26941189333009) (lf 134152230699056) (lf 26941189333009) (lf 26941189333009)) (lf 1744981) (lf 3490073)) (node (node (lf 118209782161559) (lf 7822338317239982850094) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8560172046994641551398) (lf 101717107957911) (lf 101717107957911)) (lf 14564368585) (lf 3457359))) (node (node (node (lf 11074084997) (lf 13691543628) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 9002758780282980319240) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564831) (lf 9003074076237361938520) (lf 1564831) (lf 1564831)) (lf 7047028777)) (node (node (lf 42333143965709) (lf 83567179005976) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 8781478922788425629716) (lf 103915728511141) (lf 103915728511141)) (lf 119310502109321) (lf 7986913385)) (node (node (lf 12013723795) (lf 10603724830) (lf 12013723795) (lf 12013723795)) (node (lf 11879694508) (lf 134153572876356) (lf 11879694508) (lf 11879694508)) (lf 117112149942421) (lf 3162407)) (node (node (lf 31337759301653) (lf 963870381587300406) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 118759067680816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241755165) (lf 3440987))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 8707745983091911983112) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412161093) (lf 13429720636300764741676)) (node (node (lf 112711552868493) (lf 819738699360550936) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 7305739397988488773654) (lf 61026049810471) (lf 61026049810471)) (lf 59928551661581) (lf 1958079)) (node (node (lf 86321931657349) (lf 954862082686615592) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 129757942218856) (lf 64324987297813) (lf 64324987297813)) (lf 65426915254343) (lf 3473719)) (node (node (lf 119307280507017) (lf 112163608428616) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639449) (lf 9076689898154307928120) (lf 3825639449) (lf 3825639449)) (lf 1876163) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 79169132494864) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 127552744914956) (lf 31338833158153) (lf 31338833158153)) (lf 47834058006599) (lf 7449976881)) (node (node (lf 87420906365067) (lf 810733698323644444) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 134151425392676) (lf 131403384971431) (lf 131403384971431)) (lf 1062970472097415308) (lf 3293449)) (node (node (lf 1237015) (lf 783720897457799212) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8560118002699601379364) (lf 134702322458773) (lf 134702322458773)) (lf 1108004270018969750) (lf 3342661)) (node (node (lf 1279072875734867980) (lf 81372987424776) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 417835) (lf 7969885260326791331908) (lf 417835) (lf 417835)) (lf 7852564549) (lf 83568118751256))))) (node (node (node (node (node (lf 548871) (lf 810737553593761820) (lf 548871) (lf 548871)) (node (lf 120956816359564) (lf 6789077433839769534472) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564851) (lf 134153572876356) (lf 1564851) (lf 1564851)) (lf 15638241477)) (node (node (lf 84122371432583) (lf 7379472327789397770256) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 127552744914956) (lf 57727649128457) (lf 57727649128457)) (lf 127007083520135) (lf 202317522370608)) (node (node (lf 96217938911371) (lf 95667980976156) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 127554489745446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12322920488879339945998) (lf 3408145)) (node (node (lf 30238650327047) (lf 11543248940) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857884217955877012) (lf 9003056033251550101540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48934106603545) (lf 3424585))) (node (node (node (lf 1409359877) (lf 954862087988478004) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 6125057697579801018376) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 135254426697816) (lf 4362592311) (lf 4362592311)) (lf 15638257831)) (node (node (lf 9597722763) (lf 117657408552976) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 101165002326036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 57730333745161) (lf 134705476960436)) (node (node (lf 97316510998665) (lf 7527046288075924013086) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605737) (lf 118759604551736) (lf 35737416605737) (lf 35737416605737)) (lf 48933972254741) (lf 3522845)) (node (node (lf 118208171532423) (lf 819754092523339828) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 8707908129171172032550) (lf 101717107859607) (lf 101717107859607)) (lf 778333) (lf 3424597))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 7969786148149640167432) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1441187619047669808) (lf 15638233288)) (node (node (lf 86321394720907) (lf 774702703086764056) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915460010125) (lf 101165136543766) (lf 103915460010125) (lf 103915460010125)) (lf 1044945627757707400) (lf 7986683961)) (node (node (lf 29139004497941) (lf 10603839518) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 134153707094086) (lf 3691421747) (lf 3691421747)) (lf 134704738771093) (lf 3391789)) (node (node (lf 31337759285257) (lf 112162400469046) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 135251742343216) (lf 3825655861) (lf 3825655861)) (lf 14832803997) (lf 3514795))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 118756383326216) (lf 22542605918217) (lf 22542605918217)) (lf 112713432342661) (lf 1067481769849749676)) (node (node (lf 6346382602072256233604) (lf 10201071640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 107762206408726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12249124504285601103884) (lf 3219847)) (node (node (lf 117110136316053) (lf 5235015720) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025331) (lf 135255768875116) (lf 134702591025331) (lf 134702591025331)) (lf 103366625961301253300994070) (lf 3375425)) (node (node (lf 119309428007049) (lf 13690847308) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 134152767569976) (lf 101717107974297) (lf 101717107974297)) (lf 1892515) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 819744752982736926) (lf 1204357) (lf 1204357)) (node (lf 1288063580368977934) (lf 8559964864919107715080) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548349) (lf 118760544075846) (lf 1548349) (lf 1548349)) (lf 15906676901)) (node (node (lf 110510650499205) (lf 95667175669776) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826477860678565896) (lf 6125057700878335901710) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8486466154191170060422) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 109961632350236) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959233624260750) (lf 101166881374256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430150867) (lf 3522833)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 96768163708966) (lf 65424633159703) (lf 65424633159703)) (lf 48933972287513) (lf 3391821))) (node (node (node (lf 2483134469) (lf 12215148598) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 8560027915313891016712) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 135255500439656) (lf 4228309023) (lf 4228309023)) (lf 16577781927)) (node (node (lf 13624270987) (lf 7379409281792660979736) (lf 13624270987) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 127553281785876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 119310502125765) (lf 16577880247)) (node (node (lf 96766755192968) (lf 95668115193886) (lf 96766755192968) (lf 96766755192968)) (node (lf 4362477613) (lf 134152767569976) (lf 4362477613) (lf 4362477613)) (lf 102762974726248130400632852) (lf 3473695)) (node (node (lf 7895918115861830975622) (lf 12080119860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 8560118009296671146032) (lf 135801968418983) (lf 135801968418983)) (lf 1810643) (lf 3408215))) (node (node (node (lf 1006706695) (lf 5829855753602429288464) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 101164197019656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 614467) (lf 16040943819)) (node (node (lf 112710479093899) (lf 783709903281045528) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488486564) (lf 127553416003606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5302231115) (lf 7047159865)) (node (node (lf 83418980840614172431630340) (lf 94562295316520) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1933420) (lf 12148170899) (lf 12148170899)) (lf 9003002018649834406084) (lf 3522863)) (node (node (lf 10330573028832560988180) (lf 963880277192015936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 9003074054247129382960) (lf 3825655849) (lf 3825655849)) (lf 6375989279) (lf 3375473))) (node (node (node (lf 13356032135) (lf 711647910256951312) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 8707908112678497615880) (lf 57727649128487) (lf 57727649128487)) (lf 125907840311429) (lf 7449960495)) (node (node (lf 7527046286980775231620) (lf 112160387203096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015240155303) (lf 101166076067876) (lf 105015240155303) (lf 105015240155303)) (lf 130306960629957) (lf 3449251)) (node (node (lf 117110136283269) (lf 13422362664) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447589) (lf 7969741127546529169444) (lf 103916265447589) (lf 103916265447589)) (lf 135804250415303) (lf 3506497)) (node (node (lf 7969822186296669536392) (lf 14362001486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416630936) (lf 9002983986652628320312) (lf 12416630936) (lf 12416630936)) (lf 1990819) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 10939269160) (lf 1335431) (lf 1335431)) (node (lf 104464276177038) (lf 101164197019656) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094074925) (lf 8707836089169320017990) (lf 4094074925) (lf 4094074925)) (lf 9003074085041038983332)) (node (node (lf 7379382255801213173892) (lf 79170072215568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468875) (lf 9002803819577788989454) (lf 3154468875) (lf 3154468875)) (lf 57729259987013) (lf 16577880243)) (node (node (lf 26939175837705) (lf 117658213859356) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 118759067680816) (lf 26941189365777) (lf 26941189365777)) (lf 14430134419) (lf 3375385)) (node (node (lf 118208171548823) (lf 100067235512366) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 101166210285606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 119311441764553) (lf 3359055))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 91268592222216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 9003056061838852423768) (lf 1564855) (lf 1564855)) (lf 860261)) (node (node (lf 24740152582155) (lf 783709901133512728) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304007577771) (lf 101165002326036) (lf 130304007577771) (lf 130304007577771)) (lf 119310502125705) (lf 16577650871)) (node (node (lf 10134659219) (lf 100066161770526) (lf 10134659219) (lf 10134659219)) (node (lf 3288670225) (lf 118760409858116) (lf 3288670225) (lf 3288670225)) (lf 134704738771155) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 116560312827956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 108863462883376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810525) (lf 3539287))) (node (node (node (lf 1543626759) (lf 684626312492679184) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 107761266884616) (lf 127005875364007) (lf 127005875364007)) (lf 1663171) (lf 1941613)) (node (node (lf 112709673787525) (lf 7379508360984463310872) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 8560027923010472411158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15772246155) (lf 1693417238545760312)) (node (node (lf 99516339626131) (lf 918829986595848232) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308920467) (lf 127557845188696) (lf 16308920467) (lf 16308920467)) (lf 9003002017000365523092) (lf 3522869)) (node (node (lf 101715094462613) (lf 639040) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 108863999754296) (lf 4362543157) (lf 4362543157)) (lf 1892581) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 783705503087001616) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 101164465455116) (lf 31339370061861) (lf 31339370061861)) (lf 8412670170696942895236) (lf 16040911023)) (node (node (lf 43432789811215) (lf 6346391615862070296604) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458762415) (lf 118758262374436) (lf 131404458762415) (lf 131404458762415)) (lf 1062970472097464516) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 639016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 8560081973902582349860) (lf 134702591025317) (lf 134702591025317)) (lf 1108004270019068102) (lf 3195205)) (node (node (lf 1279055281468375052) (lf 6124958618387998687240) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 499755) (lf 9003074058645175894072) (lf 499755) (lf 499755)) (lf 7047258181) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (node (lf 104464276177038) (lf 127552476479496) (lf 104464276177038) (lf 104464276177038)) (node (lf 12685058205) (lf 127557845188696) (lf 12685058205) (lf 12685058205)) (lf 6912794663)) (node (node (lf 900803498022609028) (lf 112159850332176) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15772000427) (lf 6789077440436839301140) (lf 15772000427) (lf 15772000427)) (lf 57729259986953) (lf 134705544077493)) (node (node (lf 1225005488064790536) (lf 918821190502776862) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 3288719401) (lf 135251742343216) (lf 3288719401) (lf 3288719401)) (lf 48933972369477) (lf 3375389)) (node (node (lf 100615985488019) (lf 112161863598126) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 118758396592166) (lf 135802102669491) (lf 135802102669491)) (lf 14564368537) (lf 3490127))) (node (node (node (lf 13221568645) (lf 13690830915) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 6789194527430081380360) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 9076897081329353392216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047028777)) (node (node (lf 42334217707533) (lf 83568118530072) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390243469) (lf 9002839851673342902292) (lf 97318390243469) (lf 97318390243469)) (lf 128106595131529) (lf 7986913369)) (node (node (lf 14161207443) (lf 7896107270340352737310) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 1622086) (lf 97318457409680) (lf 97318457409680)) (lf 134705007239381) (lf 3211559)) (node (node (lf 48929945346069) (lf 12214337590) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 127555160834096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810645) (lf 3473755))) (node (node (node (lf 10134560903) (lf 5829873768000938803216) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 9076680864566774104072) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 97926681079912863791333380) (lf 130307900154029)) (node (node (lf 95118293049477) (lf 7379517368183718068248) (lf 95118293049477) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 101165136543766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 12249124504285601153092) (lf 16510730430)) (node (node (lf 99516339658901) (lf 12080021544) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 134155988795496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 48934106488855) (lf 3506487)) (node (node (lf 119309428007063) (lf 13422411848) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 118759604551736) (lf 35737953443865) (lf 35737953443865)) (lf 1876131) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 954842291477217296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 129751768203276) (lf 57728185999397) (lf 57728185999397)) (lf 98531217785703672605851654) (lf 7449944113)) (node (node (lf 96216999387275) (lf 85766202261532) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 96768163708966) (lf 131403384971407) (lf 131403384971407)) (lf 61028197556295) (lf 3326217)) (node (node (lf 30238650343447) (lf 95669054717996) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 8707691955289546227748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108003719927611542) (lf 3162439)) (node (node (lf 10478164998020038557708) (lf 6789068426640514777096) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1414164371881738282) (lf 8560181070686570725444) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7852564517) (lf 954852741401444376))))))
set_option maxRecDepth 524288 in
private def p23480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a744ec4b1f85260b9253ec53d0b69273e34786110d4523ae200821c91c7184446fc74b0ba5216e1d2839f0819098621a843904c11fb621983b48fc704dc0d747d397c22f9433d8be28c8f1f4c3238c2c8fa71f4c6528c248fa71b3c3648be68f4f04dc0bb477f814e03aa3bdcbc1178619ec5df4763990e16d23adc62f04c11d2e22985bf0b8211e239ec7e50eb51cd6115829d004111fe226847e8e671ccc36586c917e11cce5fc86cf187d1c0e1a6840c8ddf1b0435f8bea8dd701240b946e9845218ac2f84693827e15b428d469191221a74452453f81061cd429dc7ed0df514de04184f58efe1fac37c43ff802a006c08542358fca1e9a112c453097a00fc23b414596aa028e35e8b528003182c331853b000100be25d8640805b188432140018c16198c33280e509b61a6c32b866d0d221b6436e84f5005e0b1416082b7193e10341a286930d421a8c29f854706b60d9c1a68c830be219dc310831105522d342ce85950b0218ec31c863707fe00b429b8001046900b61e883e3137500061128a7715de2c84553802d014608ec2258001028a002439987eb0dc10ffe2ce85950b3e237c37488eb0d560f345984235846a273c4dd86ab07a22cc211ac3e3082a1d2c22383ff0ece1fc43b1402f8c16198c27a86650552136c017829b057619e42f186210c561a8c1ad8237169a2bd431c82348dd3167447146e388521102341c4290885186620a84428bdb1bbc3f14537921e18e436b87e30dde1f4c341445f8896117a11ac2210bf208d439c86eb0ef62cd453d844b0062117a1b5c7eb0efd08de11b836b160e098c57c436b84f609bc575423795da2c641348afe805f13d436e86d90d22182c33186650552136c1b582cd0a6e107408a8131025a1a8c353805d0bc617b42ca859d091e329c33c82d90606216c53d823715da2bfc134802e846f2bd413d802f9606186411185f9005e08dc39987370dc61ba439e8703049e289600180c490b729f45a18b19160e2be459c8b6104c6088c30e805b005e180411b8c63049d2146110823686d7182c164840d0d260dac3514537859a107435186a70a8e167c2ce8ca707e2027429b8b2510b60a0c67c8a7d155e045c0e3885090b72c7c3628b188a6f285c50f86c5144913d6348860b0cc613b427a85b519f614dc350485590b621540c4884e99fb188432046918db2182c33186910bc6190c5aa8b4d0d862d2a348c60b0d4217142e9453b8c1613a427785b50d2214ec3504cfb8d2216d267cc6c50d962d543478b5281e304dc0b940ed81da00340784195886a065267bc5c508c613e267ac42f02fe0842273c43101f6084a271c4e30b56139a679c56902f7001c396417582ea003c0bd409f844e00f43098377048d027604f800b01391b9e02484728dcb002437386e499e3193c26c449180da124238dc7e50e35124622a85750c5a1242677c43b0dbd33b6303847099d708a41d3825e8a9314ec2a485b499d308a4313825c99cf18143214ce586aa1032671c5c509f533861a683b699bf01240bb4c2f985e2f7c5f086c317d130be66f8c1f0d8e30ba66fc6cf0d8a309a66ec01b035d336e28785b499b3183427784788e231fb43884cd78c2a012c23a4cd58f8a1dea669c7ed0e691cee09c840c8ddb1bb439d4cd185de0ba4206448b88aa122a667c455091933363148631060d331622a8cc49997006c0db4cc98de21cba663c2610c5618bc36f4cc58c621232661c62f04bd33061148260997f04f40d64c4f8b86313a65ec421189105660b58159004105960aa8165004131262e38c48997717142a84cb98c5a32de22a8490996b11543188490996708a431882608fbb1f7438147978fe21e5a658c68f0d411d5e2e084f88deb1bd43ab47b58fda1dda3d6c63104bd1e763f887ac8de31bc43ce47478fde1d1a3afc7c70f69001e37787b0800b1ed43e3875e8003001c00280010c02117c11c8caf8ef61f1439c40e58b9203923aac7550fca1c8a446c33906462232656c63b04622dda655c6490cc932a614d8306994f181435185e30c8132963658b268c8f2ca43668b568c8b19142eb86468fab1bc43ea4ca388160c3a650c0e10415327e115822d0819327614d82d299371b0435f8b26993313542da4c978c761a2264ac6bf0d7a2d5a649c1eb06ca07c2648c7690885323e2138c68991b1da4390c7ef0e411c363b7811b0de71bcc3864c8b88262622644c1090439321e09f821a990b1da43a9c7ef0ea5320e22b84590b6932061a3835e98ff1614286852e98fb14342b44c7b81c608f416a4c798672111263bc59116b131d61a68c6e98e710544874c7181ee3162637c29b083a1032636c143039d221e1978339110d235e1f183d711ad31ae20f815f041126561058207083e05da3a5c429084e265237bc7670dee1d2c3ac82e507fa0e52634c3470729319e0b381f2832b065410d4c658c2211da631c73302231fac39e410f821e004c08847718dea1dc23a7c6f50e9d1f2637187c90ba91d363eb874c98c31fc43a54c5f826e008262ec50f0aa5316e02e810a98b30ce42158c57888a31561098c538ece1ca63f8872898a3107416740e581ca313e210820a989b02ec0fe8c4b82361c843f787069893058410444498bd2178410d8197032a1aea223c44907e6111a623c3230ce61a22622c4d309ed310e1e58427088d) (q (ReplayFast.packedGroup 6 0x341a6e1c043026124fe295893e9a9b019c6a64d418bc635026e0c615009609126dac6151b6936fe3a084930dfa020a6d8c0471b6136f6304802c9b2318540258d909b7701142394db98c2a012c23c44578156115a328c651054d36de1bb82469b6b012c23b4db389ca1e4c3dd4db18c1236be1ba82469b5b180422f4dab8c12190a6d4c4d30ca9369e1d183ee9b4b18c412e4da3856610326d0c6091a2d13d627a8080858f0dbc1634d9f807a02623dec2350f79367630982469b37037427e4d99832205026cbc05f03b6026a6c9c03d00c2364a6cac60904890b1e16382409b27189c3048d919a2609741238c750489363e30a82469b1b00f41204d8b80c2025269fc0631a7d362602e80949b0f057c20f85c904113306181862b1981343609b8d0d0fc5353618187c68a8315046a64d85869a0dfa6c1c62f04b9360615185f08a9b153423c4d7f8bc2198a6bec37307e135ee3288d7981520a9a6bbc6211a3935d6301802c9ae710dc2064d71873a06ca6b7c629196d35b621e821c9383170427b415b82b6050249fc5fd08c124d649a893f02fe270249ac183030224d26b5c401077d35a601f860708e9349e030809a9a030d3c0a04cc786a605023ebc7d716fa2db41378b749943172410347cb80c21f2a647c7310b593226031848a989b135405947838f0633c23f8c0c700411fbe21a821c8fd7170c20f820a8fcb170c10347d78fae2ddc1358b708faf09cc1428b6a8f970bcc3e3c62b04b9123e318848e8f8b182c69347c388363132000c64900011f061148cc68d1f114c34747bf889a3402377c6bd0ddd08ee2e48ca08443088411d4233844208ca11cc22104711ea61e18c8e84a7088c129424d84460932240c44d0901093e111824e8ee710e464440a58ee602923b0c7730ec11cc63b987308e4f1dcc393470f8ee61c3a380c7c70e011e7e3e387a88ecb1f1c3cf471d8f8e1c7237fc7650dfd1c563e287148f271f5c3c947898fae1e223a2c7d70e891c2e3eb870a8f0f1f943c346e18fde1b823c7c7ef0f1d1ee63f887b88eb31fc43ac40098fd600222eac7cb0ba916b63e185ac8f7b1ef42d647bb8f7e16b23dcc7b90b591c063e085ac8dc31eec2d640a58e020292004c6e10011359e2f486649acb18a42444d2b8b86174a68ac595194d33c602d8d148d271274695438988aa0e22130c22904c1116622c869288af115c67844e78b9e139a373c4530dcd33662298cd899db114c67642a784560a9a12ec22904b9096e114825a89b3115c26c4249844e0922123c227048d090e1138242848b089c122425984520962239c45308e511e62298478891f11542474359845a0d6228dc4590a350906113824088eb114c23a447188a611c21d9c06b0765352e3168d4a99d701ac675464d84561932659c06f1965335e2298cd69ac7102c20483b69ac306340104d0d81fa00821b6c36d08190b5e09b8d0c85a30b4420282d69abf018c65b4d5d80c6356e3148cce9a1718346854d59868231bc1a14c75886631d212fc06104bd1d0e3b287429aaf135427d43bd807e12f41de4cc3812a003408643b384520ecc6614d5587520fba335c5c90cd5097e114825e8adf18b42b747a58fde1e92696cc8d087d32d600d817894fb01bc65a454b8a9629f2230c44b08c1094611182508c9b1934696475b80d608a41d9875a9aa7182c65847b18b5a1ec43f287bc9aa302ac2da4d4f80d232da12fc62f04bd14ee3248662810b14ec0424d4d8a7216d26a5c45500da15d4247448d88aa018c246457383be15ca6a4c1e30076026a017c607005d351e2f086429a8b10741c34d238c46348a6a1c4c10c8935062f486789a7f115431284b909191eb611487ac8ab300ec04a45558aaa16bc2ac4d3d9a3615da23bc45308ed34ee2e382069a73190c69bc5d90cf134d620583049a47348c35d4d338c46339a698c4050609342e22980451a610dc61b883f08ae715cc1d581b0874b0de41f8436586e20d94206439f873e0e9416147839a161e0a698c4f308e934be27884eb0b6934b617582b7015a0a9a695c0550c3534a631286429a4f16743504ca58c4a12c46524d2589761912691c5db0c85348630186429a3f10ec206425f8752097a68ec6490cf1346e31186429a13342433147778c06345a395c7210e5514ee29d87769a33088c30e838f04a1345e31386429a2b088c30f825099d7189c6754d138452097a30dc44d0c3615742404d11887a086a00cc00b003218442a1847685870b0c15a840c9a1f1ed43c04d0d86f205da685c7c50e8115b62b685b49a1317a43504d07889617f42928460998b01bc6624d058a1e15ea347c68f0c2217c2681c6110a860892632c45318c9340630d856309011bf63e286fc877b077402f809a87770eec20383bc99ff1a841a886a499f3002c0d7448988aa12221c4c06909190e161c484030709329e2df85d28f5b01bc3d6456f8ade1222652c6070c81321e4d78c3f8822104c4c141b5836a2a9c0e48b26836b071c0e68aac836306d400a81b097f32fe461f8af904fa2ca261fc28105122bba5fcca1f142e09fc5084beb844e010c1204bc387ca0f8446a4b6196c22ab459381bd15992d865b08aa7038a2a725b0c1cb037e2b1a353c5bf0b3a174a352c6a70bb61a92335c01b019e2652334c66b0bb219a227ec5c109f91d263eb87489663) (ReplayFast.packedGroup 6 0x10ac7674f2d8c721a2a795c76d087d3ca61168ef69e4f13745e9429f853e10326b0c6f30239064e0c98d609e4b017404c4f23887a03cc10e4c578b9a315a1c9c18d1bfd0b761fe82dd07253c061a78c6e821304247804ebf81ea10c475f4f218e921c920afc15f1e3f08740538ede9e3b1d943b74f1b80d6097278cc21d015a3b7a78bc6a107053c560ab816900413c4e35083849e23173c67a4f0f98a6083a786cc8d08893c2e21583e31cf23a6a784c4d51dbd1f063e08067043934de2eb8d369e0f103414f86789e0b11946af4d81881610146c04f03881610141c04f01820e008277fc15300413bf610d876303653bee1a886989df31f543b6471d8e3a1dba77bc34f00413bd621d821c9d8b1ad476246f38de61dba153c4d309aa0a9a779c2a1061d3bc602284ca9b03327c6c0840c9ddf010c6ca4eed883e3bae105820900821dfa774cc8d088d1a7e1a8840c8c2f1a7c30b4ee78bb6175c35d4ee59d560e1a771c40d193e0a7c2f842cf883a0b3a770ce7919e93b7e10d821d00ca043276ecc53087d368e20e83631b453b6e02284789db3006c0d94ed798c608e26afc4cb1abe130a76ac06104b10b861fe82e09da705f41ca4ed1815a0a9a767c0f70b9e084a167c2cf1d9b0d8c2064ecb887a1b7a764c6770be13b1e1b182d49d8b1abc2f84ea58b8e3a92761c66d0d113b0605f811a9b530a7c6d44ebf8b9a084a75ec42b04253aee3368cee9d731dc42224eb7886a1032714c17d1c5105b620f816c9d6b0624759c5cd04213ac62d984f69d5f0a6c6284ead88c61552755c40b05a93a861b482d49ce30b4416a829b068138ee1728c610ecd37ce20f8208829f3a846f940338066053a29bc49d0a6d19ae006866a9bcb10dc71d4dd3883237926b8c13d1ae136b620d8e70927f00dc6d6424f80b6093a01ac035127d214e02f885297df10846e9416d8b8e05b2163c043058d15be22a856e8e671ccc35e86c50d862fba2a6c6110a9935a625f8d68891f01bc2474e718b7a39c2754c5bd1a5a39c2753c5bd088632347384ea58412082c05381589d47104c196843e9caf16ec72b44ef8b7a13ba704c4211c113a8606c815e9d3f0f8c2234cf399e6084274ec3c9088d2166109885902393a6e2e6818104211f0e19887c29d33133c2dc85ac9bc310746f083808a9701242a58e189d2f172410544ef817a07f21ccc4e909de16d21cbc39907f20e5a130c2610435053e294835d029d1536024854c9d2b00dc30084609d27017c09b81d5036534263058d089d23002c6674e8f80ca044a746c14b04713a2e2fb845e8597010c1654e898c0635d4743cd1b0dbd3a1608981289d071adc1df4e818c56347273fc1d501290b2e30782cb048938d601e82c11c6936de3098db68a7f180401b853f10a134a63048d289cfb002c0894e7b80ce044a73ccc53088536960378da49cef040c33c47bf8c461b7a333c6031a8e199a349c60f0cc90c36023830c8a6f015429b86928dd3192437444f589ea1efa73ac23d059939ce21584429ce3030c0fe4e6f8c1a182c2a74e6d8e7a1daa735c64f0b6939a62e380af0b69399e0d081a70041399628785970aa10c361be830c9cc70ca403b811e9cc310d40d4821a9cbf132c2628625196d065e0cb82188f671bc43d94e5d832e086a72dc435034a085a72cc5b30af5395e20d80bb03f939566028a6909323042729c50d0b0e14ba186c61304910c261868409061105860b08d3a82bf107c0af4e2586563892728c50d0f7138ee35b8e3a93530f5c1e689a89ac7358c1834e4f8c120922726c413065e1102725c6a919dd31ae2e18c6a9c93036c1034e478b36174a722c69d13c1390e317825a9c83019c12c4e3f852603ec1724e3d9a96123c1db4e3b833a0ee271cc6f50dad38de31d896e882f105c11883db06c1057e0af82049c6b183c1224e3381f61d3e172874f0a0d32b61958cac8d2b1a5428d4e318d2e3712717c06b04b1090e30782429c5b11041fc835e89cb133c2724e2b8a1a16142b446f58dea1fa2714c6ab0729389e12a87ec8fbf1f7c36a4e258c761a2a6f9c42101b208140a8815d1ba616c404380210e6a37cc09280b29c4717042e94e1f81aa387a710c29b067610ec1854df787a637da70fc0c9004138761a683829c370cd431d8bae9c33183423b4e178eb2385635587a89c271bd43d54e11887631ba707c5b309f5383606e81309c1718ec36a4e098b86313c1048041019a05440104e078e7a1cb2702c61108e9380e315825a9c03170c1044a97821e2a5a6fac4211be937fe28981409bfb099c5c84dfb8e4e1eaa6fcc7710fd137de19a84409beb170c6e94df381b2081416982cd02ba183c1234df18c760cdc3454def8a1e15e26f6c24b072537ae26785069b9f176c6e74de980ba044a082c4390209379e31684889bcb051c0fd4de3870e378620582ce82db05b41044ddf83060e523c9c79309c137760a681fe820b041410e4ddb8c4e096a3a7c74f0f411e4e3c987249bb318b42464dd78c26090a6eac4d90b69374e06c820a9ba30b3414f86629b9f17a433145478a8e1a92120c047048137362e1820a9b9701b42454dc982362166385872e90a707543f1484f90b2214c07d884e840701040bc82030b69317e0328c5e849f187c1274dc7886e086a6e2c13906b133060338cc09a0f01a46ad4085810a))) (q (ReplayFast.packedGroup 6 0x2e3a811c6050c120e02810cc531f311e7e3cf876e92fb012c4be501f8bda1b5280ec41b064e3aa280dce6107dd045e08b8b149ed33da480d826f050a28d280dcf69147609ac529475b8c5e1d6c130501999ae0e1247bc0bd11ed405e06b802082b70d3c0ad4d99869e366280ac42b0889352e765843d1a96086a793c385070610741224ee3883a3b8a5f1cf2717c53bfe0208efea027303c60f849f14cd404621b86de9bc710746f14f7f8c1a11c276dc60d1db53d6e2038401070d3cfe01d83869def40441f083cd12353b960b1804c9d9b105420989049b3f10041bf4d7380c6367a47cc0bf017623e262ac42b18a92e961b78ecc97070d346b94b7183d60dd40f84b6f91760f3445e4a3994722dc45b7826905023dfa5b8ca39051209cc7bf4b6f945609d45b64a3994722dbc132827d1efd2dbe5cc826714a528e65be8b7104e228ba516cb83145a09a41408a38945b28b413a8b6e97072e0c5358267174925f620e804500923b9208bca7b022e286a4a6c40b080a0e1a495c92b17162e441448a32925724ac5248273147d24ae13a8271175d24663948f3e910b0d3c0a981409107104c40e431391060c4a194cc9f1dee1032189c329110a0c4c4a7432992fa2554194888a91072534441486f8bc6175c350486d844e08b47ad486990d224ac1908333123121a6436886f063621a2495c92b063a247274bc0db1d2d3d6e2f785df1eb5404648e83cf12650c4e189831710f93e4e1ef83cb10f53c5e7c98f1691074044441832710ed25361968321066625326b0cd61088d3b660098ed8a0230c5418d8874910b0c741898884a01f00540058178991b36b46468f98848737041218beb09f91c5e0e787170e321d64390839507ea2daa3aac69d0ea90ebe1d78cd0a01b321c62c500b8b8e082a804c065035d401e06f815d040940161d583ec93e727cc54281c914e93f1e2138fc69f3b00347ce5003801a002c0854e07807a025234bc69706b137b62178e069bbb10642dd8ddc85c3092c1e782e11bd93ffe2e4815d1ffd40060be87ec997f01ac65f4a7794ee2fac577429588220d7a05bc295016e0ac27ffc0e1040d290e5238a490936290a7fec14b1ca53fee1ea8ee91ba53f1e1e18fc68eab10643aa4ff98c722d323aac7551f893fde2d381fa8ce319c431a86889feb1aac2c286d29fe7006c00a810c8f9b1d0c3e64ff1886632a27f7c5190d313fb623e8bd69fd7006c00780e89fd3006c0744fe7864a046a7f2c3211e7b105479e4755829a1d527f1c03901d13f861a983b88e1b1c342234fdf8b7a13927a0c4371e813f760a6869d06bd3f6e33985069fb30f5c21f4f85886a3e127d6c40b1f593e567ca87229faf0f5c2214fd585f20cfa7e9c4271d45194620682ff85fe1942173c60f05cd3f460218fcf8c12091a7e6c281175d0b9e01e824685c70b9c1fd82e29f97181432185e30d453f267d985b319ed3f1e3d48e6d087d3f1620c85bb029a07ea7e1c42708853ad62178eb49c87175c3514e039c86380c36f4d8f8096363a703c1890b9a0e5470382108eab1d541af4f71801e005404a4d9d808636727a5cf7116513b26021804106fd19d633a8ec881d73eec7a580ea9f83104c1584fbf801605ca7dec383008e0e027ddc013001603aa0b7c46d02de32ea7d7cfaf007a0dfa49fc493127d3ee62f186429f6f182430283848d7717a42f086ba9f6b165c2878fb388c632ea3b0c7610fd13eb636c8fac9f631f543424faf86fe3e4c1224fad85fa0eda7d5c50f0b2e1714231854e9f53180c3218fa78bc219927d2c1a5033e00827d1c04100860e127d0c30b060a3e7e3158d1299b7171466d4a11943e284c1348a109f3b002c0864651815a19426efc6ab1bbd3e6e28b85b49f33104c2224f978e5a3e5638d81ce9f270dfc30983829f2319a458d4eb7869a3ada679c5cd0b0e33ca7c7c03b02e53c8679082b09f1b01940d64f8b87ca01dc0e94f89991a3a7a7c3c3e503a13e160d4821e9f071aac2868585031215a27c0c27f17213dfe51a8a2704fe28ea7becf651b060ee27a7cf4f1ef7285c580827516513de62c881d28f7f18843df4f7381f2046a6fec339088d2dde646844296d716ec7b94a2994522ddc6fe8a48945328a413a828116d53dde36885290da93dd62dd84151ee705240fd4f7184d22c027b7c05d00c20c127b6c1991c4d3d8e20e83631ec528a6514826914653dae0a48e529ed30a0c143826d173133ce2868cf29ecf125c5304f65869a0ed27b1c2bb08193d8610d806504393d7e04a8f5d007608127aec03901293d6e35083809d0f00b47434f5988160b327abc6030c0a3b927aac62f00ce09727a9c51b0b693d467a8827d04e22baa7a8ca1304ca28427a7cf4f04e609c450f4f4f960e0a245094f4d869e1032661c05d19851f6e02f81b2823b0474344870f8e1e1f6a6f0c23f1bc13d2e00781b29e9301846c14bcd80c2344a5e5cbcd179219ec5e54f47887231ba63ec58718f93d160be821a87230b7c1fe83909e870bcc1db4f418d6e1b7a79fc767088d3aae20e8eab06fd19de33b8cee9b933b3c07b8dc89e7b3c342774ed3868a3b4a625c43b0cee0c1c3178eca8f8310f43e0466f817a312a14cc2990cde0b9279dc0f518b13ce620482d49e6f10542774f358cda1aa47654f33808a15420afc43d02bd3cc60ef821a9e5f) (q (ReplayFast.packedGroup 6 0x20a434e8846956f18946a74aa195422fb435f8bf695431b043638c3c94b741744444a5994b2282e5058adf038e2a8252cca591402070455b4a59837a06ec527430b86161ba41824a5597fa29648318a5b14a942f62f890970c42130a074c013001603a2634c189078e1aac2178c689cf339e41084e27869a389a85dc5bf08c61d5c2ce85b30aa142b6009800b215942e60b38c5ca16f16f405e90348fb31f6427750b58b9611f428450b38872429a858c17d041d42be18a86e2a15b064c0808218a1571814658445381fa114a74dc21d1ec23a92729c6b30d5a17c211ace53046a3a6a854c59107c63e5238ec1d30e3a110a853c21d08a6086a852c42b1f2f3e5c1084a6394c607ea851c41507c641be5bb8b6a99e716ec0a6906e8e5b06046794235846a1cb2164c2bb05921032850c0910116008284fc0a70082114a84ec21d0802082a84dc3f1161d4266034848aa12f192431485f098bf10f43b140ab8c9602ac26c445388a6317a823c453208d410622990409e2b114c78a4ee388a63b8a794c4531e510ca622983289dff114c77f4fa588a63e920c9c453032519d622986748213114c0844d8188a63602762c4531d893a962298ea48dd3114c3744e0988a63822733c4531ccd0596229816482b3114c0ac4e1f88a6387a0a7c453029d34362298d0c8e6b114c39a45f188a617c2010c45300413cae214874d1e5542562a28cdea12700fc2394d839b060ee412c4dd99bb215e2848c6a5139e1542847c9b30cb6260a846c03b00be04dc0d98d1502ed422e3018664a113189c5e64e459c8a26c2843c13b0ec61004104507b8b8634ac2b6821aa0570f5483d454f8a1e16542a741f9829207e280bc40b080a0dfa67cc4530196405a3f8c45301a61fc24aecac7142e06ec55348b992ba22f41eb88b892bb0f741f1895a91fb257447e4a85801e33e21cec1f3073a07aa26ecc21150a13746014a13a056284c50f826d160d284e143826f142542161f08333088d420e2b18b409bef10446fb4f81882a36725d7c3390d152d8e20883d508852d1604d813095f7158c5894af3828607ea3ebc7d715e609dc13d826317312bce5d782651f012a065408afb055a2d8a53cca7915e60ab45a24b8f84ee2bd25bac0dd09f1144e57a8513171d28ee13c826304f628ea5b6cb6d16ea09b45154baf971609a45d750819dba2f6a83fc27b15e941f6215904899071b642bf44539906114a818cb3520622d3a63cc42b082a31e2551c1c7154541ee5ed8c531ce541e60c08acaa0ef127c52b4327864e3e622abc5c50aad41d60c18f94a0e716ec838c69d18fd41be7e28a639bf614ba525ca4b14c6294a328c3590ca141b65548aaca0d7289436f50699bf21b5a833c43b19513d4633c8eca9c9310f472e4bd18b923922525ca4b093e12945e84e7f87c22ca26f6c347078e1aac6f64b9b879e092c5cd4b018c3a094a41dc09303e51f666f587970e3d1d967a88b008bbb05f40dd821f01e60462229ce7f08a511563b287d888a7177422a8453098620ea544c0f7151141965648acc97ff10e472e4bfd97fa127425384a317fd296e24a849b14b517962e885b48bbb11544dd84930bca17743204f67894a3d9a831c49514c13bc621c821a8f2702f43c94c97863e325a641c5d1190514b639182350a5939fe2f285dd0c852d2601c8ef092bb052c0a3890091fb257447e8149117113d602884f495ab00fc63249bb93762d2a564cad5159215845a44ad58abe157456a4aa99cfe2aa42928ab29cff14a42938b3c9c0b154470285529b5f335c06e8dc093772d3424d8b3e935b26b413d8277165126b64d6827f175926b65f08277177d1ef602f8e7e8d1b14343de8e52808f011c6d745d584461a341c785d50e86094a4d4c9a913760f1c4d65061826e07640d9505f8ae2372a130c3a704c1417632d889e86d30da46e24aeb94220a0413a8aeaa0b7322c6fa8c729f2b05247ca8b6aa0b310a419184451e0f0fdc1724d9d879a3f0a1bbc3771b39289620e8c6f1e0d01fe512807ea0af036c27e505580ba025a829c2bf1ddd2c065778b0104ce285a110c037044141460828678a09f16cc2d8854ea09b018412e4fbf802a3efa825c65b12a531762df859518b93b1e20e840b1d8d1cae6e9872b1d3541261978f98a08f10e46b6821b031a0422822c3c308811f9e3af87e6a07319145a64fd788223f5a7c1c5cd1f053fbe20a9038872705541c9435786ae3fba821c02915e934360328d0c9d53106c7544e3d80da38f2820c46902b6008281ac415206937863028de0a07f03bc00d8172a07b106c0fe503b850a0a0c13b8a2ea073106c4c350378026002c077503596ee07f26ccc1531b312e3e5228267171d409e30390269db7184423c4bdb88563a6a30cc42b0c312f56009800b01cd29362798eda8cab0ecc2bb42a5854a1952525ca4b092e2932531cbd509322f6a4bec97d08e529665fe8a5914c629aa80cd0190aad40ce2038401070140c626e8a7aa05f04ec0b9451384c609e451b415b8a26056a816c07903a140ae50a8b1904ea2bfa814c4a518053a9e20d8ea69ed30afc27e4f159e2a0822495cf691255409e0228476981710540fe4bfd97fa302c24c8c1494c7125c5314bfd893e12945fe4f178c2233fa6ccc5171b31146628c8f16a04b335c23886e70c220e12138ca4504e2) (ReplayFast.packedGroup 6 0x4401042c98592091213bc0591a3108b60258db68023206400887fa845709ac13b8a268453170c7234227824a35b200fc2671609007620f8e96802f18ec5d38a6f04ce2e12008c8330022200c00f8017062200746fa8883102610ac22287670e52210c2e7842b045208b42738cf517b60844411882f109605f421d8e8281cf33d46298c42803f005c2f585e70bbe089c421801d20a204140738d6d1046199440e81230ce62a02008c0170bd6177c2f7801d18d6039c11586a30cca2fb400890cb16c900462ef80111c462f4482b801f08ed08ae2e185dc81cf039c115822701b228d200fc011003e1a9c2d181769567310c0bf8f0e94f310745c140179066007400b843b193e10841a14017867e208c419822d003a313c16180170ce6210a528c4590b6928d621082d4935b143c2ca857a8cab1eb432a47378b32174a37ec23d1e511afe35f8b5480af04d402b80088467079c693408586063a0203fc2330e6e1ce43ee86fd00fd00ae01584a3010925f6007800b036521b601e8d26908f0f5c3fc483d935a2bd241bcab903762942416c4371f5920a6208902a83f316ec0fc4821829a41ca3dec03b0f79153e2df854e84431804110481788123602055c4ed0155203e32f8da890173d8477e42e1885a0b82075ced901d5201e7bf897c8fff107c78a474f88223f1a2d5c3d11bbd0b7621682dc88a7180c6f0435586aa1a621fbc21b08a635b21c6c4290b4e16ac283874f0f420fdc75c41ad86a6063c3f640178ffe08a45858401002e007c21e84370db62da4403882f071a0e3c5968ad1035a075c70048078ffe10dc21d822916160074410882d0496205a3ffd0c50bd6179c17b86788ff316f481a475596da098c13c8a348e930f0c1a382948e5719b4725472386f20fb2342c51b1ba919be3378f36884b10542de81fa82cf18ec34240e78bd6177c0728662803b004400f801d01ce059c2ca8173084a1fe42ca8bed0bbe17bc3508ab2884b039c00e81670b2a1c8c1e0842510151c8e2ef8011003e17bc11381731e25059e39180e7003a202c11682271006059c1f187490e560dfc0a18415045208b422187670ed21ca439081fb0b4e210c3ff881319ea139c73c882f2002208a395c80b003a039c391880307c61d24114822d0802107440e872b105e1adc1db47499006177c008801f0bde1a8c0b8882918ba051c5f68abe8e57039c40183e3003a059c391880b082a179c00b8fc31d4e41bc3b5883d108e1c6c2e0850f0b6a3d9466788371bde15dc2c9817d0d52433c0e8849f17b1109621288028e47039c4018ca707820074405842582ce41bc42341678856109c40990a5105d039e00e8723108e177c2f786a1003a059c405872b07ce10941e0859b082a16ec22187690e4207ec0a180e71c464342212c4251cba203a395c3c10e46211c20a88291f8a1d5439083f919211c8e2cd8ca682cf00740b3859b0bbe17bc35185e70c86191a0b3c80b02ce107400e859b103a388c3a440e7845a089c6a2401d9096202c00e80e70e46201c42385850e55201e2cf8e228e47039c00e88290bbe17bc351884b1016004400f880302e2201c0a387230e561674756472b90522fb4423850d19e51c8e2f385df106e190431c8aae81cf0074414880b107a16f40738dd310da200a073c80b10960074414872b1026039c20083d70e3e1c8c3ac871b14f2200c40381471e8a073a53cc82907ae0654417821b084e0d1c714472b907a16f41eb841508561cac401886d0e421da4739486d9f8a211c3fac5bf0bbb167c2e940e78ffe204c6f69063105d0076425880b003a10743ff88130856173407385dd0e3e1ca45ed8eb50422200c417817d10d9177641e85bd082a17ac2ef822b044e07f405a8aea81cf007420e87ff102610ac425880b082a08ac11380e701ba0b341888819170620bc75a83c91db9039e00e841d0ffe204c215884b1016105411587f50672039c4018bdb0e521d9c5c1843f079620ba073c7ff1026212c2e6842b02ce0f041f390d31cf10076405881d0e924354401832f07c6111c3b487211eea211c42584151e16204c40385eb0bce177c00b82270cca432400e80b5196e210c53c86a708fa20da00ec80b103a0cbc22387690e423dd4423876b0e361db43858749082a40d40fb85ab0b4e007441182931ada210c07986730e9d00760a1843d0022007408287f501ce42ec41b85dd2059432619784470eda1c2c2148823020a1fd405d8e6310311d261978415107a36b40618c8d0e4a0fec3a490c90561435671185e70bbe168c41b86411ff1434e0c4882ea1a3207440c901d1079059e116822702cd3d96008801f08c63ecc827837b02e121b6114822d044e0f9c7b2840102cf0dfc0b3886ca0df105483750a5886a08a411681a91d05203e2158427101d209e2c590a4901302ec0fb46d38da637e422348079006162c42547ff887a327a3fcc8070ff21ffa403c8071012209a867c443219b37e436a4b7b84622dea865c81d2193196c41e50c784de28ba862c7fb10312e2e5b68a3f04ce2e2a3fdc5e70bbe08a41138643046d1fe63fd814d0ff12bae33182d49013051c4044a1195d62844583826715f1430e07b811aa0eb161c83a48078292052c40350a58b9a060485250c18b9e42fe2678db2a0c710dc64f4c5586862c7261ecc55088d2ff63548e2a97db)))) (q (q (ReplayFast.packedGroup 6 0x211620f8dcd0b8637cc0b488411dd603ac10c4841886a2fb4053821c907f173c33980fb09ce33246f5483b87e20eea41cc42b062a408427348358c72311a1c8c75918c2109c18d824b072120ce31688328edf28d43b74833996e1244415c06904312096296821c903f10540c485cd1cf1206e21b86af0dbd20562e780fb064630f22cbcecb0a1e165c10c480d88523f92402c673086238fa3fec14707ba320210fc68f043d1fde64287488fa310446ce479f819e03840104791a09e13e2008c43d0021085e62481610806100406980c7042d1e2e5e880db0b923ffc0a885308b8f143c2e38219213a3544347444d881202ca221c4110d3a1134221476f8a1e10f43478ecb043e165e682857f0b2e341a2d6c5170342055c6804393831e06643f84217872614b40c982168b1f14b410c4531a13a14b608080fd0041138e0808e5a895312a46b644df82b234ea254c1010edd11460be8d10872f092c1cb417b829605ea017c02f1069113e26985de889b1e7c298417b8d3a14c2017c02f089e20fa017c02f0b02388a017c02f01ca207c197817b0f161dc42268e9f100911360bd878b0ee200bc072881f065e104c6358fff10560f5c3418441104a10ac411881482f712a42c7402f89be05f4228844d1c4600bc271852d0b362054426842b0b9a05ec108402f8b1e18e42d6843d089600ba320c7bf0c81112e6b68d071a9500be225844d16822ccc5a187bf005d138e2cf859509c5137e26f83e11035137e68884df0b1e203440a84150f2239ca26fcd110b1e170407288150856207c20987d11056361c20f8df3100a3a5c0a183e309be1fda3e8c0e5103e163c688881508560f5c72687918eda1e24254476f81fa05645e844a98896113431c84a882f705ec2b347018912122c2eb800b08e916a60618db28a0b108462780cd0412037c42544e3900a2134282881489bf01e438e444f8b1e113c271842b0896113431c84df100a0f8c2c984a90f161dc48248447103e0ce46fa87f689bf163c271844f0c7210ac635882b07ae137c4248cbd103e196c1978e4d1df21a2a26fc639089611342dc858d09be12a43c387908b1f16b441c45058b9a16a40bd8bda889f16b4271880d082a136c3808839089e06e42c785951e162132227c4e309b61c0422785cf0b9a1ff42cd8840889f138c40685bd0856114422787b90edd138e40a8505089620342e187d109be16e44248833103e196c27180b5017e081c3fb843d02d60042419c421087a20ca3e8c505101a20542d688391062207c32d832f0f1e1f4479648318b86108462780cd0412037c3c9c43d1085137e225844f09be138432d80b5189e207a282c793107620c421b8415102a1fdc28281050852209241dc4270ebe105440a843d0a0b113422787f7020a0874412884501e60c8c33984451e3a1412380c83f194e1c042e788448b1f2124402858f0a591c0640685bd0e0221223b7c4150ece111419a881a8e0310542158451089e1c043dc8c8f0ede1c7c0be8e7303f63dd41e0814303da20123afc3391e7916b62d688151a321a9c082843d1ada34447b080f301fa05f46f0883b0b02168c68c88350a5a37d4228844d108a20944268805103e10a42e583e31c9a159c3af876e8a5b14b4406483b9a32041435388351bbe024c0c98e5f009220ec1e08da9104a1054226844f0d061d9c3cb8dd31089378635385991c92377e41a88491b5220142c8852c9ba719cc282452d909214b44024db79e0e1b8a6c0c5c30842313c56882089a3334646c08da99a5620326c0c7f7106a34643c98e23107d34662c0859d0b4634646c0880499e71a746794d81906a2124296c44b08a216ec0a4852d1ee934663fb85a30b3a160441a85ad102a20342e18d11109220140be83e30672111c3b5871b039e050c0a58df31055343e1a683e71bc934366fd8b6a8f27112c2278f370b7a1e4a647c451089e323a67cc5cf01ee0ce461e45ad9a1e21142d6884d0d4e161442445ad8b5a173c67c8451089e174c2d785b70af205f441a842b191f323c10845ad99f234342e985c3101a20d420a88350b9e112c228844f166a12c42d68b4d0ee21b3c7394d0f99f22d2a686c5b70ba533e62d188050b3221342c085cd0b521edc3988bdb106916a6228844d0302159a299c07707b2074a298c5310b5214ca67ac6d9061d328e15c8ba4993f042410f442d866a111a16fc42d04960c7416f4b778822051c5bb81f691ab0f341e883c711a92c865908b29092e2c8a648c1510fe1186e02d84950c36343c74a4c4380823fa40b94bed9026086a156c3310faa1d14385863b00ee398c1f28df1055a0a3a5d3cf0d03f92e1684385b496db0c1c092830e95bb15842ae8adc96d30a840594b2d804205c40bb80cd20152c2e2038ca295cb2b74572855d15c12c160908f5c95d7182c32585de87ef09ec11c401180220fda568c011213d2afe00890ac957300448504a818022425a51ac0111ca5220e00890bc9097004485948438022429a419c0111d351fc600887f0905f004467c48238022411a40ec01120811ffe00887fe9033004477f481380223e920c9c011032519d6008867482130044084480380223b123fdc0111d491a3e0088e6682cb00440b24159802205622f8c0111c3d053e008814e8bdf004470445eb802234322f3c0110d1d177e00885f08043) (q (ReplayFast.packedGroup 6 0x1e5c267850308f61ee42bb46538ca6136216dcb1516a20b6c5814aa5942a2a940dd8ac49d2b196c4654cbf8cb624a240fc65b1309194e329840c852b0f8c14a42b186620ac21c8c3c9072110be217881e96ef0f545bb42c98c1e0b222eac0590ba91ff620c87fc8bf3107474a417b8b2205ea1fbc5f907ed2fb621a8bec885b0f8421643ad875a32fa582c05d1609220e32488829cf310ac73c461d83aa42322eac61d0ba923f60dc88fc925b10a4215892c9ee7105448847b98a161ee218ac429062a3e6218bc0bf062e3dca7e3c0d501923bf2733c68f043516b620990ae840b16b410280d3018e14b43478218840b16b4102858f0d1e14b47334205883e05a41024fad884e10a44cb4e67843a1024733909c854b135c1524fa596a62d5435e8b4c8b2f06a435b8596986f1ccc61b4f89807e11e27b3cb4d20fe2c52137cb4d160609bc58a4f6588ce131a7a8c60b070d3d2e498869d12913d1626484c50c0e00b278ac6071a350a2614282891489145633f8b50812f143c78a8515012d3cd614e80b29e2b00fc01d85508a2b017c0318dee86ab14541aa4f1385a63c3c33143558d620d52138d0910aa509b607a8f1284d709b4138828304d535fe01f8eda97432bd47a5827f04ca2e82618c65f18f509ce5a68b2504e62c0a0dac1b513fa285c0e58a1c9857175c6bf4c29a0da2d6c2958b368ef71dec6158c290cfe30c2615c67d0d0230aa789c0f7134137466e882d0944f01dc51348b181ea03e44584a27945228ec8638a2684d709ac51b4f0f85a6183c1664f0d80be3d7a783c4a70942295a77fc4c3007e132263dc41d18f53ac62d78eb0900f11c430888069dc31b647704efd8d1e3442770c80f1469356e2bd85770336356a76ec46d01c613f2762c03f009207aa75cc04902f13ab66da8e1905a93a9e26484c51d4b181c23c4d1f8536347a5cbc42b1fad09b65278b9704da2eb2751c5d708f13a8632789a7815e1362469c8d311ab23544d348d391aa234a0d5c1ab03460082469c3e307ae234a74ecd4d1d05269e46e83dd134d2cc659889ae92c30f444b04e9b8b5e15ea74ac40b1d413a0e1a683be8cbf198432f85de9cab12ec27e454b89f2152c27d4bfb9caa3d9c83b8bfa993f10e464f4e819cd6203a733c5b101650cce1998e9c9c7f066c71f4b63819a2d8a731c19b0af2018c0f54e5b88123d8439a4e538872087410d81a1021138fe0c880209c771cd42064e39802a002c0bb4ab38b9e2aca714c3e31b533ba47ba4d9d88c616742624c8f8b1a321634e86d691b30f8c46c4c8181ee30f2221c3d50b22052c2214ba7882a2e9a161c353058531261a983be96c7037c0104ab3882631c2426c14b039d0ac605f865b05611d3e3398b1e8cdf1aa43618ec31d950a5634e814b0529057e3398dea80af229c6d489db114e057c48b866f132202ec02b894b08562d8a02bc8a700ae19bc4c8815f122e02ec0ca8d6d139a1bce07983cd0e19057e4ed805718d626e43378991114e0f5c22387670eda1ca4385815f0de635b441180f31ffe3b044f5415f82be276a379c94b085621320afc66f1322229c0af8c8f1295057e4d288a70cde264402b81951a2235b40af89cd02fa03cc4dc83cd1a0a3cd43a7466f93b61bcc02b829b08762acc48b88a70cde252c2158c8118f119be4538057053610ec55989170cde27ac0ca8ef51bda273407989e3079a358403d897a8cdf1d7c337842b01e63bd44a54ab38b8631ac2108c49041226e420689f102860f5c34e8345088e321414a46f393b6229c02b89a50de6245c20a8d9d129603d45598c588de736744a580f5085231ac62789b9016a10447f386f3088936766888d6d1b02245c20a84291b3a11144f5876d1bda1f544f18639188e27ba70fc6a90e9d38266d988229acf176c6b34ded8b46388a6f2c4011e3d37861e686829bbf3cd43444dd388ce13f26d9c421200d34067ff882295e718ec1ed86d68a831d9408e8f4e871b0acc15e840c823b182474340e78bc617a47a84057914e36a447a89db114e015c4a583e308563204223405793b6229c47a805701ce03cc77a40e787c634046b0405793b623d41f180571296276c4d288a701ea36ca02bc9a5114e039c4ed89ef01f219cc1c6842911ea015c1f1811d122e111c837903513c610543b489f1016a16743908af31f91039e45389db0672276c2a0894b11ea229c6e9842b13d6039c4c880bf16c737244f740e78856039c4e68c75137232045b140e79566039a6e9c94b134a03d41f18db3987a2ace2e789ee908b10ac5594541914e276c19c88f5114e276c4f588450a82245a422c8a711ea27ac4ed8d9d134a141477a8991108a03cc05f89b907aa1c326cec80d122e10a46b68d111b02264405f8f990eda1c2c6ce4da9866e25ea6cecf7313dd361e04e8a3881d706cc07581370fc935460a080208a833e2479b45058b86141202bc43d1ada3b7c78f80af0cd632842a08e22805f00bc02b45d5805e1752004c02f00111f2601787c88dcb00bc3724d4b884221223ecc5cf01ee1f6208ec0790c720472387c70f023d34ee261862d1abd190630186409a3336ec37387e491b323641e988c09a0b0c8421482931c763a8a680c07712f533261e58ee0991f10ac1968f9919031d9c394884d9d9e27ba425c63b082e0f6c71c48498b86373410480411081) (ReplayFast.packedGroup 6 0x10ec780841d1a3e107414d833b01ba032c73a82d31e1e1eb401050c58866095474150bd84ae3a0a7eec3ef0c8d032e15080ff09aa032c0594ed7a14204bc0988103105d1eb60818fdc8c5f1eb45e6862f0af9093602982671dae093285dcbcd025d40260788e1c87ff0ffc804485590e6060442a4e559caa1912463c3350656231a859cccd1a9d383e2d78e0e9e7f0a0c1438b28987700f479f4c35962a09ec5a64bcb979630d433e867f186530d661d868118691dbe28785c50b6a134c3b74e7586760a6c20e8e749b5b01b469c416f8a1e05ba456c41b1b59213e456884e95472a8c50650b187c2230a3efc08d0fbd42be56881f081f703ec07a88a2a10304c4096805d013537a60968de902613e4652d8f909fc303741684f8589923c5426245ad8ece03cc2d64f17812604c2462c32f11893b9615d82b909f91d3e35582e086330c643a74ed19ad6119c74484c69c87178c7214e9d9dce3b2a6c6c7d71b1a24aa705c3851dca150c78b4d39906635bc76542ff9ada10f476882ff08923b2a16ec6ab05b90b7e21e8d2305be3b2a18ec03b02610b861e78e0a85bf1efc69c42dd8eb2318418e83cf05c20b7416f476f88da11ac3b74dd39a823a847a94d6b820214b44178dd2835310f47c28f410d6e06a474e4d51853a3132634c42b21011d8663487611fe9338e40b830687a710ac1e94cab811a07846a84b879ade3d125b9cd1d0bae32aa547c275151d28f60c78fe0889f13f4671846b089d28c651e8a31170e09d45b94a679e0e299a5d4c4031ad529c6007800b036d28f65388269050228f2538cba904ce29c2783cf07180942b65ac8a2103922ac254ec06519ba3a3a4fecaad153a070c4fe50a794d2404c24d8a60a14b01b40d74e85801a002c7424e7d801a39f2850c08f0112008284fc1370dd539067208ed50251360e6c183b4a12f002c0b850918aba158c0e74c8f8a1a1ec47c146f58dea323a40cc1930b5e086c10c8407020214b440c8140978710b41f08bc2a0b3139c07d872f0e521d343b3867320b137fe7d781e882ab0d4c0aa8dfea11b3e6c4175073905e41ca843c0930b4207ca642c591190941fe6e084fc94c716ec1a68d850702050c34d8a629993109c6644e139042384c74a50779a82206a839c4fd09f611b4837c4d5004141b62498080904f0f8c4135055881a0bf41df4d359a6a0efa824c4071fbb102c1a8830a8a7f14fc2734ba78b7a2e9a1e9c41507a50e5e39381fe800b1aac1e781891f0600141cb4e9588323f726fdcddd1bf620821c8c3911d291f7e04380208e931aac7c185850f3a1f7a0a6c14d0e91411e07d815e8f531d643d44fc98ee23cce1eb8e4c9e3b03cc85881ea8d070f5c3414cf382a6058c01047498d3a1d22217c3cd085d233e286858519e522c636b85610da122b645888cf01ee22b2729c5bd1e391dce11e802082b3143c2ca85bf0ee63bd40838e5302b23ccc26f4f518b7231fa79ec7690f4a2082796cea11d9539462e58e509e3b030c2724ee986460c6446344318b9e10c22a9c5bf0aa53a563b3842906360f2421f4e21a00641520abc41f1be6055c3f8820a87a73f141e98d2c9ba3200c36f4c8d96aa32545ad86c316bd30166028c1f094629a2381c3f10e060fba5e1c63b20d123be26586250989203645c83db17852006191831f11791c362e5815e84270aec80b418591de239c0c284370426217419c8801116620344658e95191a02fc4548849043a107c07988db07ae1c32406cdd111a220346a588a89ba3141463a88a911b63cdc1eb8ee89003084c42e833911de10ac40088cb017e372447848018426217447788f1067220fc2e780f711a230f463a83d711b5084e4778fc9086e23bc6fa88a9082a084c45981051cc2234410e88f511e20c8c21480f30b96111478e815e842737d4454841511de41b483788f10b9e10ac22287670eda1ca43ea821301e6230c71085038c763b0a0c2c8e711de238479e8185116610f408288d1043a086c079817d1f920c8c2138df51152105422287670722230a0c2c8e711c2109c477818511963a541978c8d209222a43b3876d0b861ca43ea8eb511ea3cb439b88ec830b23bc0c2906c830f37442058f50830b239c79e8df5115210544708427100223bc47884cf0b9e0f347c087f9085e39e43b3876d018202e40c281870e521e5c3ea86e504261e040798e210cda140c823868920df0cd446150478c6a18e42404f3d91c2109c477885d06723cf44549047116610f410e821b079a03cc6c0870d017e232a823d04710b941b6468883f11e1411e4708427208e1ca476788f0a0c705f435b89aca0a3108468f50478ece0ccc461504196c6313a81fd0410e3d314e020903e8b5b318458f453f98a616b2027c04f0a7d41063ce8c7ca05b060c0c089328ff7138c3f780fd0ff6137c0ac840301a61fc44098dfe8ffb1a6c3fe502b8672228a78cc43d1e313e1e03b8f86a0430fcc277500b8566405a803c6bb1d95400620e8eb7053a10dc1a6829f047e08f440188131d963a7410c4ffd8d3a3ff27ffc2a10e053fa639d81769fcb060c35585689faf196c1978c8d882632341fd8dac9f9319a474a8b4e8e0710cc381486b90be030c4354f2181fe040c0104e338072026a1ecc8b907b22f0a218c319052610c426786731c6536b66d680c31e4123de05f88f68f73))) (q (q (ReplayFast.packedGroup 6 0x1eac55f8195020a20146888d6d02fa063407e852d011a207c2cf8732903f207c34189a32192265a40fc7670ed21d643d28e151042272a402cfad07ae104448589071a221aac1a38de102fa1f3673683948f5708c43d587cc8fef2b248418b548f570f5c3fa87f7100a25244108e130f560fe43b88df7124920161eb85cd0c32233c3b3898f0e520cec4bc8ebd0c760cd40798b19025e024c32247f78fee24bc4a48f3d0d051fde46789a320b227b23e6c23111f61fd421589150f521fa43b88df712051ea634e858521a11d862d186f785be1322118c909137210541188931032a04146888d6d13563eb44c989b502fa03cc35583cd1bc20c8c33986f68463260c4dc87f504621ea43b089928f530cec4af863b066a2c6458b85a30c891d8682c89b48e67059486e472f8b822dd2377c7f512291b26790812e856320d477c8682832f039c02b819705623972152c6d9054a28d2338cb170d922c6232ec5cf190117d635b83ea8bdf17bc61b873317e61b1c62045ef8d361bbc3998c390d9a2fd22eeca671e0e40a4602450992f21a744af439f8c8a2d7a18bcdc520a10a4e2e180e71c8e015a0b0c323111d03ee34e87f681cf31ac07d816101ca0a4c64380e71a0203ec18b89310b9a31c44da431781f62242149c0fb135d05860b080fb0cd2423c5a74161989e02d4073850501f626bc44889b512620ce40b042318b0a26da0c4c9870cb6274a0b0c42b1b9103ee2e185dd01f608c420883d703120a4c4e588a512921aac0b042938d3a1434073829306720c5c1cf8937130a34044e389c9103e02fc2dc84318b9642fa1cfcff51bf22be218bc4110b86141421089370412050c3fb429381ce22544398ff5084e38243f48fc91111062620885cd052606244e542938b9a0f5c3b08895067232044e4423181ce26fc44d89d91fea1d843f0893d0f1e3824680898713a6275c05f865b052503ee2e185dd046203ec2ad80e707ae0c5c352839f065a170c1a18207163a10c4576445792921a742c2884b124910c634e90d2873f263c19c869d18a90c5e21985c308420a6c2f78c4f01ca32f46d98d1f19ca004c00a82550332146c2da845709b232a46778b0b0bb20afc1cf805d00d23a1c23c8a3903e2292c2d1896e8463170c2ee80fb0462261c19885c30d4a2cc41a1820716f625b2118c5c30842039465e820913a62cc44ec81430b72161463f87a50fc22bcc4b640fb81f6226c444832f01ce10cc2e18343040e220465682310c8a1efc6908ded20ba2de207dc0e70866170c2ad8421053617bc62780e5197a36cc68f820919ca004c00a82550a36080c26c84570bb232a46778b0b1d0e091c1cf805d14722202073c0fb01ce31ac4c940e78ab6039c2188c6b01f626bc49885cd01ea3afc397870b062e0394806431798d626cc2848983062e26d2284cc6b126203d462780b51fcd10c663580fb11210b8e10c821b0563100477542998b861f946f2820882c3109c19c84410ece1ea468840fb81f6156c073cd11031a10f46b685c31e3e3b7c0b080af0b6a1a54073851a852716e427240fb852610c4497888f0b9a104407d8c5885270a6421884110646411417186830ece1da43b6876b18c21e5c3a387d50bda14244a48cbd0b3e24a414982b11c462512284cff502be251a171c2990862104419190451d7e1ca43b38fd8853310c443986830ed617b43b38c6106460a6465e8889100a228a14cc35b0d2222942c28af3110109462e68f3a82bf172c33980f90632057c34382e3192e1a2414c85090ce217d432e805b0f9a0942218c43106b624f444d899901ea0394189833f1bda27442c48a970b3e043c54a4a9796621a9454b443186b6275c49e889b1332274c13685c30b9610c40af89870f32108465e87a50412276459881431ea143b6200821a9fff0a6c20e8f470dfa0b327b6c1ab0af51dce20e83e71ffe431c1a68d851eda1dca07dc26d01f543ae3558e2b0fce3fd2874c43b0d6e41547a049278856249a822c42b2089325664a8b5481f703ec447424180be06ba103cbeb0482081a873c50d099e37ac872c6e10f31438e2eb8d4ea1c3063c66350dfa0ee146a843c16507d6421a86ec3eb03e5436e0c98e8ea1b31b642bd4d5b8db2356a628c6451ff12dc6064829b067639d46cc85f11c7e021c5b88c50a18f0f9c863424d805209327f2c58b1fc941ce2e29072990b0f746424d638866358a86bc42b087d2be62088af89ed716ec7b54f078b023c1a341c4110d0539d606a8e749aa303446a84b67898a2adc2654aa195422d9a86ac6430995434e4db823112f14346579890283d329c40f450afa15e07ca37ad00f03e204dc0db43db8d3a0f6c31f86f5082d1d8634e83c70ec1433e26789d68fef1fdc57c5045885224ba57cc427208918f649882311249168626588ef0c8511a6118863d0c8a2be21e1c5a108d105560c7815483130f0c0c44dd7886e0efa234c4690aaa375c0264ac195820aac55a4e179c2e1d9a3d4c17d0f51407e31d901e9feb1a747fa50cb8ece318418c4ff5878e3fd2328cecb1a821942864c347078e384a665ca71206e332c0774ed781963b5a493c427126d23e6216892491ef23dc47c89268313062473c50c7869a3db47ff8cf286db0dec1b64f0f854233ca144c289177e0a0c534432b865e0cac43e47ad96aa2b2c2b18b3e85a7) (ReplayFast.packedGroup 6 0x41842b48bd10f5e1c844838f7511a1001e0738d1102fa35b4079843d1ec2156c396810508d21ea40038e2307b641845e8890711a23eb4851400781e6172c0c280071bd6267a003c17d0b9614743cc879b0e42001c7ba8c7d0d523b2c6a08ea1120e170c5288d2a8f5304144cd446988d21ecc85a47a38b4a388a3b0c435043a086c7308e2307b61692396c72d1a2206346b680fd0fbe04147248dad032a1d844cd472d9c92041439689a508fa2682396cd111c9236b459f43af8856315a090c121215d06b60d683af14791bf61758f4d02111bde2eb8fa68de31bc455181cd039627ea378ca0715c2072454f43a583c20e92364ccbf12891ae65958a21038e2ac233bc41d081a0ca437e80d50ced1a3620e8f568cef100c7ac45eb83b632aa2d4c5191109163625f803f08ed161e21986b92179151e20a8f0a8a73106c4044523921a02f44e9452187e222e447e8aa68a3f16742aa44e580da017c263445b8992116c26344e1820e2fb2267cd4f0991116e2ce8db8889b029c0908fe281cf039c62889d0878b1adc7b64397889a38fa11ac0e713a2329c4ec858d169507fe359867681cf1a9c07341898b32388a073c18913b2039c2cc88e70b222d2a073c18911ce276c0ff859d046a24f40c0839701ce3efc3f18aca81cf045407343978312239c0ff859d13b204541cb80e712190e5e0a48aaa846b276c0ff859d13b214340c488e7078a041448689990b7608d46b6843d1a2203cc4eb85cb072e274c1ed89bf10163f9426687b087b703f46d6843d033e204c8508ed0872f19cc2e585bb21cd08d62e881ff93b607fc49e85d3020a388c6b685b70b7e26644e980f313ae276433985cb21cd07fe4ed818911ce060410685d30d4e170c4ec890d0b0e05245568acd1f7e1f8a0c4c5a3031224f47248195020a024c6888dad0ded06262d185d30b7e27642e1890d0b82274c2db8093046a276c4eb84cf03120f6c28f84e509c2195c22d81ff072e132c26e852301aa03246128e3f21563a6a28fc3db0b46174c2db85c10b8624342df89d9046a276c4eb81890b9e274c049878d0f2a1e5c39390471bba26644d7833b1b3239d436441ff87b6168c2e985b70b82170c48685bf13b208d44ed89d70312173c4e984cf072e147c29084e10f1a1e543cb8727208e37740ff8999135e103c19d8b7119390f6e2d185d30b6e17042e1890d0b7e27644eb81890b9e274c04980b502620cec4cc896d0ce6411c3cb87cf192d0e5e2d185d30b6e17042e1890d0b7e276411a89db13ae06242e789d3099e024c74c87bb0e4e1bc48238999067604c405a8b711bba26ba0c4c9d3130e3fbc0c486690186139461090c10f2a14841cb42358b46174c2df89d90b82274c2db850d0b9a08d44cc83db13ad105e16185f087b7411c26790e4846b168c2e985bf13b2173428685c3121a17044e985b713ae133c6478e51137e1e8c41089af18ea261c0c485a882d317340c085870e5a08d43608f9681cf170c2e9889b0b861cdc4ed83c5127a168c2ce88e7030205a4073808910a625b40ab83e516621a941ed416993b20bfc4d78b310d4a052c56140e79136170c39b859d0b4605a471c85c3003a274c867859d13b216e420f85a301ce00544ca873713b614341e2893d11ce06042e68df50dc2323c3d789bf1c56105c3548065086e2e0c09786df05da0cf220bc50d1c563f9435489bf218a10dc5c18d7b0dbd05a61e2893d13b6239c0c0889b0b86055c3f18417135d039e1e2893d0b860034007800b02d2276c073889b0fe21ffc3f284df135e05744738a850302105e59886a507ba0f6e1f88ae281cf05a44ed83c5022a039c4738a85127a060408a89d720062a220b4c5c30ba60f6c0b482fe87b7166c473859513b226bc3528b310b3227440a58ac30082313c4c383db12d90f162e18d2b078a003400587ff082e1f9406980df01c200e444d8299032e239c2a381590d4a14e22a3c9d713b6151c2ce89d1091611f403c8a608a8f172c4e984cf135e27640a585b916621a3220bc5c3078a003400587ff1a56050c024803b02ba05ac0208547189e261c29c89d911ce26bc2d28b311a72131c3198c850fc21d4c20b896c8a7339841f688d316622f9a1e2c3c50a72276c21e821d108602bc83d4539878a34ac2e1855b0a7210f410e821b108636040ec87a70bd619ac7764539878a34ac29c843d0e6708747348842878b275c69585c30fca0bfc1048841135e100447589bf04363d84053817d03261a3c47389db078a172c69c83ed21d627642ce8fed13a11a5e6c08d1085c31aac2c28e2b0fce0b82328c6030a75160e20a8d2d1ee911a62e5850d0b0611f42b342ff8b8637ca0a6c469029a0aa417f89171372252c21587ab1e6511a60a682a908d20bfe0ca81051a220bfc0c684231ada10f420686970ca111a60a687330f521fd44028ded0552233c4f0846912f120164678fd713d11ea60a687330fea23ec2158f33122a1dac2f687a88e6724243fa87330b8237b42e98931065e10ac2e68f99136e26c43b387690b7618e43948721207a3af405a80f30252079c4af86451cfd1cce7eb89b288d3090c234423180d235ba0a6c733046210444028abf032a041448b89cd134a35b46f089ef01fa1da4158875313c6053484389f0900b0f5c48b894b0c321eae3b487211f8a1fd44f847338462)) (q (ReplayFast.packedGroup 6 0x89c0808e87081a04f4296804d04b2057482f8bfa84b316742cc876120c100a6002818501ba0cec188829d1c463494158812901e603f40808d1102fa00a42cc846717da09641f78a39117e22dc45e88c1117610a433986ab079a11241728394805300140c280dd053a388c15881290676344410a80fd1a4a0aa40ae80290a6211b65f6846d0ec114c67018530856304941de82188053061426d8115117e22dc45e82b10c72089c014429d800a0614290829c8b632b745ee45219a4a388a14ec18d000a061406e833b0a4211542989077086e16c40948a3907e20d3453c8ee3053a1ad474783be8b6300140c68521030a388c19d84550a6208946818545174216a61f8855b929a29e2298c3ef17410f4e1e988da8a430cec002818501ba3904227880f031a13d621b8dd0889f35343e58128831b00140c285c101ba0cec2ed85d71a6e19846ab8e231b36113c30a846508de0632267c4011e7106362d28f4104b63bf41f7818d08ab22fc45588b720b222f220bc1750a410f262a18eda85ab19ec5a8423f847e2bf42fe8af0847f18042ff8b3c846b19145638b290c7224d20e6c903082a2494634897a831b1d945d084bd0c89053e0e68acc810327f404081bb03922b32040ca1d037e281201ac9e9084a2452002c0351c46020415a80b508aa16dc19d82d5031a411411a841d1bea0c4411f8b83000a2e9c81a89730792271a002c6ef1206241c47d890b000a245a040c23505aa00d4040814f067608fc20b4455806a174a20bc1290a6239f446f85d70c0e133a11ac2d51bea00d43fa814f067608d420b83eb0dea07ca20bc0350ba60cec0a787f5006a02046fa82d5046a135c2d78455086e105c0f583ab03322e1c36f4417810210dc19d814f0fea00d46fa82d5046a403c20b8e5f0252012465a8112846b135c72385af08aa08d41f5445583e607c409b82031d0a05e216ac0350102053c19d8e49157e065416f8d39099108fe20e803501021fd40a7833b1c8e366471185af08aa066c2f881291cfa1cd427a81f3047e10342fc8c2b19b2347426285750dbd08fe20e86db0aee120c11f82d51a1240ca27ac1d709ea15dc241855b080e16a411fcdb9047e43522d4c41d05aa34241c3455b883a368c36f82d51a6e14ea27ac6db0aea368c264868d1a35115672385af1b3210740f58c930af20e5c0b184850db638ea11ac19d0d6e0e5a0efc9130b9e411c22a8c4681033144040418d806a08d2040c18d006a0cec4a08e2313ba266c41f89de80ff10ac60581fb016a050c78e8128806b00d431c808080532bd45438a69005201fa040c5a3207100d62d186450fea053c19d811501ce25bc31d8a1f0b0206e421683e10ed62ca42f681e503be1b5c36a8aaf159e009c02884f501022d0c37d8da50f6a284401a8db5167114c65b3812889cf053459844d78b62174a1cbce9b1c8d053e07383970ba607740f181e71c8e024c3228127024a1fd46b6814f011a0cec188814d083a402c75684d7189a29e42988c890ab62c848188ef7125a3dcc22287670e52267c27389c5079225c2298ce351a120e1226bc08d010e1f7c79485a8872f024c3228127024a1fd40a7808d0b5e16c42e085d108e63cd43ef8397191214c40ea8d97027a135c20e837f1c6a26ec2add03113b914c644284d7829a08d21cbc5af1ab638fc6ec85b11d360e5c36f40c9853a032405984d71e250566287843d02b208747b08e690219127e39a8a7888d331ac00e818482ef143c28b817687fb107c6e682ff1ada2b4468843f581fa35b2172c3fd07ea3cac17244498eba1cf43a6876b1b6d0e461c48ccf09123544005821e840b0114098418d82ba039c0038323072235b407e8d11031a1f7c724844b020a1fd40b382050ba2191419e8a4308922ee42538bba8893127424f8bc8872335b407e8d11031a1f7c08290db1c9210f455f8e230f1620bc3fa8f3103b20534098839109fa36d4755833c8723193419e841d047a382c20642059a2206346b680fd0fbe041486d8e490896065432281670ba22954024880721b9059e688818d1ada10f40b38dd31d95059e22486951ba905764e88167000e10a41918d6d01e610f47b08d11040a05742e18df502ae322c4d486e30ece31841c8818d01f61fc43f2439191d20c64464420582ce065447641678372059c730815d0ff61694695415d93be059c0038429064635b40798673121e10540ae84450ece318458f898882cf270c82d8007085235b40798de10ece31840b3890f1bea08144ef4167800e35b4079816713be10a43b38c61040b0c644c4416781e6057420a80071a2205f44e1839112dd05760ae8e61086a08740798415000e10a419184450ece1e5c4ef89e30e1a27720aec195086a086c476821d01fa204c20a800708520c8c22287690eda1c843ea8b6b13c23b7432b89df12de19cc0b340fb957e170c648815d0a61001e08280070d4e266c00386390d4e40e2003c007020a268a003c00708d21cb408288d101ce34440be855b020a241c73081051bea08144bf8c3f1326265c197814b01f5156e20a90a888d304144d24007820a26842e580e70e5a041421e8d6d1a223d8407e817d000e19b476586a908d2061463e87af0e421e947ba8907133e170c3ff85b91ffa264a234cd1102fa10f47b08d6d0b9614342ad851d020a388c3d183db0b02) (ReplayFast.packedGroup 6 0x31419d8df500520c4432286a70c66039c01888fb1222077c48340319c5200c44a489ed107e268a018c99d13ca41644a14003818a0cec0028df5005200d4001866d062200c409380a10d4e063402780d502720f8c81881cd1a123d042cc8fdc831b18ec5a640a180620cec0028029006a000c336818d01420f9411340a1831a02840188127000a00a401a80e707be08d2050c031067600d4001866d101e366c050866109ea3b5211ac9dd20620adc1e98b24844f2c941f883ef069a3d0421b907719121b7c4dd86b507a60e342d28ee3056e185a0c6c031024e031419d8005005200d4001896f009e063409c83e320620adc615848d07a62c820c6c005005200d406acd9b056e0f4c1f18b24809f259c33989548063000c3368df5005200d401880c5062203542658599009e039a06acff912dd00c6002833b01aa00c47208129086e3d5436f413992e225944ab9059123d035650882731e9d031619d8005006a000c3368d6d087a089c6888ecb00ca1d6c24880c50c8a2fec4b78a110a820acc5d283f0818b344476584911ada03f4113843d0d4e03142628e870b323b9c1ed846c818b089c6888ecb0922131a050c035000a366c15b82c107a62e82027c3e3039900c60028127056a0afc1e98bf8800700d459a803506762d4469b80310926000c0168b4c80630cec69b803119fa2d32018c003094a125c50d8d5d167d000e19d8d37055204540278a7b089e00c458180d51d161de43be87dd0dfe031400180a11516049450d82750105035626d853b2061013e1548115024e0afc0918a1b15ea2a2c140804e809b12dc6444035831a388c6538db901aa00146fa8175083a1534375813907020f04026833b1f7e006c089814300520c441e982b5025201cc07384470ed21dac390871b1ef200d206ac18d005237d4002833b01aa08d47118d6907e2363c01f85d3194e1d2c20b84731742175c044825c84b316bc2e94235846a107406a8127031a135c0928f351c4609641c2838319ae0d3c8504259807e238a11ac0d5031a00fc0028e2307de08d4471855a846b329c6dc40d5809a063401481b50676001411a8ca71c460fbc6dc80d50ab604a473e8eda846b0fc40da418d805237d4002829f031a167425e823502ea0fc41944235831a12f42ce829f009a00a46fa823504b2257414ec3e301cd09660028049205e1bac12c854d073204e43088cb110de0df406e84cf20d5096620e800506761bac7df801b0272044c1c082bf025108d60c684bd0b3a01346fa8005067608d43758fbf0036044c09482b507a508d6002818d07de167419d82350c2241dc3504235800a0a741f740d581ba035415f8edb0ab5063614f804d005200140c6803f1a06349c12c8d150a8a08d41f783f1053b156c139c2b307a508d632285451a060a7420e8e1d04e608d4158c3e312c109660c68005007e349c04d8d03005237d419d8db5044a3efc69b86070b4a3d041f783851742105a0c6c29f009a00a46fa800506760ac46da818d01ba170409486451cfa11dc6328e191a6e355c0898fbf0b4a3d041f7895d070a096445c42b1853e00a400285bf0a8a150c29a82b119ae0dfc2d483ee86ff4064194c3d912b90ac629a85450b7e0a7c0268029000a0cec06e846b025216d474084d51cf60ac41f78a58856310dc4018e8310750a7e02680291bea001419d83bd08920a7c2e883291a2a06c4158854319ae156c1f8829c8653063406e81291cfa3a3c70c8d56853f00146fa8449077a0134014833b0b3a166425d81b1150a0a7c158c0dd153a04a214fcdb91db611e42ad85d7082e0fc478d8a38831b11cc6dd8e8482030e1c1a683ee809b0404158804d000a0fd41f783f117da10d420e834d00920a7c1c384d90c2213d4512854910dd04066b680051bea00a4092837f02020fd4158804d06763444224818d0b3a16fc2a185350c8a40642da83d909b23a8432587d2831b3444224843d08aa11b42388e87065216641ec897d20ee11642f284d91d421784325825d0d7228e447e818c88db176c2ec845909b2179222ac43d17da11e47338d371d390dfe65381b5213e3442158c04d000a037471182b1025203f41bf866108d6119423784cf1cce16921bfc0dd1c460ac409480fd000a0dfc23683ee86ff00146fa8e231a221124026837f005111262a2909e86ff0a74194c41d06fe0e142a18cfe853b0f64592418d957619ec55e404d857e0acc15e86150096363c3a585d3056204a407e818c805300140c280dd0b8200a416082b3057a355c7118d9b0096363c02682b102520636080843d06510136002802905660f4c02641719a2a1cdc23b404d867600140c28029058211546cd8e231a4a001416081851b36037419d8d8f056629e472082728053063400281850b8203746fa833b062200a471184f91b3616cc15b804d08aa0f4c0b886450c863a1c2ce886f206605d414e4171800a06140148d9b056e05c41e9c3ef14f20fc20b8c005030a170406e802909f20cec6fa8e2309aa366c0268455058a0adc0c6831104b20f4c01d844902ea05c42ce80151a91112619d8a7908910f4e0c285c109f211542d9829d07a63614224ce4117410f4e3518e4320ee096c5d0429d830a155c1c280e7116623cc1e988a884b304a473d8a38809b00140c280291b360b1415b80dd1c4606346888d6d087a))))) (q (q (q (ReplayFast.packedGroup 6 0x14b412c814089272e745da82631701020e249808288c3124c230445f8926117a240c493090111fe249847e814312ac05044ad895a0282251c4a30141129625280a089431284050407b80f602822c4c5890141127624e80a08937126c05044998932028224bc4970141125624a80a0894f129c05045238c7e028222ac45517c10f6e66683da872f166c1cb416b82d61cca1ecc5230b5d05460dc83d881f7054407d44e189c23bd22eec0031fc116be073889a8b1b181c2c645ab8b9e1ee22d4c43320a90f2e1ea83cb12b1164e2e187e5007626522a8c015212d0a2e2df89ad0a1e31743168551199e002c14543419cfa11b40b9433d867a000c1a045578fee41922a6c6530b6901e603c80a0870719a41c186c914fd152e77488c48a930d543588cfb1cb213540d541718e9605c22a1caf5149e09e45d6418d81420f641f8809d031914d602f87db0fde06ba23acf21061106d60f981b5030906f623a81bd141514ce0328734870307ac1c04531812619144dd80a0899f003c00a809a8997000c2f88f21025913261f8829f07dd11f65a68515162911d63788837037e070c4ff40c5818a11aa237c6310c4e0c52236c01b002a044a235c5dd0996028222ec0a10c8a177222acbad0cfe2f920dec1bd038a0704501444f969e2d34224c68116290fee306822487b729f46a78304879f11f405043998b1a11e406d8130872310ac38e437f9e620fba158c2b107ca0f841e788dc85630ac45b7407d80fa0282002c4c9000a02821bec06d1add0c5626382d397f6028214cc45d014109467b08b44834f164c050415d9e021dca084d03f16d503d605e8fde814327440d380a102ba250482c89de81ab10a486583148143035444681a70852028463984450ece1db463087970eb21f5407a889d11da042402b89df07c610a4339815f01f20b942d5410981aa2234050890f01ea23b471489e1034e10a463984450ed21c841be82d313b903d60d384290142243c63980d5111a11143b4872106fa03d471189dc81eb069c0508c730b36015c07a894104a2227207ac43d032a3cc44e183cd1649028614981a701aa0a6408480a101aa223414c8109034e0f8c22387670e5203944a08bdb1312015c44e80f51a0a21143368f4113850a6614980d5111a06141f1837f12820ff46b68697067e426a0d3c0d5133504262e0843d05323c2478f854a81ab035444e81a702122acc4ef437f93ba0dfc44e40d58722277471185810b820e640d3810911da41f4723859f0ece278c4f0879d1f06270c322896f04ba0f8406a8b2907ce39121ccc391034e10ac084841307c63c2c4ee89e313be0cbc68a85cf13c2332473c8c3d0b06270c0be80f3121e1adc7a08e9701b62ea4227812c8723136c08482a90cd2196c322825d16b90ab675483fb1159069e4a0810905520414443843b034e243c1fe82931dea086c46b80f302fa111c3b6876b0e161c6c44e88ed1d82046c4ee80b51c461f942c08c6c834f04241548105110e227405d839111da3a7c3b682ad12dd05be2ca8cdb0342069c0b7906e872306544e186f31de904261c8810907b6243c4a0811505260ce447683e30732111a1edc3db021225021edc39118f20e663b387291e5e277a1c8c391131237d444e439187221da44878415021222744c48941019239cc1eb89b08723243c20a81090e4222744c48941019226c44ef8fc50b9e27843fa88ed19920f5441489c31cf2418c4f14109820a22741cc890f13120e440848c75136104264878391087204144e18427079a3e043b387590212397410d805702fa1aac1ca83451e8e26c2084c90f0722270c21383cd216e3e043b38759087204141ed805703fe26c478084490212087c6a889dc889326c44ee83f585363d1c1a88c3087b726c47a383450b5623b21d9c4391e023d1c7698c9e872310e40828391032a39744e1821b00ae1f440be8e168723041419c839100ae23b419c81471d3e1dac38d858b0a6625ba1c8c43903fe23b47fd8e290b7a27844ee85950a1e165c1c885790aee270c0be8e1e873314144c4438790920fa450b4217868214141a141679ada03f40828e490b86085c3c58166870723dc43588708027122c00980150d090e06040818486ff10ac3af890f06720454149818507c6111c3b387291d9e277a1bec4ef11390cee2af8b46865337d414942d38b2a388a168c2590ca90b363528c8c857f0e9c0358f9f076633bc717428b98ca18442f3854909a611d20c3c24b0c760f3c5cd8187173105e60bc81ea845f08bc14542b780d233cc6f140c9883a000c73a843b05a60a6c7808f21019219dc7b78003025d0ad668880651ad902c6058840c856710ec33a8ce2853f10d475b821b033e396a140c0870bd509d627e85451c4509ce34e8914844f1e3c11341218b463c5c0498121025d097631c8e36846b412c4b9422792e6240c729897683bf10cc69a41cd867235820c6cbd317ae126452740bf817a02fc48241879dce3a1a09cc41d05a2061c16640d58c7641a421640c58c8623bc32240a1915e4164474404f8cc200a201ac03513f22a4c1338a90806b00d44fb826913e900d61408a8e8063193c27d402988ca13f2002d0a72026129c24e8c10800700d40148df5000a000c32286a70062388c6cd866109820adc16087770c863a1c1e9886f0eca40cc20b40318006) (q (ReplayFast.packedGroup 6 0x3b2c3368689030e18cc33786bd185e0244612848306ce28920c3c8e111ce0f341f78be881a303e40d488e1030a239c1e683fd115210547e187690e421d9c3ac879702be109c2e0843d0d521acc3568ee10cbe013c23280b501a2038c27b88f103fa087c1d984cd0b4e03cc7ed88d082bf03e40d488e1030a239c1e683fd115210547e1876d0faa1d9c3ac8339084e0974344866d1d961aa435988f1188e23441fa83b281f3061407c851d02be23843b0815f11c231d4468900107fa22a407c88f50b0a14344738415083a21741908a63078207ec478415f87fa22a407c88f50b0a239c20e83cd02be21747c0876b0bda07dc4688321042623c20afc8f50d560e2c21e8105043623443e0897d0992061c46140f9887a0614479815f071603e4001821b01ba1a9c4be825081f323d4479815f0d56239c21388c307c20ff4454818510ba0cdc19987670ed623c43ac85ed01f2234414d81f7076616240ed8c7a81f303e416e415f91ce230c1f088f511c231d480088d10852137c18d885d088e057c47844df830a10f400185dd0d4e1904225c25d06462efa109c4470ed617b43b3858503ee234407c81fb05ba230a0fdc4470ed617b40fb88d10852057e3b687d50ece1e5c630815e83ef31d4461874f11c1076e47384150cae076c47985bb119e236c0fb8e5703f6232c0a18213088e1db43ea8df11185084e1e083cd042629e447041f78e421da484288c283b7195c47885cb030a170447381f70b6a33dc0ed850b016a1c7c39287210f3a1c2c3ea876902362ebc34384470a021b3c362856483ef06142ce84630b8216cc8278e6f03ee178c6908d5e83ef10f457588830f7e34ec76541db88c6167432b84150b8216d467b8511016a07dc0a185550c16220c76588331a76367431980730e1e2eba083c057020e112c0ed88f0820f06142e0843d00ae1a9c0838f0910161d8c86f85b4820f1a9c479850d1a2205f46b6843d1ec234e447885cb162a2cfc17c8ecb16a21aa427f8e2b0f5e1edc37087710b7634440be8d6d087a3d840c288a91b020ff44658c3f11b634e44788f3307ae1a0c57c85cb07f2234447084e1020e038465084df028600ec479850d0b0a1a741af87510ea61e743f085670dae0f3c3198f648b8b2a74097454b9dd2152c46645bd853610cc63a8fe88b631004698455f8b8a1e422aecb170aba2c4a216c43305363dba0decf8d03790cde19b842c8a53128450c451f8c8a126a28bc645000912ae64d8b2f0d8e2d6a216c33912d9101e19c8b3088070cdc1988339129d0e3e3c18480870740dc094433b95ca0cec5ec856317e10cee2af85b0859f285c59381c3158d0a9e1538d7909f50b366e089c1051b0b2c3ab4281879e2eda0f3c51707890576219815c83b719141e7825d1821062e12e868a805f00bc37c906c826b1d946ed8bf88233104c6344091800a02445de8c1f0d02308436c8c270d7a00046124091867a307c17686d9184e30bc35e8033184a35f438140598b360532019c1db03ce078404880330432101c2558f2480670244201811903b6079c0f083c1037201cc12e8aaf16ae2b3c140828b0b12248c49d8135085a0cd43b6876b16321d142f6833d051e0a3416c80590066062a140c13504ba01cc1408939124210b419a876d0ed62c643a285ed067a0a3c14682d900b200cc2c4818a8067016409a87130e2a1c443a080330da20e3c58042818a52149c5af8ad51671056e5548c288123024c20181190502076c0f381e1012206242f383c11a2224f40ad83e70d6e0b320adc93711f6109c43990b71289024604984030232076c0f3805701222d542de8d11194e0b341f38c950d561b0c48d8bc3126502460ed8d1103ce17ac12f808b0126024420181190502076c0f3833b1dce1aec1f58e230cc60e0c36c86db059e102c39a829b1ab2056c4348cb10ce22c72167c41d081a0b3c763833d089a2c2a1c1c0ed07050cee28f83e70126015c08c81db03ce174c4e785bf0675147e0f384c3080704640ed81e703c2191404984b9097e09642bc80570aae348c69983e7032a147c19dcf4b16b60cec56941198c2e04640f381e104b2388c20146178c2e046432246178bf204640f38c89093517e608c81db03ce0c9224dc49b16862d5c24a8b388be32cd42508b4a893717c424d84a1166517c65a08497166d17ae25984b91a7516f65ab8561159d046604985eb00ae0a040f380730232219c71185af113e105421583c10b7a220419a843f0ece1da43b6876b0e521c843a285ed1d6a3acc0fd889507ce224431d828f06ba22c208cc1e71c460a041e080730c2e04641e081e70502185c71185f08bd70a041e085eb0bf2185e4868cf9122517e60c480730bf204664e989d7017a03dc08c87050e0e1ca439085fda0423b3a2fcc1890be310ac30c90b70ece1ca479789e68bd7024c44085eb0126079c0ed81e10bce06241e085af113e10ac20a8335087e1dac2f6876d0faa1da439084250c760cd434488a5114619b43398f771c96223a2f5c0930502219a2f3c5bf1cca12cc12c8578880700fc20184728bcb304c60384951849100e2df8e04864b09646ec839685170a2c6f74281852607842e1820908061f940f380c704b20a0218fc32510fa0c7c4454325866e0c944aa44ab83c2079c0ed8407043610e47ce8218880f086c2038219011a) (ReplayFast.packedGroup 6 0x168c059c25d2071021e4b4896b11fe37ec4ad401381ce004c05980870856005c2c090b11c9a230c80f876a802702cc043842b002e16040098003062222d41f0863b0daa1fa43b88441081e3a5c76640b38006232c35480870856005c2c08311082623c42e78839202a23443b3876d0e521f544618211178638942fd865919de17541798b02810f094445940179c46004e0c28013010e005c0598d2b000603fc093846b008a03bc00d8103033a34540bc410381fe34ac00180b3024e11ac02280ef0152001481b8123067a10cc6b78a7d061d03fe19e84d71a56000c07f81290066108c0cc40ff816634ac001812505f211ac00280ff02063b1423c8f410451040e695819d032103fe08180ff024a000c68a815502ca1c041e18f20833310cc0948b69035a1f7a059cd2b0166000c81b812702460cf421986450332397c0d2c19d1e821b641cb41998c8a12c430380451e8a345c77980ee81670cf43228093025203fc17c81031e82397c05986070042055423c40b3867a34ac32280930252040c17584331cbe01241ce800308461032046cad7141e099c56c4017830a021c009808d002e0662046c1850026021c046859f0b4602cc32283151a3206662cd8190816702cc2e185a30b36123c0cc81e50412379c5d441998b46166c2478de7077502ce2d1859b03b202362cd859f0b46424c32281e8810f004c0c28003069a0f9c0468093010e02cc2cf859b03ba078c84981a503fe191406840b3810e049c092800304b2135c05987df19e64382059c3e7069a02cc5b48409080a3ebc0ea8f7c811b061400983e708d2080c0f881b518ce05f40ce8199054229f40b181430006001433381b7011a3a9472f42a187ce07c40cc81b519e6058c0c7833d08663c841508cf519c1080e0c2801307ce168c2cf859b204a0d34322833d05a607fe219848f1c7a1fb20ecc0030635005e0ec83930fc9004e0ff81850026005c2cd859f0b46080c07383c100060c44766842b05a210fc3b3872908560b7475a897b13d640744c842dd92c6261480e89c685a3245c48189151216148c3a442038b36168c2c080e704a2000c493894b124a24a449b86ab05b907fe0ff8012802f004c00b81ff88d20faa00bc013030a080c0ff8093002e089e19e83eb087633bc7c2807f890a12440f58f0f06c9005e03f800304b2024c1e08251062219b436e90d9057e0cf417683eb174a039c3348227002e18cc766892708823ec43b642279d9a249421584410ed2089c4a941ff8406004c0c2800300fe19a40ff427384e624220ffc2591a2a00cc19e864508ba0c840ff86e71cc6333a03fce470b6e0f0412880030622039c364821f1d9a111c3b387690e521c842fc807e8407004c0c2820305a10c8612e8a6f1866127460d431b891642641c142d184a200cc1688ca708e61172101c013030a000c049831b0bae0c8410184c486430c6c2eb80930006181c10180048637094404982d111be1682168c00d001629c40f58cf307d508a62eb8203996e353c1c1408d8dce02320dbc25100060c4407386c9043e3b3421584450ece1da439487211fee0842058c0b10b6902360468a6514da125452e408d811a303424e8c00811b128c24c8c16802706140468013012619140db859f212607a602680d0836f024c043848b0a6106460a680e6802706440c2808d0026168c32282510b3e06dc18a4013830a02340c885a30b3e174424485e30bc2004a0dbc4730dce07a20cdcaf5208600dc52b4191830a023469581f104a206d409b81b700ca000c6658128811b06140cd833d0b363454114825909ae10ec04681f1036a0c6c0c882030c8a3a1c3038129098a0be42ba8cee811b166c26b8125024e024c0468b691c7e0c920cdc185067a166c6cc819b024a049c3ef84d716d1066e19e859b036a07c40cd8cf3054236640b18f2100060b4421d830f06da1b642a08669046a2a8218dc1f1036a11ac09b8eb885bb148c19383e121990a2e5f18a82850310d410e821b033e35aa128c1050679087e482865b1221051e48a8147042726dc0a4890883f7287c2948a1c83ef161c08941db9b76424c09841d18be22d320d4c25d0b121b520d2c3e7069a37fc2008d82830f01e40e8416f97c22f4c24b8bd682b313546f441079b5a20ac69c40f99002001a068cb3f166a125c5a640918122236c07c810704ba034447986a50d3a0e7a068c0f9020e0974068809111b606142ca850f19b605642cb84d5115223843b78419068e0f1c2a78cbb0d36390c0a18551199e0d7c2bb87530d521f8436841078312061207cc0d110ba239c19c810681a3024446d8185087a041410d80e71c4623c446883d71ada10a434183230ce603cc3b3876905ca31843a98b1f11961a5c00188a91d2a23cc2ca859d11ea36b41404091830a10f404880f911ea057c0b7885d020a086c06888f111a206946d6819f0ec219cc839859d0c822dcc1e7825d183905be07c88e70122232c08a832d020d057e711818481f3024446583fd115206140d488e101a2217447383cd1fa61da43908e570a7223cc0a185950a1e05bc7d9828a81a323841fe88a90122232c20d810501ce23c44688fad064635b46f086730b5902460c280f911ce024442e8003000e0624322844a812303e40d488e111ce0f341fe88a9082a10f419c815f1f8616643b687d501a2))) (q (ReplayFast.packedGroup 6 0x311433c4177800604c40a8c4c11c4503360c280dd0a95031e2e1842104120334210829b018e10cc39d9040818f03340638d130bc60c5a066c0e51bea0a4c0a88e39018e095446983e900d601bc00a81770842061406690950b3a0632066c057019a0cea0bbc4210b8608240638df5052607a4005806f00d638e40bb85950af103367188d1e818f37d414980cd018d07a6210829b0b8610ec105873b16c506ae0318d6e82a3108470040cd8842170c0668208826f32bc23040df806e180423040cd819a037c62740cd81ca37d41498185084214142e1820b019a054478681370f4e06ac8528d2b0b3a1514322831482a337d414983f1086610841dd83b506a616f459681510db22c2a0a8c4210b86082c0a88df505260fc45828069059e16742a2818c83c729f418a419783c62bb40cb8b8a83c71d54141822a833330ac690419784ca09f45194193800604c406e8eee82d7000c09741658fae0b9c4954161971a099c520414f800600fc102411f80f2047a09ac073059e07040a740af815e029c3ab41198c1a3e2207dc33902c103ae201832b1111038612e8b4c8187227c43380c311110366001847481a7104438c871b0ea61dac71640cf82ca37a2058c52b0959005e001813101a604bc0f58c9100d2005a038c0690629017e058854c8023004403882930022172402f820904763734067879280bf0044038805f0b92100420288eb083e3d8410d80d901c21e7c4208ff303422e14275821707d20f6c18a82b10c8a3f2c6ce8b0f02322cba06cc41f00223284200821b026e05ac475840500e2017c07285c903323984063c3e905622c92038c00301b63a5c254878b17a204c4200866b0076210a008c0110652170c0cb80fb0fca082406980c7032643b2008c3fd030a004408a833700e20fa410b8151161d01c60c28011022a017c19b8d4b03e100460f48185002201c406c8beb01a6041400181e3108201cc1f48203161d01c600881e900e2037c0ff40718b8607a442088311f7606dc3bf80eb11d6171c3d38208802307a40fe801100e221f409a82010a0a0c8c43b420186261dfc77a4135802207a40fe807110fa037c197887480e302d413c8283026a037c0384135850609e442083e91e7e3f3c577401183fa01cc0f480d901a62fac2e1884107d200440698841020a04d406385c301b2061420082011cce202c05582350d710046008820883fb07a40c281fd03c703645f580d3020a170c42081e307d2285c101c135079623520fec18500be07f42108d4b070e3e4c46a41fd80be19a452d8a2083d307f462781e9030a19a452d83f102a22caa0ffc3431f2107f662781e900be061419b81f1868619a450a8b1b00ee08d20f4c0030fca170c84e80fd1b9a100418e884283c72c1447582190c3a08220dbc5c305c506b61f8815682d7337c29e816a833313f427c84d321163c2418a83432165017e0cc805f0f7a3d743f241998432086c02e84011ebd059e19a831e82cb17046ab412789e24232091c003026104662038690820724ec0bf89bc803b168c55b84c4802f131400286070731004e2e18bef0006039c4c8832f002627ac334865b1635004e2e18bef1322039c20980131296000c06d8bd1003a388c09881430b02078c46c8073072223d2009c1671ada03cc1fe85c317de04542d788d9000e0c8c61f86e30ece31844c88429063227ba001c0030d4e0c44073810304a2004c00b8165088e1dac2f6876d0faa06b40d3825d0daa1aa44a589ef0a7e269475d868880e30fc453b400381ce000c128801702ca252a001c199036e1fac0938123016a107c09285c31be6004c08c8165002e06e400185a50206264419e81430b020c4420990d70ed21dac3a3871b039e074c0bf817d08260b641ad831103d2095471390c500e20dd41bc885b096a12bc11f829105da0abc7e082d5049a2c1a0f4c1b903b30fbc59241b7836e059400b89b8836f004c0dc83d507e22c920d6c165002e000c4c841998332039c0b280170026094418881ad1292248c1ef8da8835b039c21581990026005c0b283110206160c4f84199802e059448b411982ca005c4f88d2b01ce04640b2801700260c446d4891682cb000c0bc85b70b82170c2df8669169e004c128800306220594073419193ce196c4c6417982aa174a080c10107e1059676686c9043e40543b487211eea07f44c780c313d1046600983e50231055e5e98a4f094a2f820aac59904ba166481c41258b86055a08cc01307c60f0400b81b9067a0ac40a8896b08660d3435b8f431e81040e1f18012802f04542d78103002e004c128800306220f8c08c86c9024a24a41568944824b094447d41198206005c12888fb0206004c1f18251062238a422389490eda1dac3ea85ed1c46167412e81a90d521aac49b84371d861b7a081c0170026000c18880e707c63b3463440178622004c081801701ce0f8c08c40178206005c0098003062204944c083e3025324645ed41258622004c08183dd024a000c4c34125882231a2081c251000624a400b82511262000c12881030cae1b2406d8bd104ea050c22b410381ce005c001825100260f8c2e181b907e22494103863d0c762dfc7d48b7c802f09440b680171292143408187eb016a00744a285b90862251a081c01d04a2000c364801785fe050c009882701cd004e00b801301ff) (q (ReplayFast.packedGroup 6 0x84e2808a988423166453e41378c0204dc110420b80063c5c2d18093022e2afc40c8209829e397a0fdca2d03f6129c046420184022d52103c0ed0082000c08b80ee840b3a8c6a7420195f62b12095c003025503d621a80f5043507f628d8d2e828f084c1ad814b028d07ee5068a090942283a0f9c1dd0ba216647a9410b927e32bc110406780ce042a0f6c1dd0b4907ae7968d6c83c307841de81dd0246079602284770bb611646978dba824f13ac001812f00ca049a0f0d05f01a107762ce825d0b3a40e20b7c3ef056205ba0edc003025e04b40318e3281af318c1fb409792d6060448e40878006420202cc1d5012e000c0ee877b025e341c18a81d51b6a000c0ee877b012e035c2cd8123025e076c05a80db1a9a0164289808681af000c0ee877b03aa025c2d2812f03b6341c06b41dd83aa191204bcb4f0006025c0ea8d0303ba1a0429185091789077604b858d1699025e0ea8645012e1a045a6409780061dec6ae809683ab168c0ea41d7800604bc09181751bea036c727824921c6116a0eac3f1101a2c920e3caab038e2c920e8c5a300d502a6777907e812f000c0548bbe80ff025c7118ca700fd06b61f88e8307dd025e3228097035a11aa04bc49b012e000c5de8a9b183e341c0eb4097812e000c322849b0c5207447118c2b1795025e322809703a9075e33f8c2283ab03cc0b541d181e6000c09781ad8126069c035408b83f6022c25284a7166d067e40681ac82ef07742da856d027e054e29a852d048100ee4298e93007603d621a819f104902b6518808681532edc24b8bb08117022c0fd4085810a2ed45e484a31491025e246849a81172d5c2518b3880ff33b4238909308e6175c748800480a716fc04b403380a6022c056817704ba166c31984c30bee012468a8033185e191c2ba86a5196207b41ad8cf30c2601fc57a80f5006e2e8411c873919aa117c0a980a90db60db20bbc0ad00a6166c0198bd30d9e300a0a9c4dd0d9e0a2a07ac59b006607b431790c71e9102b62cd82591a2a00cc0568b4d097215dc8558b4116461b345a340ad8b36014c28f8d3f1699022e029859b00c6022c28f407f86f61a92029cd1500a6166c049802b00662c8a029c58d0b36024c0158b430d9e166c049802b0b1a30547118d7f0d963062015c03f00c612cc04c401f81ea18946d58d0f0c8a03d424286251a26166c32280f5097218940158ce70a260cf43b2843b00fe007c57e8a2304ce2c3200fc6bf143a007c57b402b8c8a03d425c84b10c4a014c188859b1c4601240dc864319ce00ac11a8453015a378a015ca2116762c245ac802b16c9014e2cd8e490c8a03d425c84b10c4a3454029800319ce0cf421d8d59192615d45aa84ab078202b40ad894912d221fc32e897480a706e46738b11142a2bfc58b8b1d0057014c01540f58b3609642bb8f150b3603d40a98fb70066058e262845c82a7166c12c85771b32012415286451572131207ac59b02c609642bc81d501ea131432240f58c0e05c2067c5c11931033607a878d0f2a1ca439385fc8093391c2e081991c8e345406680490b3611ac0f081d5072e354c2cd8646819b033468a8e470b823422066c1530066166c0f68e470b82345408c819902ee130c06780cd0d9a17920bbc5750bdd054e2cd8e470b8234540f581f3033a054c6dc860d02ee00142ba83eb1a2a342429d8f5b0dbd05de0a98d151c8e18342e08f7f0b3609642588d3c82a7166c72385c1033211aa024c04919b102b60eb81e504b215e424283971c46058c0a986db015a0d9439a8668822f3c5c053812e815b075c0f282590af2121467983e702a6058c1cb8e2303c2436436d822706ca01fc39a80ad015204bc08b831314b62f020afc0031ab103e60018342819f2f7c5e9849517ad03366018c0f092e307a049cb4b019a388c04980030fea076c59f84951669033669f8e230126000c3fa81db03a1028e0f6803303d502160428bb3094a291a042c4a709422902035c06b04ba0212035c185031223d4035800302ee11f436c8b550002028c042c177169901ae0c2818902ee000c23e81ff02be01ac36c8b55009a2cfc2b18acb01f206c2026c003009a01be118812e80d7000c0c2817703fe0a0403580cd019d01ae0bb8185000611f476b8353086601ac36c83b707e231d40fe406b82ee06142e0800300de166453e820108fa18ac36c8b55167e021414081ff040a158c565806b075a0ec41d381af164a04fc7358679105a1034406841d03f90816472833511810216001818502ee01bc2cc8a7d167e11f436c8b550c5617040428d1d025a3b5c27685b5027e2b2c2b188f4840720341f88454840305dc001847d0c56330485d406f82ee000c037847c83cf3d0478284f480df01bc044808f02ee061431587c71f3e032c010820103ce357a100c06f01123e7c04781850f8e032c010835306020bf4232840d0cea1abc1ab81771afa30ba018c62b0b821ba401885de80df05dc0c285c108d6001423384650c6229f40378201040615247cf42038b822a042ef864f024e13ea100ca7d02ee06142e080030ef613cc274812b1f363c847a08cb283ff2c6c2248b1882ef06143228177030a03740f881fd918e22d419788bc83e3000c58a40d7800604c406b812f062a05c427984eb0bae17643bd8e77024d07a602d861f04a506362e086211aee) (ReplayFast.packedGroup 6 0xc04e84bd09fa38d426081dd00323dc42c980f90f8a3e3c32f82c517420e1412b835919a1006603e800d07e20fbc1a6843318de03e2006c03d001a00fc03e808b00ce024c043801900c236bc3eb4019807e133c03f8093010e08cc79081dd0032036c2d88f8f1b6a0402033c00d097a388a023cd8f1e02370201ec00d007e01f404e8d8b1b12119433a8308801b023401e802b00fa022c2618599001a13f401c8b051eba3bd46c5830909ca011c36c81de808f0fbc1588bad00ae0cdc42a8ade801b023401e802b00fa022c16c800d00ce0254582805d015e021470384391ffe1f5c1f7838b018610141b9830709b603ac5768047127e1dd408880a304d22e4c36c86bd1729028e0518bba818700ac03e808b007a130c006808d012a017470387d70ab207740678100812b01f4015808b007a130c0068067011a07742d880c307de0d3406580951876033e30586a0819701f401e808b001a030c1f7830900ce139436c90c481870034184808b0fae183c33a406787e20592006c03d005601f404584c30b32023402b800d00ce01f4045808d00c20fc4703883c80cf01842ac8e0700ce0e1480b860b061641246cf406784be0fbc1d38c7501d60802006c07d011a01847ae87571b1600342ac8e070116019c6a682fb0186032c1f7825704c1032e1c28c4b15d5030e03e8202811b00f4015807d0116130c2cc8105011a030c15883ef036201ac56f902d0205030e03e808d01160ac41f78e1a811b00f406590a1011e022c2198353011a0b24056c1ff066a039a051c1e91721011e0238492811b022c7b3403d805601f4045809d099e01fc0f08099007a21b4030882f0eae16cc2bf825f107900f603e809d00fe0264015808b03c2133c11b803d0126036404682cd0b66320a046c42d02dd022e0a88644810b02bc62d407d8b8203fc2e9406381f231d419e404784d22e3201ac3ef027e04ec5d48100805700ac01a84b51c4500d60158035096e388a01ac047006a00ac235859914fa284201ac035008f00ac2578e22806b00ac03e8035010a388c2eb84870116011c03180ff011a1a4a04dc4f507dd0236165875709aa16cc1f883ef047a3d8c1d18cc70041022e02385c109fa270475880430ba61354123824501fe00841b18ca31b4e0502042c02b00c601f401a85c10bbe183c27e82c70ba603fc25b8599196e353c042808b1dca1c0a045c60f09fa0b1c04540858056170403e803500c6177c30784fd0ba616646a78cb7096e0b1c042808b84860dd40b58e0117a902163078063006619e43bd40638b82018a03ec5c10c4a12c430485df00c7134c1468c44806b388c01584b7095e166453e892b00060d0c019c2c11ed100ae01980630c8a00ac66280350006005c03f81e1013215ac067892b033e0fbc73080ac80c7018c01e8092806b00cc322802b198a35cc01a807d01fe15bc82f83bb0562055a03ec02b0c8a00cc6b9808a806b00cc6b98645005600d46f38d65013233bc0424035806635cc322802b006a03fc0454035806635cc322802b006a417c045403580660fc41b7836307de35cc322802b006a43a4042403587e20d8c1f78cc50ade375a019c6450056331423d808d014603fc2b7905f018600cc6c383ef035a026c21a810f006a213c291807d145e28ec19e8a28818715ac82f80ff198a000c3eb83ef07e2398406780ad83b60e2403481f6814700ac322808d08f601fc051803380660272051c02b08b9026e0d284330359021603f833d02ce0212046ccc51912379c6e5809900fe023402b409981fe07b2046c1fb145a02342b084a1094e297a015cca5005636d40ee8e228057331450880630055024e04d8017013100ae01584b3007e005c04d4041808240ec576827d04fe2922020c04114562bb41438b7c80830104529827b147d010613c8fcc803f069c0c3401d8aba2d5200bc0ff0126000c097807f1e2e005c002846b16921fd410280b5022e09642e985c11b723b6c00e801f078a29f4273814d0159007e07f85d30b8200741f580c2803b03fc03f80031e2e024c0978017000a11ac5a487f5040a045c0778edb1b72293415b401781fe329c07f801d0146024c03f801700063c5c00f8e23040d007e00f80ff012601fc00e80a300063c5c020812f01ba2adc753401f81fe00740618397003e17d200ec0ff018600740ce801f07d5007611080ff018600741f38c6b00fe000c78b8093025e2b442e985c1041606645388ccb1bc634a4753401d81fe024c001812f00ca030c03f811707d6063c010814f00390236516808d0ac229cc5d58267171108860f286050fea1a8210bc14f0a5907962ed8fb8824331d407540c38006048403f40138026015a05fc0c303ca02fc05d891083cb030c05f898a80a7165402941259a9a04ba022c0450b46167c0f24045808a16642ca9027024901160228127949a167468541258b321654093404583ba049400180450b4a085c308846504422b44097422183620bfc2ad821f81de40dc66e41258006011409780a700ca2b442968125027e34bc07783c91bc5085e54280030b3a11e42e28ed7027e34ba036c1dd000604c40dc85a5150a01b410b845a80db06e40d8834d150a000c03690a5024a1f8c00d821701de0ae433b83a31e4e21bc65b421781ba0912093c5a50ae20c540938dba840b170c06d87370409)))) (q (q (ReplayFast.packedGroup 6 0x1cc0028163167e00d4012803f802e0fba012c2bf00e60e2c1d183ab008200fc82180251b6227cc01e8d8e80830eac1d182bf0c0e000c2898d8f009636c41168dc1008204fc01e8ba50a6604aa020c5531df6003423c403f822a009c5cf85371745009e02a80b3022a009a01ecca31ddd00ee05981d50b32011430a806c8067005c0358023159601cc001812f02622b440e34023804600d40e08b248047008c0f840279b7e33c2011c0730006008c13c8af51b8602cc013859d0b32008c13c8af500e600e40dd803a804f008c13c8af502fa01cc00b80051b6202040c98184804705f403980170066008c8218025004e00f40028db11b2a29d404080dd030900f603980b30b32167401dc0b3002e2aac1ba81d6807307440594033806600d600b806a8067070c5a581bb167e2aac0598055022a020c37d8cd303aa02cc1ad837906ea2bd41fb82390c0217fc61684bb180d00c630688de8057017403840299a1a3daa00cc14305fd005603e800d03ca178c2ed8015003200a46e08d8f0056350440d825a805700341a88e1080530c5410880c48033006400a800d03ca01041f883ef074e0d441d48029005609546b390110b520dcc1aa869906ae29f4707882f01d6080402b402ba0ee0032014c00d18ea41da00cc015001a079419e80f905de0ba400c8031083a1a7a00cc033057a1a7c6c74015802a03e400681e5067a284415e80191b1e0d4468f40198066284200ac00d03ca24ac1f790770032166400681e512560fbc1f88433005206b440d837d098e005418283ff174a00d200ac29b002900a6357800c8033006400681e512560fbc2f485e3005235040f3402987e2107414d8702803300342ed80c503ca00566e08a10801b003400c802b005200140b1860700fa3d1432180150bc2026a014c00d003200ac28b4019801a00ac0148019062900c61f88bf8803300c4014800d0032284c018801900fa00541f883ef0b3200e402b802b074e3554100812102cd00e60018029001a00d47068dc0806b000c091812f000613cc5088d4d0ef500c6070802983ba003403e8d250c8a005400c83f107de00d40358039005200c43018d1b00763a0c21a8131025e13b423681f2807711642e085b50156048a01cc07d0c8a005401a83ef003200341d483a1024a1b7a01ac0390c8a006403e801507de00d4006851307522d5201cc6450b32015c03e801507e20fbc1a68d25003200ac35484370f7e1b7c0c68a25005203ac6758200806b18246928643006a414c01986f71ca900d66d080350cae349432284fd1dde0ae403e83d3002900d601c8035169d00e6006826a806b003401580351b823ea418a403580fa0aec1e940318056003418a8019005200c40b38d9b0152144a018c5c1188a00ac0068315003200a40c6807d002a0fc41ad83ef09b600c4576816102160aa415384370dbe0d941d58aa48063182427a402980fa00541f7800d005600641f8802909fa10cc1a68c6f062a3bbc289402980fa00541f78433001a00ac7448314803301f400a83ef00c60fc200ac00d0032005419e80f9005200c42908a3918ea363a018c019002a0cf407c8029001a00cc3b2402988660bcc178825704aa203c6a8865f0bbe00a407182c30041005601c8019001a00ac00a80350062095c12a803b007900d6006802b006a18ac12a803d006a00ee6d0803b04f22bd201ec3151b22010201dcaed04fa2eb2018c4331256065c6b183070c12188c40b4015801a09ac00c800d0056367403e80311a2e180c6748015001600ec4068bad0c0e059c02c816280770d347db9023083e05ca018c031001a0a2422a4031801a00ac6ce8f45006a34dc2cc87c7005a00c400a81fd062900e603e800d003200e4406806304d60a245228da1171d00e60068a4e806b24ac6de81968033006419e8035001a0bdc1798540806b01f4158802b17ae01f4158800d149e00d45f2807d00320cf4158800d11e2084c17882f51ef604743b2403580fa0ac45f28019000601dc07c833d062201f4158800d0056367401a821305e20bd47bd8765057a00cc1c684671a4a363c02383690dfa06f201ac897114236a40728864803301f4158800d006a0064006802b1b3a01f47a280391aea00b425d81d520ae18143048d3720663edc78181971f7e0c0c7d04039801a00ac18a8041125611946e080dd006100d603e82b1001a2eb419b83351126006444b800d0056367444c807d10ae3d142cc80570b96060c170401988aa09ac6d08542801b170403e8019006a02747b8800d19861cdc29a8218806b0064006807d0b82174c0598599011e00d400d8bed1daa34441f785c10ba616640478035027a00ec25e84c100061f5c01c8b0501ba23ac7d78d8c8073000c09684fd042a0b2201ac1530b1d0066711808b001a006436c833d08f90066006833d0072006402b807d1ee20904006802b02ce080200cc07d0072006425e808b001a000c01a8f490db200f43bd82cb046d00d603e800d0072006425e803d0006022c056807d0032022441780dd000600342e087c5059613b437b904d0b6a00d43eb403d800605643ab40198132006201cc5c10ba6350c7118599001a01f401581dd013a000c06883fb044a34dc3bd401980fe0272006c07d001a000c04e8e23097a130400c803d0072362c07c8033174100f6711807d001a) (q (ReplayFast.packedGroup 6 0x30ac0448669011e132c0d18bcd053610ec5b6400b81661cdc0c480230cd2005c0c2859900063a6c36c800b07022d840168ff107dd002e05985991a2a008c0c48669002e34ac0648174800b008c00380b3002e000c039812f026200c401980050c06002c2cc81891a2a34ac1c08c53068214ec833400b8046001400180730c0604c4055800b024e351c015400b804600140018073025e00840058ab70c06237c0b14021800a01cc0118603006600c40598021006a397c0a788de806b000c09780070262029c0898035000604c409386030156192401540358866180c001830708160a8c40183be8043008c0018073025e001c09880a7022600c401081270046000c01980050c0600d42f485e1056500d6002800300e6008c3018131015600ae331872f0cc900860018073025e04c405380b3002e397c526806b103a00e2002c0330062000c0398131025e029c01180070166005c015800508d62d2403484f3149a18340b880210226061440e8cb9006a00e61f481348057000c039812f000e04c40538023024e00ac08980b30b320c540268cb919dd00d62198c488067000c0398131004602cc01980350b32049c0f14035800604c4059800508d62d2453e860d02e100ce3bb80228063000c0398131004602cc0138599024e00c42378a7d1a420c52018c0730046009c05980310b82000c09880ab002e04bc03280070b3206bc09f85b48063000c0988027024e02cc2cc812f014e001c7478ad10062013432883148063001c00b81b108662a14001830719521014700821e804f000c0978131014e001c7478ad10166009c0c48d15036a293415f846b0ca2419c3344027800604bc00380650166005c54280311cbd008e0018027026204bc0118b4b143600d40e181c915962b44555402d857e097c74d40278006113c059802589720002011c003089e02cc25a80008037000c23e400f800620f415f8236800f001c0598189020e0002003c00f0ba2344400d8017020a02cc3538d6d01fa001c04782b107de1a3c08382df098611e408c8d370fa5001e6b6843d016604143538003004604c4083857515a2068436f82171a6e350435080b3000604c401181071f8e19a46b680f3002e061435390ad02b6039c0c8898f01aa001a00dc0b309c603d4730808f0411003e2e980b303aa009462f8025001e006c0088003004e04c4077841d069e16cc21e805e804f009400780f5003602cc39b802709b2193c8034027801e174c0088177001e03d41a780b30d4e005c10d840107de16d48178518804b02cc39b86a7002e000c01282b51a2235b40f581b301fa14b44d383ab0d5e42842ec86a11f4604c2012c0b30e6e174c08286a7002e0ad468885b508b241dc0d9402382c602cc3538e23029e3a9a000c0271596000401a8023004a2c92013c023006a00040138033005a2c92019c0b3011e005c3538d2b01e100b65a581cb155500960e28b4a80470094059800100463bfc261801707e20fbc1a69011086e237c71185d70c1a18545128af5000630d411a8b4e804b02cc00080231dfe130c00186d911be18343bd4023804600045a54023802e008c57a86091a3600b480883ee8047009401380170072008c1d583ee8047009c0128039006602cc25f808f167e005c001802317622f1c30d85270a4a147455a82d71789008e59f802500b602cc00b82630076008a01ccb3f00b602cc30f803309021e143a184bf006a000c01c85910c362ec4573826304ed00e60198b3f006a164402d80b30c3e12043c087b5097e00e406f8c088073016c059861f09021e043da84bf0006346c2f9803f0716008c1318bb1006e1182019c58b0069009658180b3004e022401a8001002e000c12f9089057e0e6c6c9862719d215f42ab8af51a420fc475790110b520dc40128b4b037e2b6c57482ab132100960018ac11321008e30f838e8003008c50d80170002076400b82b0800302cc01c84c1011e00942cc80f50002000c5658b15169a0a141f18096800302cc2cc80250072023c07a803d002e00cc59283f11596025c1a684c1169a000c58a86810a2a0cbc21b8b4f0db20b2400087ad1a8a254201ec0b3164a13040018c35169a09bc57a825f013e0512019c0b30982000c5928b15169a0e945a986bd16aa1b6428a4025804a2c9414e8038804b02cc0118b3f002e000c01284c119d6369c019803d0a2500ce00b80b31b4e13040018033007b04c401e8fd08067005c05984c119d628dc25d8a5700062bd40cd812303a204bc5688a0100661cfc678803b87160fba019c6010f6a334c7468460804b02cc59f802515ea166400b80031b4e009c04784bd006606c41c583a7046e0fc458a8b3516062d341ad803701ae33c2019c0f506fd009e0118a1a804b02cc2cc80170006369c01281310112023c25e81530ba235c416484fd027e07541b7805e804b005c6d380b303aa0ddc0218ca3174a09142ec8d79020a15cc7d24023967e02cc0018073006600d4012812f0262008c0138315007608540ea804519463702013c00300e604c40598599002e33ac01380431b2a3f446d38ca2804f01cc0018131025e2c0c30f822300ca02d407980550166005c08a90430a26020c01386fb0df20e2c088836b0366093c240847f0266172c37284d1052e02943d085070cda0b6a011c023159500960118acb0066) (ReplayFast.packedGroup 6 0x4c00a8181000600fc1068acb00f62a2a00ac02511ce00940c28003007e173c106842b005e012400a88c2804f170c0bc402380ea286a005c003007e173c1f1802f1879000e001820d1226009447889d708560f8c043808300ae1d9c03087290b32008c005806f00ee083a011c9d70006244c01288f107c6020c3b687d50ece1d64036842b004e2634011905113920d140bf83950d5225dc2818cee810f0f8c017812880ef0f8c03b81c31519009e154800313ae244c209802f20fa00943b688f10faa3c2c1f1805700c2009c012818902da06443348687165619b47a083ec804f275c2098003122600944788f0b00ae01842cc82a913da021c0138c76810f000c489802511e2275c2098f0b00ae01842cc82a91c460642030c02f000a001c4f640278ba6170433440038006275c215806113cd000e71180ff11e2009c2cc80570b3a000c2a389d4804f388c07f802701fe23c2021c415008500363908044800f001c0064005800a003200fc01f00190216066800c810737f40064001800202fa040c11f001901fe19b800c80f700041ff407980f2003203bc1cd001901d60008e2080e71974006407180021562037c26d001901b6000902a80d73e1c006406980023c62033ca27001901960008f9c80af000402b40638fb20032030c75f0019017e0008c4280bb0004738405ba186003202cc0011fa901567c5800c80a73cdc0064051816e0032026cdc90019012e767800c8093216400640478f860032022c4ef0019010e62c800c808302ec006403f81ee003201ec0bd001900ee08d800c807301d4006403580020432019c001067d00c6198800c805f0ce4006402d90460cf2015c0ff1dfd009e006800100f2027450d4015801a01cc00a807a801b00342d7402398ea031a006c00d00430774653400d80022294006851d004100360068427004d0036000800d032a008c44a4027800200e400640238002003472488a70d5635b40798d1102fa0f3401384150056223c01187cd1bc100ae00087f5041a228c01a8032804700041e6888f01f6008c33988a2804f00041498866801b0004149800d0002219a006c001001a227c7eb8889006221cc015841d004e015c6878895079a3e043b4876d0ed61c843a287d50bda10940a18881066a18ec0178689009219b464e8cef005a1aa445286d10d3642e2017c001111e003419e8881027218ec125822e804f0004215800d113e3f5c4448415085e22541a683e7086e057407d84450ece1da439487211d6610940be8143076a0ee47a4802680570004439802b111e4164451402b800222444398b970ed21c847e288a5001a227c212814308560f5c3fc80b901821dac2f6876d0faa1d143b387290fe6105407f81b911020cd431d86890cda33bc354802b0da2143c1ae88a7051e0ebc75981a900a200ba01ac0011de22ffc0be88a70b96000401d82e1114900ce00088808063000400680b5113e00c401e80330ff20f3401d403380020a4c42f8195006500c6000800d052603b4018841d1fd603a401f834d07ce00d201fc001007e10ac14980b50067218c1e68032807f0004215800d006202d444f8ba70ff20cd41e6887b0002003414980ed078210747f580e9069a00d6764849e80670004006889f0ff2219a018c001052602d401a803d00620cd4019403d884e00ee00088730073065444a403380020a4c0068033113d00d60008293001a227c2158031066a00ce5d3886680630004006889f10c2211c43c402d8002220419e83e10c763ddc395868880430004006889f030a0f8c016842b0042111c3b687d500620a640c5844314b622444038b34806300040068185005a00841f184470ece1ca45ed8057113e16e42cc8031112a1adc7a0866d000200340c2872917b6015c44f85ab114500c60008f11114500860008020805b00044398001001a06140168001006220c44444031800200340c283e3113e0aa4197865b006206dc33483fd1ada1a943488bcf17ee3f54802901107d900c6000800d113e3f5c433400d9c460774000800d111203942d780ff10ba2294016c8671c52008619a8880801b00042d780ff001a2174197858107c6111c3b6876b0faa17b4010800107c6111c3b5871b114a38a44338d1107fa05f44268890804300042ca859d114e09746ef81a8801b00042d7800d1112104c07f802d10ba3c2c0aa8056801b00044398001006616bc018842b001a219c20a90a31e160084452400d80020a6c21d80c7083e1a7c00688808067000407f885c8063000407f885d00020f8c016888f102a228a016c00110e500ae2df8270805300dc09b402781fe07ba012c0010525008e1fc82e48043165402b401b82921c5a00bc3cf0141003e80d8b26801700040874007800216540dc8079034e0974029864514d500161f184470eda1dac3c4871b0bda164403c825d03a602c436b40038b9a06042c581490b7605a41f980291f2a1b0408440018006000423e80b3004a0012000c0070002000c0d5806e800b001450d4007816616646958d150312008c00380170006002c007812f004e0d041c0400f804602cc2cc8259001e166430184b91a79003e059800b004606246158d1d0035002e01180b30312373c3348017030a16646958d150016009c08c80211106194430780c9001e105a010c0b30046166400580270312))) (q (q (ReplayFast.packedGroup 5 0x4400783e3000e001448280830eda1c2c0188b15006610e4005821d1c4603cc000803a8017001400389050062003c48a8b1507c6020c3b3879d0166166402b80330872086c10e817d00b2244c76585cb17f9001600a83e3000a002c228801e80171c6c3b58082800b0014006800b002a0f8c003883101061dac38d843d043605f403589008017001c4188005002a0f8c041818900ae143448981070b96001c41887670f3a3f94485876b0e3600541f18dc700162cfc0be8147212215a2007c0071219002e21a821d083a31d4032829e800b001c418801507c600bc48a8591001600142cc81b9001d005600388311219002e02b8831000e002c21a8dc7043a0054352886f1a1210741a69001002e36141d38ce700ba1134481815f00cd005e41881b900be017200acdc702fa10d47b0858b106206e400a841d069a005c1d390011a8a01fc1e0841d000e06e40a1805f00e20dd40e7805d0e3630ac690876b1422111c47f4017869a3ef480440159062001c13981b907e22034597400b906206e468882b5036604f40058f470d4a001c0dc827307da234c597400b8372344476c82b5006a35b2003c0b30d4e002c01783e31b52020c3b585ed002e1aa400380150da9001e00583e301061da43908053005e36a44f4858b00ae02cc00583e301061db4385802f000e3b8402780b50045005e001800b07c6020c3b687d5005e36a44a48ecb0cda1a2400ac63b12f1002e05986a700fe02cc00589d90312000c49e81f507b207e4392870b0029002e003800b00060a6c034893c8017015c005802113b1002e2c58007119e26bc53c89bf07a241d40c186ab07e6006a003c0270d4e002c4c380310082009c12e81a700f20204003870900ae1e1c00b89d6804f000c013800b127a27642dd8f23008d009e005898680470204006c58b0312015a005c00307c600bc6d4800d1292020c005876d0e16010400acd6d01e600ea006c3e3010600bc3b6870b0016010435380808017000c7f783e301061da43908045005e36a40dc898f1252262c00685810b16069c02b84630b2e3ed47d589850e460c340058bd300522bd2006c6a707c6020c3b585ed0e361db43c4825d00f2007c00380a10daa158c02b400b884e1f445bb8769016a1d4c3fe855e8007000c00a81b9007e0834005800d000600540dc803f041a01e40118a8a801b0624545805700f641e2005c015001600344e94015802a000c01f85cf00860034473807d13a5003600a8003007a0214013867d00b6013438383f30019009e00a8003007e173c0318deb07e61e84398804a802b00540018027005e01cc1f08902804f243400ac025004e) (ReplayFast.packedGroup 3 0x40ca8002800b03fc000c00300020242001c003127a00040018005004a22ca002c00311f6001403e8003000222ca002c003128a014c390876911f100060108003000e00044a48009000a000c2c888fb0032000c1f180830ed61c6c02a89248013000c0008949000e3d2c49e80030b220f8c00485b9001624c40178083029602cc369876901a6073c35487a502fa41c429780130a1616642bd400b800623ea004c00307c616440178083178602cc3b4876b0e8e1d4c3d2871b0bda1b5c40889310c6a18dc0a5817b052a10441b081d306920d2c49f803700721dd43be80090f921bb4428865900a10016001893d0003)) (q (ReplayFast.packedGroup 1 0x2002c00300fe001402b843d1ada0ad400386a90dbe35bc00e82f90679001e5aa80b3000e3b9c68d800300020024083802b0059002603f8b14800f) (ReplayFast.packedGroup 0 0x280031c92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23480 : (runProg 6 (evenMask 217) (s23480,get4 s23480 0) p23480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h62 h64 h80 h84 h96 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have u112 := (R u128 (R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126) 128)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have good : Claims4 f s23480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4113 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,(R (R Z6756 u40 40) u104 104),Z714,Z714⟩,⟨(R u93 Z1484 93),Z7736,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2532 49)⟩,⟨⟨Z163,(R (R (R Z4797 u62 62) u84 84) u126 126),Z163,Z163⟩,⟨Z1005,(R (R Z6942 u16 16) u80 80),Z1005,Z1005⟩,Z1789,(R u56 Z2853 56)⟩,⟨⟨Z331,(R Z5081 u84 84),Z331,Z331⟩,⟨Z1192,(R (R Z7412 u16 16) u80 80),Z1192,Z1192⟩,Z1996,Z3370⟩,⟨⟨Z519,(R Z5432 u96 96),Z519,Z519⟩,⟨Z1355,Z7525,Z1355,Z1355⟩,Z2242,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4378 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z6788 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z7798 u40 40) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u1 Z195 1),(R Z4876 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R (R Z7180 u40 40) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1832,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z380,(R Z5201 u84 84),Z380,Z380⟩,⟨Z1209,(R (R Z7434 u16 16) u80 80),Z1209,Z1209⟩,Z2140,Z3452⟩,⟨⟨Z551,(R (R (R Z5564 u62 62) u103 103) u126 126),Z551,Z551⟩,⟨Z1391,(R (R Z7606 u40 40) u104 104),Z1391,Z1391⟩,Z2283,Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4627 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z6819,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1628 u64 64),Z7840,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z265,(R Z4946 u84 84),Z265,Z265⟩,⟨Z1134,(R (R Z7267 u40 40) u104 104),Z1134,Z1134⟩,Z1864,(R u60 Z3056 60)⟩,⟨⟨(R Z455 u77 77),(R (R Z5275 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z7454 u16 16) u80 80),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,Z2175,Z3505⟩,⟨⟨Z573,Z5666,Z573,Z573⟩,⟨Z1413,(R (R Z7662 u40 40) u104 104),Z1413,Z1413⟩,(R u112 (R u109 Z2357 109) 112),Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4752 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R (R Z6848 u40 40) u104 104),Z988,Z988⟩,Z1736,Z2779⟩,⟨⟨Z291,(R (R Z5000 u62 62) u126 126),Z291,Z291⟩,⟨Z1170,Z7346,Z1170,Z1170⟩,(R Z1946 u40 40),Z3317⟩,⟨⟨Z498,(R (R Z5352 u84 84) u96 96),Z498,Z498⟩,⟨Z1333,(R (R Z7477 u16 16) u80 80),Z1333,Z1333⟩,Z2199,Z3579⟩,⟨⟨Z605,(R (R Z5772 u62 62) u126 126),Z605,Z605⟩,⟨(R u60 Z1431 60),(R (R Z7706 u40 40) u104 104),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2511 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4162,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z6769,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z7746 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z174,(R (R Z4811 u62 62) u126 126),Z174,Z174⟩,⟨Z1009,(R (R Z7053 u16 16) u80 80),Z1009,Z1009⟩,(R Z1812 u103 103),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨Z343,(R (R Z5125 u62 62) u126 126),Z343,Z343⟩,⟨Z1197,(R (R Z7418 u16 16) u80 80),Z1197,Z1197⟩,(R Z2002 u40 40),Z3394⟩,⟨⟨Z531,(R (R Z5471 u62 62) u126 126),Z531,Z531⟩,⟨Z1359,Z7555,Z1359,Z1359⟩,(R u60 Z2250 60),Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4462 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6794,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z7803 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4919 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R Z7192 u16 16) u80 80),Z1095,Z1095⟩,(R Z1839 u40 40),Z2999⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5220 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1213,(R (R Z7438 u16 16) u80 80),Z1213,Z1213⟩,Z2152,Z3460⟩,⟨⟨Z557,Z5588,Z557,Z557⟩,⟨Z1395,Z7620,Z1395,Z1395⟩,(R u45 Z2298 45),Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4667 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z6823,Z934,Z934⟩,(R (R Z1632 u16 16) u64 64),(R u113 Z2708 113)⟩,⟨⟨Z276,Z4956,Z276,Z276⟩,⟨Z1139,(R (R Z7298 u16 16) u80 80),Z1139,Z1139⟩,(R Z1869 u104 104),(R u60 Z3066 60)⟩,⟨⟨Z472,(R (R Z5296 u62 62) u126 126),Z472,Z472⟩,⟨(R u29 Z1260 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2179,Z3531⟩,⟨⟨Z580,(R (R (R Z5685 u62 62) u103 103) u126 126),Z580,Z580⟩,⟨Z1418,Z7667,Z1418,Z1418⟩,(R u109 Z2364 109),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4768 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R (R Z6857 u40 40) u104 104),Z993,Z993⟩,Z1753,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z295,(R Z5013 u103 103),Z295,Z295⟩,⟨Z1175,(R (R Z7372 u40 40) u104 104),Z1175,Z1175⟩,Z1956,Z3322⟩,⟨⟨Z502,(R (R Z5366 u84 84) u96 96),Z502,Z502⟩,⟨Z1341,(R (R Z7484 u16 16) u80 80),Z1341,Z1341⟩,Z2212,Z3615⟩,⟨⟨(R Z612 u80 80),(R (R Z5800 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z7710 u40 40) u104 104),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R u113 Z2515 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4245 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z6779 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z7770 u40 40) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113)⟩,⟨⟨Z182,(R (R Z4836 u62 62) u126 126),Z182,Z182⟩,⟨Z1042,Z7089,Z1042,Z1042⟩,(R Z1817 u103 103),(R u113 Z2927 113)⟩,⟨⟨(R Z351 u103 103),(R (R Z5163 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1201,(R (R Z7424 u16 16) u80 80),Z1201,Z1201⟩,(R u109 Z2115 109),Z3413⟩,⟨⟨Z542,(R (R Z5497 u62 62) u126 126),Z542,Z542⟩,⟨Z1381,Z7572,Z1381,Z1381⟩,(R u60 Z2258 60),Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4507 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z6803,Z894,Z894⟩,⟨(R u29 Z1567 29),(R (R Z7808 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z239 65),(R Z4929 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1119,(R (R Z7197 u16 16) u80 80),Z1119,Z1119⟩,Z1847,Z3041⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5245 u62 62) u126 126),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u56 Z1217 56),(R (R Z7442 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2160,Z3467⟩,⟨⟨Z561,(R (R Z5615 u62 62) u126 126),Z561,Z561⟩,⟨Z1403,(R (R Z7644 u40 40) u104 104),Z1403,Z1403⟩,(R u109 Z2315 109),Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4735 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,Z6832,Z960,Z960⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2720 113)⟩,⟨⟨Z283,(R (R Z4977 u62 62) u126 126),Z283,Z283⟩,⟨Z1144,(R (R Z7303 u16 16) u80 80),Z1144,Z1144⟩,(R u45 Z1886 45),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z486,(R Z5321 u84 84),Z486,Z486⟩,⟨(R u93 Z1287 93),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2184,Z3563⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5715 u62 62) u96 96) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),Z7688,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u128 (R u112 Z2473 112) 128),Z3827⟩⟩,⟨⟨⟨Z139,Z4775,Z139,Z139⟩,⟨Z997,Z6871,Z997,Z997⟩,Z1759,(R u56 Z2794 56)⟩,⟨⟨Z299,(R (R (R Z5034 u62 62) u103 103) u126 126),Z299,Z299⟩,⟨Z1180,(R (R Z7401 u16 16) u80 80),Z1180,Z1180⟩,Z1968,Z3335⟩,⟨⟨Z506,(R (R Z5382 u84 84) u103 103),Z506,Z506⟩,⟨Z1345,Z7495,Z1345,Z1345⟩,Z2224,Z3619⟩,⟨⟨(R Z616 u80 80),(R (R Z5841 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z7716,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u113 Z2521 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R Z6783 u16 16) u80 80),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u29 Z1506 29),Z7779,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z190 u84 84),(R Z4852 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u29 Z1057 29),(R (R Z7120 u40 40) u104 104),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1822,(R Z2942 u125 125)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5194 u84 84),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u56 Z1205 56),(R (R Z7428 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u109 Z2128 109),Z3433⟩,⟨⟨Z546,(R (R (R Z5540 u62 62) u96 96) u126 126),Z546,Z546⟩,⟨Z1385,Z7582,Z1385,Z1385⟩,(R u112 Z2273 112),Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4583 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z6811,Z907,Z907⟩,⟨(R u93 Z1593 93),Z7821,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z256,(R Z4939 u84 84),Z256,Z256⟩,⟨Z1127,Z7241,Z1127,Z1127⟩,Z1854,Z3045⟩,⟨⟨(R u65 Z440 65),(R Z5261 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1221 56),(R (R Z7447 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2166,Z3495⟩,⟨⟨Z565,(R (R Z5641 u62 62) u126 126),Z565,Z565⟩,⟨Z1409,Z7653,Z1409,Z1409⟩,(R u45 Z2334 45),Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4743 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z6841,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u113 (R u65 Z1705 65) 113),(R u56 Z2738 56)⟩,⟨⟨Z287,Z4985,Z287,Z287⟩,⟨Z1148,Z7326,Z1148,Z1148⟩,(R Z1920 u103 103),(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z492,(R Z5340 u84 84),Z492,Z492⟩,⟨Z1304,(R (R Z7469 u16 16) u80 80),Z1304,Z1304⟩,Z2188,Z3572⟩,⟨⟨Z595,(R (R (R Z5736 u62 62) u96 96) u126 126),Z595,Z595⟩,⟨Z1427,Z7698,Z1427,Z1427⟩,(R u113 Z2507 113),Z3831⟩⟩,⟨⟨⟨Z159,(R Z4786 u84 84),Z159,Z159⟩,⟨Z1001,(R (R Z6937 u16 16) u80 80),Z1001,Z1001⟩,Z1763,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z310,Z5064,Z310,Z310⟩,⟨Z1184,(R (R Z7405 u16 16) u80 80),Z1184,Z1184⟩,(R Z1972 u104 104),Z3351⟩,⟨⟨Z510,(R (R (R Z5401 u62 62) u84 84) u126 126),Z510,Z510⟩,⟨Z1349,Z7507,Z1349,Z1349⟩,(R Z2237 u111 111),Z3635⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z6742,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),Z7730,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2526 49),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4114 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z715,Z6757,Z715,Z715⟩,⟨(R u93 Z1485 93),(R (R Z7741 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2549 113)⟩,⟨⟨Z164,Z4799,Z164,Z164⟩,⟨Z1006,(R (R Z6984 u40 40) u104 104),Z1006,Z1006⟩,Z1799,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z332,(R (R (R Z5086 u62 62) u84 84) u126 126),Z332,Z332⟩,⟨Z1193,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z1193,Z1193⟩,(R Z1998 u40 40),Z3375⟩,⟨⟨Z522,(R (R Z5441 u62 62) u126 126),Z522,Z522⟩,⟨Z1356,Z7546,Z1356,Z1356⟩,Z2244,Z3649⟩⟩,⟨⟨⟨Z35,(R (R Z4414 u62 62) u126 126),Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z6790 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z7799 u40 40) u104 104),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4881 u62 62) u103 103) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),Z7181,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1833,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z382,(R Z5202 u84 84),Z382,Z382⟩,⟨(R u56 Z1210 56),(R (R Z7435 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2144,Z3454⟩,⟨⟨Z554,(R (R Z5570 u62 62) u126 126),Z554,Z554⟩,⟨Z1392,(R (R Z7610 u40 40) u104 104),Z1392,Z1392⟩,(R u112 Z2286 112),Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4642 u62 62) u103 103) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),Z6820,(R Z931 u84 84),(R Z931 u84 84)⟩,(R (R Z1629 u16 16) u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z267,(R (R (R Z4950 u62 62) u84 84) u126 126),Z267,Z267⟩,⟨Z1135,(R (R Z7269 u40 40) u104 104),Z1135,Z1135⟩,(R Z1865 u104 104),(R u60 Z3060 60)⟩,⟨⟨Z459,Z5278,Z459,Z459⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z7455 u16 16) u80 80),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,Z2176,Z3506⟩,⟨⟨Z574,(R (R Z5670 u62 62) u126 126),Z574,Z574⟩,⟨Z1414,(R (R Z7663 u40 40) u104 104),Z1414,Z1414⟩,(R u112 (R u109 Z2359 109) 112),Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,Z6849,Z990,Z990⟩,Z1749,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z292,(R Z5002 u96 96),Z292,Z292⟩,⟨Z1171,Z7350,Z1171,Z1171⟩,(R Z1947 u40 40),Z3318⟩,⟨⟨Z499,(R (R (R Z5361 u62 62) u84 84) u126 126),Z499,Z499⟩,⟨Z1335,(R (R Z7479 u16 16) u80 80),Z1335,Z1335⟩,Z2209,Z3589⟩,⟨⟨Z606,(R (R Z5777 u62 62) u126 126),Z606,Z606⟩,⟨(R u60 Z1432 60),(R (R Z7707 u40 40) u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2512 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4182 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z6771 u40 40) u104 104),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z7748,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z176,(R Z4815 u96 96),Z176,Z176⟩,⟨Z1011,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z1011,Z1011⟩,(R Z1813 u103 103),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨⟨(R Z348 u103 103),(R (R Z5136 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1198,(R (R Z7419 u16 16) u80 80),Z1198,Z1198⟩,Z2083,Z3395⟩,⟨⟨Z534,(R (R Z5479 u62 62) u126 126),Z534,Z534⟩,⟨Z1360,Z7567,Z1360,Z1360⟩,(R u60 Z2252 60),Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4463 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6795,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z7804 u40 40) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z227 65),(R Z4921 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z1108,Z1108⟩,(R Z1843 u40 40),(R u60 Z3009 60)⟩,⟨⟨(R Z402 u104 104),(R Z5224 u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u56 Z1214 56),(R (R Z7439 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2156,Z3462⟩,⟨⟨Z558,(R (R Z5596 u62 62) u126 126),Z558,Z558⟩,⟨Z1396,Z7621,Z1396,Z1396⟩,(R u45 Z2299 45),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4686 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,Z6829,Z941,Z941⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2713 113)⟩,⟨⟨Z277,(R (R Z4964 u62 62) u126 126),Z277,Z277⟩,⟨Z1140,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z1140,Z1140⟩,(R Z1870 u104 104),(R u60 Z3067 60)⟩,⟨⟨Z475,(R (R Z5301 u62 62) u126 126),Z475,Z475⟩,⟨(R u29 Z1261 29),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2180,Z3536⟩,⟨⟨Z581,(R (R Z5691 u62 62) u126 126),Z581,Z581⟩,⟨Z1419,Z7668,Z1419,Z1419⟩,(R u45 Z2393 45),Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,Z6863,Z994,Z994⟩,Z1755,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z296,Z5015,Z296,Z296⟩,⟨Z1177,(R (R Z7398 u16 16) u80 80),Z1177,Z1177⟩,Z1957,Z3326⟩,⟨⟨Z503,(R (R Z5367 u84 84) u96 96),Z503,Z503⟩,⟨Z1342,Z7489,Z1342,Z1342⟩,Z2217,Z3616⟩,⟨⟨(R Z613 u80 80),(R (R Z5805 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z7712,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R u113 Z2517 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4246 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z6780 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7773 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113)⟩,⟨⟨Z185,(R Z4838 u96 96),Z185,Z185⟩,⟨(R u29 Z1044 29),Z7101,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1818,(R u113 Z2928 113)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5170 u62 62) u103 103) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1202,(R (R Z7425 u16 16) u80 80),Z1202,Z1202⟩,(R u109 Z2116 109),Z3424⟩,⟨⟨Z543,(R (R Z5519 u62 62) u126 126),Z543,Z543⟩,⟨Z1382,Z7575,Z1382,Z1382⟩,(R u60 Z2262 60),Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4546 u62 62) u96 96) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,Z6806,Z904,Z904⟩,⟨(R u93 Z1590 93),Z7818,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628⟩,⟨⟨(R Z244 u77 77),(R (R Z4935 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1122,(R (R Z7199 u16 16) u80 80),Z1122,Z1122⟩,Z1848,(R u127 Z3042 127)⟩,⟨⟨Z406,(R Z5247 u96 96),Z406,Z406⟩,⟨Z1218,(R (R Z7444 u16 16) u80 80),Z1218,Z1218⟩,Z2162,Z3488⟩,⟨⟨Z562,(R (R Z5623 u62 62) u126 126),Z562,Z562⟩,⟨Z1406,Z7645,Z1406,Z1406⟩,(R u109 Z2322 109),Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,Z6833,Z962,Z962⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2726 113)⟩,⟨⟨Z284,Z4979,Z284,Z284⟩,⟨Z1145,(R (R Z7304 u16 16) u80 80),Z1145,Z1145⟩,(R u109 Z1905 109),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z488,(R (R (R Z5325 u62 62) u84 84) u126 126),Z488,Z488⟩,⟨(R u93 Z1292 93),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2185,Z3564⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5723 u62 62) u96 96) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,(R (R Z7689 u40 40) u104 104),Z1424,Z1424⟩,(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),Z3828⟩⟩,⟨⟨⟨Z141,(R (R Z4782 u62 62) u126 126),Z141,Z141⟩,⟨Z998,Z6872,Z998,Z998⟩,Z1760,(R u56 Z2797 56)⟩,⟨⟨Z300,(R (R Z5040 u62 62) u126 126),Z300,Z300⟩,⟨Z1181,(R (R Z7402 u16 16) u80 80),Z1181,Z1181⟩,Z1969,Z3337⟩,⟨⟨Z507,(R (R (R Z5388 u62 62) u84 84) u126 126),Z507,Z507⟩,⟨Z1346,Z7498,Z1346,Z1346⟩,Z2225,Z3620⟩,⟨⟨(R Z617 u80 80),(R (R Z6723 u40 40) u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),Z7720,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2522,(R (R Z4041 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4307 u62 62) u84 84) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u29 Z1508 29),Z7782,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4857 u62 62) u96 96) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z7145 u40 40) u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1826,Z2946⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5196 u84 84),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1206,(R (R Z7429 u16 16) u80 80),Z1206,Z1206⟩,Z2133,Z3434⟩,⟨⟨Z547,(R (R Z5549 u62 62) u126 126),Z547,Z547⟩,⟨Z1388,Z7586,Z1388,Z1388⟩,(R u112 Z2275 112),Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4584 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z6812,Z908,Z908⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7823,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z261,(R Z4940 u84 84),Z261,Z261⟩,⟨Z1128,Z7242,Z1128,Z1128⟩,Z1858,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z441 65),(R Z5262 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1230,(R (R Z7448 u16 16) u80 80),Z1230,Z1230⟩,Z2170,Z3496⟩,⟨⟨Z567,(R Z5653 u96 96),Z567,Z567⟩,⟨Z1410,Z7654,Z1410,Z1410⟩,(R u45 Z2336 45),Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4745,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),Z6842,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1712,(R u56 Z2750 56)⟩,⟨⟨Z288,(R (R Z4989 u62 62) u126 126),Z288,Z288⟩,⟨Z1155,(R (R Z7335 u40 40) u104 104),Z1155,Z1155⟩,Z1924,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z495,(R (R Z5341 u84 84) u96 96),Z495,Z495⟩,⟨Z1307,(R (R Z7471 u16 16) u80 80),Z1307,Z1307⟩,Z2189,Z3575⟩,⟨⟨Z599,(R (R (R Z5741 u62 62) u96 96) u126 126),Z599,Z599⟩,⟨(R u60 Z1428 60),Z7699,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2508 113),Z3832⟩⟩,⟨⟨⟨Z160,(R Z4787 u84 84),Z160,Z160⟩,⟨Z1002,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1002,Z1002⟩,Z1765,(R u56 Z2841 56)⟩,⟨⟨Z320,(R (R Z5071 u62 62) u126 126),Z320,Z320⟩,⟨Z1186,(R (R Z7407 u16 16) u80 80),Z1186,Z1186⟩,(R Z1974 u104 104),Z3352⟩,⟨⟨Z511,(R (R (R Z5406 u62 62) u84 84) u126 126),Z511,Z511⟩,⟨Z1352,Z7509,Z1352,Z1352⟩,(R Z2238 u111 111),Z3639⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z6748,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z7733 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2527 49),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4115 u62 62) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z6764 u16 16) u80 80),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z7742 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z165,(R Z4802 u96 96),Z165,Z165⟩,⟨Z1007,(R (R Z7009 u40 40) u104 104),Z1007,Z1007⟩,Z1800,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z334,(R (R Z5100 u62 62) u126 126),Z334,Z334⟩,⟨Z1195,(R (R Z7416 u16 16) u80 80),Z1195,Z1195⟩,(R Z2000 u40 40),Z3392⟩,⟨⟨Z524,(R (R Z5452 u62 62) u126 126),Z524,Z524⟩,⟨Z1357,Z7552,Z1357,Z1357⟩,(R u60 Z2245 60),Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4415 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z6791 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R (R Z7800 u40 40) u104 104),Z1553,Z1553⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z218 u13 13),(R (R Z4887 u62 62) u126 126),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1088 93),(R (R Z7190 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1834,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z385,(R (R (R Z5206 u62 62) u84 84) u126 126),Z385,Z385⟩,⟨(R u56 Z1211 56),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2150,Z3455⟩,⟨⟨Z555,(R (R Z5575 u62 62) u126 126),Z555,Z555⟩,⟨Z1393,Z7612,Z1393,Z1393⟩,(R Z2292 u124 124),Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),(R (R Z6821 u40 40) u104 104),(R Z932 u84 84),(R Z932 u84 84)⟩,(R (R Z1630 u16 16) u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z270,Z4952,Z270,Z270⟩,⟨Z1136,(R (R Z7295 u16 16) u80 80),Z1136,Z1136⟩,(R Z1866 u104 104),(R u60 Z3061 60)⟩,⟨⟨Z460,(R (R Z5283 u62 62) u126 126),Z460,Z460⟩,⟨Z1254,(R (R Z7456 u16 16) u80 80),Z1254,Z1254⟩,Z2177,Z3512⟩,⟨⟨Z575,(R Z5672 u103 103),Z575,Z575⟩,⟨Z1416,(R (R Z7664 u40 40) u104 104),Z1416,Z1416⟩,(R u109 Z2360 109),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4760 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,Z6851,Z991,Z991⟩,Z1750,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z293,(R Z5006 u96 96),Z293,Z293⟩,⟨Z1172,Z7351,Z1172,Z1172⟩,(R Z1948 u40 40),Z3319⟩,⟨⟨Z500,(R (R Z5364 u84 84) u96 96),Z500,Z500⟩,⟨Z1336,(R (R Z7480 u16 16) u80 80),Z1336,Z1336⟩,Z2210,Z3613⟩,⟨⟨Z607,(R Z5789 u103 103),Z607,Z607⟩,⟨(R u60 Z1433 60),(R (R Z7708 u40 40) u104 104),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2513 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4183 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z6772,Z724,Z724⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7749,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2554 113)⟩,⟨⟨Z178,Z4816,Z178,Z178⟩,⟨Z1014,(R (R Z7075 u16 16) u80 80),Z1014,Z1014⟩,(R Z1814 u103 103),(R u49 Z2895 49)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5146 u62 62) u96 96) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1199,(R (R Z7420 u16 16) u80 80),Z1199,Z1199⟩,(R u45 Z2084 45),Z3397⟩,⟨⟨Z539,(R (R (R Z5486 u62 62) u103 103) u126 126),Z539,Z539⟩,⟨Z1369,Z7568,Z1369,Z1369⟩,(R u60 Z2256 60),Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4470 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6799,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z7805 u40 40) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z232 65),Z4923,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z7195 u16 16) u80 80),Z1114,Z1114⟩,(R Z1844 u40 40),(R u127 Z3037 127)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5226,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1215,(R (R Z7440 u16 16) u80 80),Z1215,Z1215⟩,Z2158,Z3463⟩,⟨⟨Z559,(R Z5598 u96 96),Z559,Z559⟩,⟨Z1400,(R (R Z7635 u40 40) u104 104),Z1400,Z1400⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3716⟩⟩,⟨⟨⟨Z87,(R (R Z4687 u62 62) u126 126),Z87,Z87⟩,⟨Z957,Z6830,Z957,Z957⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2714 113)⟩,⟨⟨Z281,(R Z4968 u96 96),Z281,Z281⟩,⟨Z1142,(R (R Z7300 u16 16) u80 80),Z1142,Z1142⟩,Z1871,(R u60 Z3068 60)⟩,⟨⟨Z478,(R Z5313 u84 84),Z478,Z478⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2182,Z3540⟩,⟨⟨Z585,(R (R Z5696 u62 62) u126 126),Z585,Z585⟩,⟨(R u60 Z1420 60),Z7669,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2395 45),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4770,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z6864,Z995,Z995⟩,Z1756,Z2787⟩,⟨⟨Z297,(R (R Z5019 u62 62) u126 126),Z297,Z297⟩,⟨Z1178,(R (R Z7399 u16 16) u80 80),Z1178,Z1178⟩,Z1960,Z3328⟩,⟨⟨Z504,(R (R (R (R Z5371 u62 62) u84 84) u96 96) u126 126),Z504,Z504⟩,⟨Z1343,Z7490,Z1343,Z1343⟩,Z2219,Z3617⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5821 u62 62) u103 103) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z7713,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u113 Z2518 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4247 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,(R (R Z6781 u16 16) u80 80),Z767,Z767⟩,⟨(R u29 Z1503 29),Z7776,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z188 u84 84),(R (R Z4847 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u29 Z1050 29),Z7111,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1820,(R u113 Z2933 113)⟩,⟨⟨Z353,(R (R Z5176 u62 62) u126 126),Z353,Z353⟩,⟨Z1203,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u104 104),Z1203,Z1203⟩,(R u109 Z2121 109),Z3428⟩,⟨⟨Z544,Z5522,Z544,Z544⟩,⟨Z1383,Z7576,Z1383,Z1383⟩,(R u112 Z2269 112),Z3679⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4547 u62 62) u96 96) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,Z6807,Z905,Z905⟩,⟨(R u93 Z1591 93),Z7819,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z247,(R Z4937 u84 84),Z247,Z247⟩,⟨Z1124,(R (R Z7230 u40 40) u104 104),Z1124,Z1124⟩,Z1852,(R u127 Z3043 127)⟩,⟨⟨(R u1 Z408 1),Z5248,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1219 56),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2164,Z3489⟩,⟨⟨Z563,(R (R (R Z5630 u62 62) u103 103) u126 126),Z563,Z563⟩,⟨Z1407,Z7646,Z1407,Z1407⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z6839,Z979,Z979⟩,(R u113 (R u65 Z1701 65) 113),(R Z2731 u125 125)⟩,⟨⟨Z285,(R Z4980 u96 96),Z285,Z285⟩,⟨Z1146,(R (R Z7305 u16 16) u80 80),Z1146,Z1146⟩,(R u109 Z1906 109),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z489,(R (R Z5329 u84 84) u96 96),Z489,Z489⟩,⟨(R u93 Z1293 93),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2186,Z3566⟩,⟨⟨Z593,(R (R Z5725 u96 96) u103 103),Z593,Z593⟩,⟨Z1425,Z7691,Z1425,Z1425⟩,(R u49 Z2505 49),Z3829⟩⟩,⟨⟨⟨Z146,(R Z4784 u84 84),Z146,Z146⟩,⟨Z999,(R (R Z6909 u40 40) u104 104),Z999,Z999⟩,Z1761,(R u127 Z2828 127)⟩,⟨⟨Z308,(R (R Z5045 u62 62) u126 126),Z308,Z308⟩,⟨Z1182,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z1182,Z1182⟩,Z1970,Z3339⟩,⟨⟨Z508,(R (R Z5390 u84 84) u103 103),Z508,Z508⟩,⟨Z1347,Z7501,Z1347,Z1347⟩,Z2235,Z3632⟩,⟨⟨Z671,Z6734,Z671,Z671⟩,⟨(R u29 Z1469 29),Z7721,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2523 49),(R (R Z4042 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4362 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R Z6786 u16 16) u80 80),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1531 93),Z7783,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z192 u84 84),(R (R Z4866 u62 62) u126 126),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1827,(R u60 Z2962 60)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5197 u84 84) u96 96),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1207,(R (R Z7431 u16 16) u80 80),Z1207,Z1207⟩,Z2136,Z3437⟩,⟨⟨Z548,Z5552,Z548,Z548⟩,⟨Z1389,Z7591,Z1389,Z1389⟩,(R u112 Z2279 112),Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4614 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z6815,Z926,Z926⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7824,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u56 Z2647 56)⟩,⟨⟨Z262,(R (R Z4941 u84 84) u96 96),Z262,Z262⟩,⟨Z1132,Z7244,Z1132,Z1132⟩,Z1859,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5266 u62 62) u96 96) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R Z7450 u16 16) u80 80),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,Z2171,Z3498⟩,⟨⟨Z568,(R Z5657 u96 96),Z568,Z568⟩,⟨Z1411,(R (R Z7660 u40 40) u104 104),Z1411,Z1411⟩,(R u45 Z2338 45),Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4749 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z6843,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1723,(R Z2759 u62 62)⟩,⟨⟨Z289,(R Z4991 u96 96),Z289,Z289⟩,⟨Z1161,Z7344,Z1161,Z1161⟩,Z1943,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z496,(R Z5345 u84 84),Z496,Z496⟩,⟨Z1327,(R (R Z7474 u16 16) u80 80),Z1327,Z1327⟩,Z2197,Z3577⟩,⟨⟨Z600,(R (R Z5759 u62 62) u126 126),Z600,Z600⟩,⟨(R u60 Z1429 60),Z7703,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2509 113),Z3854⟩⟩,⟨⟨⟨Z161,(R (R Z4788 u84 84) u96 96),Z161,Z161⟩,⟨Z1003,(R (R Z6940 u16 16) u80 80),Z1003,Z1003⟩,Z1770,(R u56 Z2844 56)⟩,⟨⟨Z328,(R Z5075 u84 84),Z328,Z328⟩,⟨Z1187,(R (R Z7408 u16 16) u80 80),Z1187,Z1187⟩,(R Z1976 u104 104),Z3357⟩,⟨⟨Z512,(R Z5420 u96 96),Z512,Z512⟩,⟨Z1353,Z7516,Z1353,Z1353⟩,(R Z2240 u111 111),Z3641⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z6749 u16 16) u80 80),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),Z7734,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2530 49),(R Z4091 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4138,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z6768,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z7745 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2551 113)⟩,⟨⟨Z172,Z4803,Z172,Z172⟩,⟨Z1008,(R (R Z7010 u40 40) u104 104),Z1008,Z1008⟩,Z1801,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨Z340,(R (R Z5113 u62 62) u126 126),Z340,Z340⟩,⟨Z1196,(R (R Z7417 u16 16) u80 80),Z1196,Z1196⟩,(R Z2001 u40 40),Z3393⟩,⟨⟨Z529,(R (R (R Z5462 u62 62) u96 96) u126 126),Z529,Z529⟩,⟨Z1358,Z7554,Z1358,Z1358⟩,Z2246,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4442,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6793,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z7801 u40 40) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4892 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R (R Z7191 u16 16) u80 80),Z1091,Z1091⟩,Z1838,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z391,Z5213,Z391,Z391⟩,⟨Z1212,(R (R Z7437 u16 16) u80 80),Z1212,Z1212⟩,Z2151,Z3458⟩,⟨⟨Z556,(R Z5587 u96 96),Z556,Z556⟩,⟨Z1394,Z7618,Z1394,Z1394⟩,(R u45 Z2297 45),Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4666 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),Z6822,(R Z933 u84 84),(R Z933 u84 84)⟩,(R (R Z1631 u16 16) u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z275,(R Z4955 u96 96),Z275,Z275⟩,⟨Z1138,(R (R Z7296 u16 16) u80 80),Z1138,Z1138⟩,(R Z1867 u104 104),(R u60 Z3062 60)⟩,⟨⟨Z471,(R (R (R Z5290 u62 62) u103 103) u126 126),Z471,Z471⟩,⟨(R u29 Z1255 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2178,Z3528⟩,⟨⟨Z579,(R (R Z5678 u62 62) u126 126),Z579,Z579⟩,⟨(R u60 Z1417 60),(R (R Z7665 u40 40) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2362 109),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4766 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R Z6856 u40 40) u104 104),Z992,Z992⟩,Z1751,(R Z2783 u120 120)⟩,⟨⟨Z294,(R (R (R Z5010 u62 62) u96 96) u126 126),Z294,Z294⟩,⟨Z1173,(R (R Z7354 u40 40) u104 104),Z1173,Z1173⟩,(R Z1950 u40 40),Z3320⟩,⟨⟨Z501,(R (R (R Z5365 u84 84) u96 96) u103 103),Z501,Z501⟩,⟨Z1337,(R (R Z7481 u16 16) u80 80),Z1337,Z1337⟩,Z2211,Z3614⟩,⟨⟨Z611,(R (R (R Z5794 u62 62) u103 103) u126 126),Z611,Z611⟩,⟨Z1442,(R (R Z7709 u40 40) u104 104),Z1442,Z1442⟩,(R u113 Z2514 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z6773,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1500,(R (R Z7769 u40 40) u104 104),Z1500,Z1500⟩,(R u113 Z2555 113)⟩,⟨⟨Z180,(R (R Z4824 u62 62) u126 126),Z180,Z180⟩,⟨Z1015,Z7082,Z1015,Z1015⟩,Z1815,(R u113 Z2921 113)⟩,⟨⟨(R Z350 u103 103),(R (R Z5155 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1200,(R (R Z7423 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2110 109),Z3399⟩,⟨⟨Z541,(R (R Z5492 u62 62) u126 126),Z541,Z541⟩,⟨Z1380,(R (R Z7570 u40 40) u104 104),Z1380,Z1380⟩,Z2257,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4506 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z6800,Z883,Z883⟩,⟨(R u29 Z1565 29),(R (R Z7806 u40 40) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z233 65),Z4927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1116,(R (R Z7196 u16 16) u80 80),Z1116,Z1116⟩,Z1846,(R u127 Z3038 127)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z5233 u62 62) u126 126),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u56 Z1216 56),(R (R Z7441 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2159,Z3464⟩,⟨⟨Z560,(R (R (R Z5606 u62 62) u96 96) u126 126),Z560,Z560⟩,⟨Z1401,Z7637,Z1401,Z1401⟩,(R u109 Z2314 109),Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4734,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z959,(R (R Z6831 u40 40) u104 104),Z959,Z959⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2719 113)⟩,⟨⟨Z282,(R Z4971 u103 103),Z282,Z282⟩,⟨Z1143,(R (R Z7301 u16 16) u80 80),Z1143,Z1143⟩,(R u45 Z1873 45),(R u60 Z3072 60)⟩,⟨⟨Z483,(R (R Z5316 u84 84) u96 96),Z483,Z483⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2183,Z3543⟩,⟨⟨(R Z588 u16 16),(R Z5711 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),Z7679,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2397 45),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4773 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z6869,Z996,Z996⟩,Z1757,(R u56 Z2791 56)⟩,⟨⟨Z298,(R (R Z5027 u62 62) u126 126),Z298,Z298⟩,⟨Z1179,(R (R Z7400 u16 16) u80 80),Z1179,Z1179⟩,Z1967,Z3333⟩,⟨⟨Z505,(R (R (R Z5380 u62 62) u84 84) u126 126),Z505,Z505⟩,⟨Z1344,Z7494,Z1344,Z1344⟩,Z2223,Z3618⟩,⟨⟨Z615,(R (R (R Z5826 u62 62) u103 103) u126 126),Z615,Z615⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z7715,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R u113 Z2519 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4270 u84 84) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z6782 u16 16) u80 80),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z7777,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2574⟩,⟨⟨Z189,(R (R Z4851 u96 96) u103 103),Z189,Z189⟩,⟨(R u29 Z1056 29),Z7115,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z1821,(R u113 Z2934 113)⟩,⟨⟨Z365,(R (R Z5181 u62 62) u126 126),Z365,Z365⟩,⟨Z1204,(R (R Z7427 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2122 109),Z3432⟩,⟨⟨Z545,(R (R Z5530 u62 62) u126 126),Z545,Z545⟩,⟨Z1384,(R (R Z7580 u40 40) u104 104),Z1384,Z1384⟩,Z2270,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4582 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R (R Z6810 u40 40) u104 104),Z906,Z906⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7820,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z250,(R Z4938 u84 84),Z250,Z250⟩,⟨Z1125,(R (R Z7240 u40 40) u104 104),Z1125,Z1125⟩,Z1853,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5256 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1220 56),(R (R Z7446 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2165,Z3491⟩,⟨⟨Z564,(R (R Z5636 u62 62) u126 126),Z564,Z564⟩,⟨Z1408,(R (R Z7652 u40 40) u104 104),Z1408,Z1408⟩,Z2329,Z3724⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4740 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z6840 u40 40) u104 104),Z980,Z980⟩,(R u113 (R u65 Z1704 65) 113),Z2734⟩,⟨⟨Z286,Z4981,Z286,Z286⟩,⟨Z1147,Z7314,Z1147,Z1147⟩,(R u109 Z1917 109),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z491,(R Z5331 u84 84),Z491,Z491⟩,⟨(R u93 Z1299 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2187,Z3570⟩,⟨⟨Z594,(R (R (R (R Z5730 u62 62) u96 96) u103 103) u126 126),Z594,Z594⟩,⟨(R u60 Z1426 60),(R (R Z7697 u40 40) u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2506 113),Z3830⟩⟩,⟨⟨⟨Z158,(R Z4785 u84 84),Z158,Z158⟩,⟨Z1000,(R (R Z6935 u16 16) u80 80),Z1000,Z1000⟩,Z1762,(R u127 Z2831 127)⟩,⟨⟨Z309,Z5058,Z309,Z309⟩,⟨Z1183,(R (R Z7404 u16 16) u80 80),Z1183,Z1183⟩,(R Z1971 u104 104),Z3341⟩,⟨⟨Z509,(R (R (R (R Z5395 u62 62) u84 84) u103 103) u126 126),Z509,Z509⟩,⟨Z1348,Z7506,Z1348,Z1348⟩,(R Z2236 u111 111),Z3633⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6735,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z7724,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2525 49),(R (R Z4043 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4363 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z776 u77 77) u111 111),(R (R Z6787 u16 16) u80 80),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u93 Z1532 93),(R (R Z7797 u40 40) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z193 u84 84),(R (R Z4874 u62 62) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),Z7177,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1828,Z2992⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5199 u84 84),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u56 Z1208 56),(R (R Z7432 u16 16) u80 80),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2138,Z3451⟩,⟨⟨Z550,(R (R Z5557 u62 62) u126 126),Z550,Z550⟩,⟨Z1390,(R (R Z7605 u40 40) u104 104),Z1390,Z1390⟩,(R u112 Z2281 112),Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4615 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z6818,Z927,Z927⟩,⟨(R Z1627 u16 16),Z7830,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u60 Z2648 60)⟩,⟨⟨Z263,(R (R Z4944 u84 84) u103 103),Z263,Z263⟩,⟨Z1133,Z7245,Z1133,Z1133⟩,Z1860,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z447 65),Z5271,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,Z2174,Z3500⟩,⟨⟨Z569,(R (R (R Z5661 u62 62) u96 96) u126 126),Z569,Z569⟩,⟨Z1412,(R (R Z7661 u40 40) u104 104),Z1412,Z1412⟩,(R u112 (R u109 Z2356 109) 112),Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4751,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z6846,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1735,Z2770⟩,⟨⟨Z290,Z4992,Z290,Z290⟩,⟨Z1169,(R (R Z7345 u40 40) u104 104),Z1169,Z1169⟩,(R Z1945 u40 40),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z497,(R (R (R Z5350 u62 62) u84 84) u126 126),Z497,Z497⟩,⟨Z1330,(R (R Z7476 u16 16) u80 80),Z1330,Z1330⟩,Z2198,Z3578⟩,⟨⟨Z601,(R (R (R Z5766 u62 62) u103 103) u126 126),Z601,Z601⟩,⟨Z1430,(R (R Z7705 u40 40) u104 104),Z1430,Z1430⟩,(R u113 Z2510 113),Z3858⟩⟩,⟨⟨⟨Z162,(R Z4792 u84 84),Z162,Z162⟩,⟨Z1004,(R (R Z6941 u16 16) u80 80),Z1004,Z1004⟩,Z1788,(R u56 Z2847 56)⟩,⟨⟨Z329,(R (R Z5077 u84 84) u96 96),Z329,Z329⟩,⟨Z1190,(R (R Z7411 u16 16) u80 80),Z1190,Z1190⟩,Z1989,Z3359⟩,⟨⟨Z518,(R (R Z5429 u62 62) u126 126),Z518,Z518⟩,⟨Z1354,Z7517,Z1354,Z1354⟩,(R Z2241 u111 111),Z3642⟩,⟨⟨(R Z696 u13 13),Z6753,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7735,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2531 49),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23480 ok23480)
