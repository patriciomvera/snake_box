import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s38553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753462083774) (lf 107762072190996) (lf 57349)) (node (lf 2080579601) (lf 138546787147806) (lf 1153055660595642472) (lf 2080579601)) (node (lf 1548443) (lf 1008906378532012062) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 1098979472403497016) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 9740205143286557491204) (lf 3408175) (lf 7305793448880598712356) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 918844280247222307) (lf 12416491657) (lf 12416491657)) (node (lf 55531042054213) (lf 7084360467899201519662) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 1152999579059339272) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783705509597364358) (lf 3359067) (lf 1153022671488221232) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 7084333429808762830864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1135019264605536332) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 9003074032256896827400) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 79170072240144) (lf 8781587035567761784900) (lf 117110136316053)) (node (lf 134702591025317) (lf 8264925054926368129048) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 792718756500865044) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 7231862345302922264590) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7305649325995941199894) (lf 1597587)) (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 954875276826345502) (lf 499757) (lf 499757)) (node (lf 1007691) (lf 1062958374113345606) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 3522871) (lf 135250937036836) (lf 110511187435657)) (node (lf 11611234443) (lf 1008922871206674499) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 8265105211006091182126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398543) (lf 3228003) (lf 127555160834096) (lf 44533509398543)) (node (lf 4362477615) (lf 7527091316375616405520) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323595) (lf 698139315229851656) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 7305649320498383061004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371463) (lf 810737553325326360) (lf 114362497499206) (lf 47830836371463)) (node (lf 65424633159703) (lf 900803493592891416) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 936833944711200790) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298262528114529304756) (lf 7674674275065304383502) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 1153030366324899862) (lf 10000375941)) (node (lf 15369412773) (lf 918841538447507508) (lf 15369412773) (lf 15369412773)) (node (lf 4228243487) (lf 783720898397323308) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 15838961772) (lf 8389402717) (lf 8389402717))) (node (node (lf 3020038157) (lf 3227973) (lf 7674674288259443916838) (lf 3020038157)) (node (lf 90671650296583557193433100) (lf 7379382255796850196496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9002839845076273135624) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3449251) (lf 8707746009480191049784) (lf 114908697043081)) (node (lf 12953460881) (lf 7822338300747308433424) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 747682759690207244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 7674674273965792755724) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 1134990677303123992) (lf 1153055658313941062) (lf 1677910037)) (node (lf 1515577) (lf 819749693805658142) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 140748495478820) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597305) (lf 127552879132686) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 1153012775078117412) (lf 9597689991)) (node (lf 15503646887) (lf 918839882200670272) (lf 15503646887) (lf 15503646887)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338127) (lf 1099009161364930670) (lf 6510338127) (lf 6510338127))) (node (node (lf 7527046280383705464964) (lf 3440975) (lf 129753513033766) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 963849490866094096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 8560226073697495678984) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 79169333739536) (lf 134152767569976) (lf 1220629)) (node (lf 29140480991253) (lf 918817891967811608) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 738675560569667598) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260282928) (lf 134149814779916) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 101165338640532) (lf 109964249595934) (lf 130857453863016) (lf 101165338640532)) (node (lf 106115288703129) (lf 963865983540641822) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002017000365523092) (lf 891809493645049904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653533) (lf 9002749779680795328532) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138821) (lf 17248821441) (lf 114359142055956) (lf 1138821)) (node (lf 204817) (lf 810742501865848876) (lf 204817) (lf 204817)) (node (lf 1466539) (lf 105558351282206) (lf 1466539) (lf 1466539)) (node (lf 999917328870719638) (lf 936856485035114564) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 9731907719) (lf 3211569) (lf 9002893903664964468772) (lf 9731907719)) (node (lf 15637881009) (lf 1008916280780783688) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 7379562416274619760686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 7674512142180183867400) (lf 843843) (lf 843843))) (node (node (lf 95667176464518) (lf 3490139) (lf 1153029268558086192) (lf 95667176464518)) (node (lf 131403384971431) (lf 7822203192758487072784) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 1135030259721961550) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 6051171644292049518604) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087250813074) (lf 1008895936393117712) (lf 127556503011396) (lf 954862087250813074)) (node (lf 6936804533563976614036) (lf 7822230218754297856024) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 936833944576983060) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 8707601871202370748430) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 6494001593950499291158) (lf 1409359877)) (node (lf 1351717) (lf 864786796906020910) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 116553870327838) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 140750777180230) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3473723) (lf 9003056033251550101540) (lf 1006739467)) (node (lf 15771984011) (lf 1008923977362178134) (lf 15771984011) (lf 15771984011)) (node (lf 47834057990151) (lf 7527136372163099492404) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 7231916385199915925512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288473613) (lf 3285391) (lf 135251742343216) (lf 3288473613)) (node (lf 3288702993) (lf 7527136352371890192400) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 792708309462679560) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 91268860657676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834823) (lf 878307490654584856) (lf 9002947965552190685254) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 918817892102406168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151123) (lf 1098963531296833558) (lf 5839151123) (lf 5839151123)) (node (lf 7986896951) (lf 107761669537806) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 127553416003606) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 761941) (lf 16510050422) (lf 761941) (lf 761941))) (node (node (lf 5167489029) (lf 3211591) (lf 8707745999584586399782) (lf 5167489029)) (node (lf 90673421238057828838834188) (lf 7895891089861657165840) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 8265006136212335362102) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845))) (node (node (lf 936828446616682632) (lf 3219847) (lf 108863999754296) (lf 936828446616682632)) (node (lf 3557187603) (lf 1008885487811280912) (lf 3557187603) (lf 3557187603)) (node (lf 44535523139599) (lf 891797947766325260) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449976937) (lf 107761535320076) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825410071) (lf 95662008287262) (lf 134154378182736) (lf 3825410071)) (node (lf 4362543159) (lf 94563234840606) (lf 4362543159) (lf 4362543159)) (node (lf 12544308434414017740820) (lf 891803996086911014) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105719864) (lf 135249460641806) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 8560081973902582349860) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 954868685058244672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 8265042159511796252716) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6375989279) (lf 140753864188020) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3244369) (lf 17181229094) (lf 1171471)) (node (lf 8707709976289488437388) (lf 6641602564839673528336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 9076734907762302648328) (lf 15638257831) (lf 15638257831))) (node (node (lf 3556974613) (lf 878296495001272336) (lf 9003074058645175894072) (lf 3556974613)) (node (lf 64325255864341) (lf 1008889885857398808) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 882790748645785614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111830139851395719213236274) (lf 9003074034455920082956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269907) (lf 10939383838) (lf 130857722298476) (lf 1269907)) (node (lf 516157) (lf 900818886352863262) (lf 516157) (lf 516157)) (node (lf 47834326425623) (lf 1044931880975925296) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060608667254972) (lf 96766955749396) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 130851816718356) (lf 1138823)) (node (lf 794641) (lf 864785697394393132) (lf 794641) (lf 794641)) (node (lf 1548349) (lf 1135012667535654942) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1062957274601717828) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13490004103) (lf 3424565) (lf 8560181053094384680996) (lf 13490004103)) (node (lf 1044936280432230564) (lf 954875276826345539) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 9298023799943902789678) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 7674521149379438624776) (lf 1990885) (lf 1990885))) (node (node (lf 1140973581) (lf 3408225) (lf 1153030368069730352) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 7084360451406527102992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 90170356359204) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002650696090946486284) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 1134986279256612880) (lf 135253084520516) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8264961083723387158552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 1071941933398343700) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461525) (lf 7231871352502177021966) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 8781442895090918227990) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 918829992434565166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091053) (lf 963886874261880862) (lf 16980091053) (lf 16980091053)) (node (lf 1826971) (lf 1062963871671484496) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3375425) (lf 9003074047650059616292) (lf 13624254603)) (node (lf 26941055131661) (lf 1135030259721961539) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 9298023803242437673012) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435957257) (lf 3482023) (lf 1153049059767681072) (lf 5435957257)) (node (lf 106114751783085) (lf 8265006115321614434320) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301325) (lf 10402988040) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127393965) (lf 7305703363693911605260) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145159) (lf 107212584894488) (lf 129755660517446) (lf 118209782145159)) (node (lf 135801968418967) (lf 1008889885857792024) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 108861181181966) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 17181098006) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 1008906378532012067) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575921) (lf 7822239236948668891180) (lf 4362575921) (lf 4362575921)) (node (lf 15101305045) (lf 1108013062084804712) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787531) (lf 3408201) (lf 1153030367398641702) (lf 112709673787531)) (node (lf 130303739125901) (lf 783705503086919696) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 1008906378532208694) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1153029265873731592) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248239752) (lf 3441021) (lf 8707800052675719594040) (lf 936845489248239752)) (node (lf 12282388627) (lf 9298122862643030704144) (lf 12282388627) (lf 12282388627)) (node (lf 61029271347279) (lf 1044920335097200652) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449944113) (lf 8560181039900245147660) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759285257) (lf 100060054863902) (lf 8781695128555888640080) (lf 31337759285257)) (node (lf 4362543129) (lf 1135001672419213342) (lf 4362543129) (lf 4362543129)) (node (lf 117112149942421) (lf 1062940781927301158) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007723) (lf 1153051256509267982) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355901063) (lf 3309863) (lf 1153018272636338212) (lf 13355901063)) (node (lf 12416589991) (lf 963877535526600768) (lf 12416589991) (lf 12416589991)) (node (lf 614467) (lf 9298077842039919706156) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297))) (node (node (lf 43433863536651) (lf 3490133) (lf 7231952435987167510576) (lf 43433863536651)) (node (lf 26941189316623) (lf 7527046280379342618640) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 8265096213702441074752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704425477) (lf 878300893047848976) (lf 108864805060676) (lf 5704425477)) (node (lf 93091568025198314593337364) (lf 7527046284777389129752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 1044920335231418382) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 6051207674188580175886) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734794252) (lf 116553870237726) (lf 135255903092846) (lf 1279072875734794252)) (node (lf 1007679) (lf 963869282075574302) (lf 1007679) (lf 1007679)) (node (lf 12617996332616565440534) (lf 1107982275759226928) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001663) (lf 1153018271562596372) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1204363) (lf 3293443) (lf 1153055654958497812) (lf 1204363)) (node (lf 6510092305) (lf 918841537910636588) (lf 6510092305) (lf 6510092305)) (node (lf 8389140541) (lf 963880277192015902) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 140750642962500) (lf 1007709) (lf 1007709))) (node (node (lf 10268778629) (lf 3359031) (lf 127554355527716) (lf 10268778629)) (node (lf 1044936280432214152) (lf 117653516173379) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172896167502018) (lf 1008901980485697582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3514795) (lf 8781587024572645507120) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 7822230214356251344912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 129752774959212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 6125057699778824273932) (lf 7315693613) (lf 7315693613))) (node (node (lf 30238650327059) (lf 107212584501272) (lf 9003074065242245660740) (lf 30238650327059)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 792718756635082774) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041812513980628) (lf 7674638246268285353998) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 101165136543766) (lf 9463472261)) (node (lf 12148121765) (lf 1008901980485607470) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 1135024762163740702) (lf 4362592303) (lf 4362592303)) (node (lf 999920077649821850) (lf 1107999867945271376) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7231916401692590342182) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 6420151563962208682000) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 9298077846437966217268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3277175) (lf 1153055656837546032) (lf 114908697059469)) (node (lf 106114751783057) (lf 7896107262643771342864) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886822541) (lf 698136016963354636) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930401964) (lf 8707655913298387664908) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7896026202252887867526) (lf 1008895936929988632) (lf 17181491270) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 8265105198911463276568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1044925283906158628) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 8781587005880947834894) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 12282355879) (lf 900825483422728227) (lf 12282355879) (lf 12282355879)) (node (lf 106115557171377) (lf 7527136367765052981292) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353237) (lf 1071986461941547116) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552868493) (lf 3490125) (lf 9002947947960004640806) (lf 112711552868493)) (node (lf 130304812884133) (lf 900799095143383056) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 7527172407557188288576) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 8707754990291166740488) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3383707) (lf 1153035866164822072) (lf 14161191059)) (node (lf 1482805) (lf 810731499300306968) (lf 1482805) (lf 1482805)) (node (lf 61029271330887) (lf 1107970729880502284) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315529777) (lf 114358605185036) (lf 7315529777) (lf 7315529777))) (node (node (lf 101715094462601) (lf 105557613084702) (lf 1153051260938453072) (lf 101715094462601)) (node (lf 12953526455) (lf 900815587817930782) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 140748629696550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050675216444) (lf 6789140490831622602772) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 40133315338245) (lf 3457325) (lf 8560118002699601379364) (lf 40133315338245)) (node (lf 15637880999) (lf 1008913531800387648) (lf 15637880999) (lf 15637880999)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 6789041405042750504968) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 81605370651179753903570950) (lf 3424599) (lf 8707691961886615994416) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 8264916043329066860560) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 8707908112678497615880) (lf 860261) (lf 860261))) (node (node (lf 117108257235091) (lf 900827137522073616) (lf 1153030369411907652) (lf 117108257235091)) (node (lf 99517816152213) (lf 9297933715856727310360) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 1098963530759962638) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 9076473702282449567758) (lf 2007157) (lf 2007157))) (node (node (lf 253977) (lf 123156241842206) (lf 17181884534) (lf 253977)) (node (lf 11585104751533025017898) (lf 900819985864507422) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 103367511432038389123694614) (lf 936849887965347896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577847487) (lf 8707691946493453205524) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 90119) (lf 135255903944894) (lf 9002893894868871446548) (lf 90119)) (node (lf 4362330137) (lf 138551552344094) (lf 1153055660864077932) (lf 4362330137)) (node (lf 1564851) (lf 1135007169977434142) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 1107986673805738040) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 9740205143287027277830) (lf 3457327) (lf 107763145932836) (lf 9740205143287027277830)) (node (lf 15637880997) (lf 918844288233209928) (lf 15637880997) (lf 15637880997)) (node (lf 46734143692805) (lf 8264952088618760306734) (lf 46734143692805) (lf 46734143692805)) (node (lf 140752589668560) (lf 6493920521460625080328) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 79174434898054) (lf 3391835) (lf 7674728336952530599984) (lf 79174434898054)) (node (lf 91277957943849737030778894) (lf 7379481334988652527632) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772246155) (lf 9298167931624653324364) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 1153051256106614792) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 107212048023568) (lf 9002947964452679057476) (lf 117110136283269)) (node (lf 134702591025301) (lf 9297942723055982067736) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 828747553519894548) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566517) (lf 7305649321597894688782) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 90170020102166) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1008913530458210348) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 963882476215304222) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770111562) (lf 1071965573368102982) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 13490069641) (lf 3359035) (lf 17181212708) (lf 13490069641)) (node (lf 15772000427) (lf 1008922877850550356) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283))) (node (node (lf 1140957193) (lf 3309923) (lf 129754184122416) (lf 1140957193)) (node (lf 3288719377) (lf 7822239221555506102288) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 698140414741495816) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 90169349013516) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47832447049751) (lf 819744752580083736) (lf 8560226107782356140102) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7822320290746845429784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 10403102742) (lf 1728595) (lf 1728595)) (node (lf 1135041811574325428) (lf 101164599672846) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 114359276273686) (lf 11074117765)) (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 7895990184446622285868) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 15973179502) (lf 794717) (lf 794717))) (node (node (lf 5167521805) (lf 3293509) (lf 1153022670817132582) (lf 5167521805)) (node (lf 90673421238059478307651620) (lf 7526956208386795044880) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1153022668803866632) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 3506553) (lf 8781532985775163473976) (lf 114910844559501)) (node (lf 864788446912544912) (lf 8265060158517142978576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 792718755963994124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 8560117989505461846028) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 94568939094046) (lf 127557308317776) (lf 13745439023113)) (node (lf 35737953558581) (lf 864785690750451742) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879364) (lf 792724804284579878) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105818216) (lf 129751902421006) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 15503515783) (lf 918841539252813888) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 9298023798844391161900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338079) (lf 1108016360619688046) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828891648401546) (lf 3457359) (lf 130853024677926) (lf 918828891648401546)) (node (lf 8707655931444491223180) (lf 1008885487810887696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 9298059838636526469184) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463))) (node (node (lf 1677893651) (lf 107212047630352) (lf 135252279214136) (lf 1677893651)) (node (lf 64324987412517) (lf 83568118448152) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364581849158054887438) (lf 747682759824424974) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1657385142991847472) (lf 135249326424076) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 828746454143238280) (lf 112161125400606) (lf 134155988795496) (lf 828746454143238280)) (node (lf 12416622745) (lf 1008901980485435422) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653250196) (lf 936845489918836784) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153060609204256988) (lf 1153011674492731412) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 9002947938064399990804) (lf 1204357)) (node (lf 532505) (lf 878300894926897196) (lf 532505) (lf 532505)) (node (lf 1466523) (lf 954868679756480542) (lf 1466523) (lf 1466523)) (node (lf 1108007568553951382) (lf 13154607172) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 110510650499207) (lf 3244337) (lf 9076680879959936892964) (lf 110510650499207)) (node (lf 15637815433) (lf 112161125417036) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95667109314694) (lf 3539291) (lf 7674737344151785357360) (lf 95667109314694)) (node (lf 131403384971407) (lf 7895990169053459496976) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 9298167936022699835476) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 6789041407241773760524) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230218758660702340) (lf 1008885487811190800) (lf 129755526299716) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 10403086356) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 8781388847497343172622) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 91269531746326) (lf 2483101701)) (node (lf 29140078338053) (lf 864786790463569966) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 117653516173342) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 13959913552) (lf 1810587) (lf 1810587))) (node (node (lf 9814001136676590682123) (lf 3506491) (lf 9076843009546522525732) (lf 9814001136676590682123)) (node (lf 8633859947400709554314) (lf 1135024762163740739) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 864790089736650804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3375473) (lf 17181311024) (lf 5435957261)) (node (lf 4362477585) (lf 864770298527350800) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323589) (lf 882790748243132424) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 9002758782482003574796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118207768879239) (lf 900809545872900120) (lf 9076734941847163109446) (lf 118207768879239)) (node (lf 93696104730989123407757334) (lf 7822338305145354944536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 1107970730551590934) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 8707745986390446866446) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 129752439291926) (lf 13221798021)) (node (lf 1368103) (lf 1135006070465912884) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 7822230229749414133804) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 1062977065811017832) (lf 8389369933) (lf 8389369933))) (node (node (lf 5167751181) (lf 3227975) (lf 1153029267886997542) (lf 5167751181)) (node (lf 90673421238059478307602444) (lf 8264825971336519286800) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 9298023804341949300790) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 8560181064089500958776) (lf 7674638247921714299016)) (node (lf 12282405043) (lf 1134986279256702992) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784583) (lf 936833944040112140) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449976913) (lf 8560172032700990390284) (lf 7449976913) (lf 7449976913))) (node (node (lf 31337759301641) (lf 107214061027358) (lf 135253889826896) (lf 31337759301641)) (node (lf 3825655833) (lf 954857684640038942) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726246480931749908) (lf 936839992360697894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206715971502136) (lf 8781695092272004923406) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 8781442902787499622436) (lf 11208351879)) (node (lf 12416508069) (lf 954868679756505152) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620096901296) (lf 7822338316140471222316) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321431) (lf 140753998405750) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603766799) (lf 3375445) (lf 8781713119864653971494) (lf 25840603766799)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 9298077853035035983936) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1153035862943596552) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704458261) (lf 783715955024183312) (lf 1153051259327840312) (lf 5704458261)) (node (lf 64324987297813) (lf 1134990677302820888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 891797947900542990) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1153051256375050252) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 5235040286) (lf 134156257230956) (lf 1269899)) (node (lf 499755) (lf 918833285130780702) (lf 499755) (lf 499755)) (node (lf 65426781003799) (lf 1062946279485440048) (lf 65426781003799) (lf 65426781003799)) (node (lf 1139544861982818492) (lf 8560081965106489327636) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 134150351650836) (lf 1204359)) (node (lf 794689) (lf 878307491996762156) (lf 794689) (lf 794689)) (node (lf 4362575925) (lf 918844280247222302) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 1071964473856475204) (lf 778333) (lf 778333))) (node (node (lf 84122371432581) (lf 3473717) (lf 8707755005684329529380) (lf 84122371432581)) (node (lf 1044931881714614408) (lf 1008918473160097859) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 8265042160611307880494) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 82472499068936) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854093) (lf 3440993) (lf 114361021104176) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 7379508356586416799760) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 91269867986982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 1152999579327774732) (lf 7315742765) (lf 7315742765))) (node (node (lf 30238650343447) (lf 1135014318145765392) (lf 17181474884) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 7379562404179991855128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912724066449) (lf 1098963531162615828) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461493) (lf 7674593210272011567118) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 9076590800270807924758) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 918841538044854318) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1135012671898681516) (lf 1008922871206674462) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1728715) (lf 1062963869524000848) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3408193) (lf 1153051257985663012) (lf 11476787339)) (node (lf 59926672416811) (lf 1135030264486920288) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 7527172400960118521908) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 8707655911099364409352) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3506545) (lf 8781713125362212110384) (lf 44533509398537)) (node (lf 97318524526737) (lf 9298023783451228373008) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 1044920334828765192) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 7674638245168773726220) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 819738705199775878) (lf 954852741401444376) (lf 130855172161606) (lf 819738705199775878)) (node (lf 135801968320663) (lf 1134990677303214104) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153030365788028942) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 8781695096670051434518) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 1008906383028650038) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362543153) (lf 8264961094718503436332) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 1108013059937321064) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835723) (lf 3375437) (lf 114360350015526) (lf 112711552835723)) (node (lf 130304007577765) (lf 810727101253795856) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 7674737322161552801800) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3473789) (lf 8781587028970692018232) (lf 1204243)) (node (lf 16308953267) (lf 9298167898639304491024) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 1062934733606715404) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449747505) (lf 8707754992490189996044) (lf 7449747505) (lf 7449747505))) (node (node (lf 3825410057) (lf 107214597963806) (lf 9003056057440805912656) (lf 3825410057)) (node (lf 106115288719541) (lf 810743593928343582) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206597) (lf 1071947981182058534) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 7674521155976508391444) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 7231952429390097743908) (lf 13356032135)) (node (lf 11879637129) (lf 1008911876090232867) (lf 11879637129) (lf 11879637129)) (node (lf 680003) (lf 1008900880974069804) (lf 680003) (lf 680003)) (node (lf 6510321745) (lf 76974940848136) (lf 6510321745) (lf 6510321745))) (node (node (lf 43433863536647) (lf 3539285) (lf 7674674293757002055728) (lf 43433863536647)) (node (lf 61026184060967) (lf 774698305979777040) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 9298113881832055013440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 864780748316999696) (lf 8560181070686570725444) (lf 5704687637)) (node (lf 93091568025196665124454420) (lf 774702704026288152) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523155985) (lf 1062934733740933134) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 7231799294908138962958) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563215) (lf 117653516083230) (lf 17181818990) (lf 2080563215)) (node (lf 417835) (lf 1008905279020367902) (lf 417835) (lf 417835)) (node (lf 12618104422856248672278) (lf 140749300785200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248936159) (lf 7674674278363839266836) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 1335435) (lf 3326211) (lf 6125057705276382412822) (lf 1335435)) (node (lf 10625756967207314849808) (lf 94568939372588) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4094074925) (lf 1008916274136809502) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 936857584546742342) (lf 778323) (lf 778323))) (node (node (lf 110511187370117) (lf 3408183) (lf 129753378816036) (lf 110511187370117)) (node (lf 1400875) (lf 123156241842254) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 1135002771931119662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 90169080578056) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3539297) (lf 9002947953457562779696) (lf 44531361898505)) (node (lf 1450033) (lf 8264952072126085890064) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 130852286586990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 47830836371475) (lf 774708756306296856) (lf 1153051260133146692) (lf 47830836371475)) (node (lf 65424767508519) (lf 8265006119719660945432) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912656949392) (lf 828747553654112278) (lf 114912656949392) (lf 114912656949392)) (node (lf 1135041812513980596) (lf 96766553096206) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 9076626829067826954262) (lf 10000343173)) (node (lf 11611185285) (lf 1008913530592428078) (lf 11611185285) (lf 11611185285)) (node (lf 4362592287) (lf 1135030259721961502) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 140751448268880) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3547567) (lf 7674638259462424887334) (lf 1155085)) (node (lf 59927477755949) (lf 6641512492847125954576) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035937878814244998) (lf 1008905279020580916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059465) (lf 3375481) (lf 7674728341350577111096) (lf 114908697059465)) (node (lf 12953460909) (lf 8265042144118633463824) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629901) (lf 698139315498287116) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413527748780) (lf 9002803818478277361676) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963870386017198214) (lf 1008889885857701912) (lf 1153049061244076102) (lf 963870386017198214)) (node (lf 9076626847213796245654) (lf 9298122867041077215256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158341) (lf 1062939682415673380) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913385) (lf 9002947934765865107470) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 91270471270436) (lf 4764852231)) (node (lf 11745419399) (lf 900825489529700416) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 864785691690139692) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980353229) (lf 1099008061853302892) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 3539277) (lf 9076734924254977064998) (lf 112711552835717)) (node (lf 130303739076749) (lf 918813493921300496) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 900825483825446976) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 9002902895471056437256) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 734170311808974864) (lf 127555697705016) (lf 12013723795)) (node (lf 31339638579237) (lf 819738698689265688) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232104501263) (lf 140747891376140) (lf 52232104501263) (lf 52232104501263)) (node (lf 7047094321) (lf 8707800028486463782924) (lf 7047094321) (lf 7047094321))) (node (node (lf 101715094446217) (lf 107215269134366) (lf 1153052360450097232) (lf 101715094446217)) (node (lf 106115288719513) (lf 918829986595848222) (lf 106115288719513) (lf 106115288719513)) (node (lf 990909030104334484) (lf 828759098861748272) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020088513050138345532) (lf 7305649324896429572116) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9739988966106397196292) (lf 3506477) (lf 8707691955289546227748) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 1135012670153392192) (lf 15637733513) (lf 15637733513)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 78074452492296) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81605370723237347941498886) (lf 3473751) (lf 8781478938181588418608) (lf 81605370723237347941498886)) (node (lf 61026049777679) (lf 9297933711458680799248) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 963880277192065096) (lf 5302231115) (lf 5302231115)) (node (lf 860233) (lf 9003056017858387312648) (lf 860233) (lf 860233))) (node (node (lf 117110136283283) (lf 918813493921341456) (lf 114362363281476) (lf 117110136283283)) (node (lf 134702322573477) (lf 7084333434206809341976) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412305) (lf 698140415546802196) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566579) (lf 6125057700878335901710) (lf 8389566579) (lf 8389566579))) (node (node (lf 253969) (lf 123151745310750) (lf 8781713156148537688168) (lf 253969)) (node (lf 1564861) (lf 918834384642424862) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999085790) (lf 9002839851673342902292) (lf 140753999085790) (lf 140753999085790)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17249050849) (lf 7674737328758622568468) (lf 77978150488493595035746308)) (node (lf 4362330129) (lf 783720904101576748) (lf 4362330129) (lf 4362330129)) (node (lf 1564843) (lf 900825483422728222) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 140749837656120) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740205143287027277828) (lf 3506479) (lf 8560172045895129923620) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 109964249645128) (lf 15637717129) (lf 15637717129)) (node (lf 97926090784102505085681668) (lf 819750794927980590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652176) (lf 7231790284410349322248) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 783705509597364358) (lf 3440987) (lf 107763951239216) (lf 783705509597364358)) (node (lf 131403519221903) (lf 7527055287578597376016) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 1135023662652096590) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 1153052355618258952) (lf 16040960235) (lf 16040960235))) (node (node (lf 810731505810817156) (lf 954870333050617872) (lf 9076734940747651481668) (lf 810731505810817156)) (node (lf 103915996881045) (lf 7084360455804573614104) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 882790749048438804) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 90169483231246) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8560027923010472411158) (lf 1089541)) (node (lf 1400995) (lf 1135001675037114412) (lf 1400995) (lf 1400995)) (node (lf 1024061) (lf 1008918473160097822) (lf 1024061) (lf 1024061)) (node (lf 1827037) (lf 1098987171132375110) (lf 1827037) (lf 1827037))) (node (node (lf 13490135177) (lf 3391803) (lf 8707908128071660404772) (lf 13490135177)) (node (lf 11745452171) (lf 1135023662652096579) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 8264961099116549947444) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 1153012773199069192) (lf 1990851) (lf 1990851))) (node (node (lf 26939175837705) (lf 3342691) (lf 130853695766576) (lf 26939175837705)) (node (lf 35737416605713) (lf 8264961079325340647440) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871749) (lf 738675560167014408) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 9002749775282748817420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834835) (lf 878301993096364056) (lf 8707800060372300988486) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 8265042148516679974936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1153022669206519822) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 9076734915458884042774) (lf 13221601413)) (node (lf 125906229502117) (lf 1008905279020490804) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 8264925065921484406828) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 15972917358) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3342661) (lf 7674728331454972461094) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 684626313432203280) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 7527136373262611120182) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3539321) (lf 1153029269094957112) (lf 114910844559497)) (node (lf 1466419) (lf 9298077826646756917264) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 828747552983023628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 8707691942095406694412) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301653) (lf 94562496643102) (lf 129756331606096) (lf 31337759301653)) (node (lf 31339772813337) (lf 900814488306286622) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544200348022960848916) (lf 828753601303609382) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693418338862825528) (lf 130851414065166) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 7305703376888051138596) (lf 11208302727)) (node (lf 100617059360903) (lf 105564055650368) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 7527172396562072010796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054863) (lf 140753461534830) (lf 6376054863) (lf 6376054863))) (node (node (lf 918828891447050372) (lf 3490127) (lf 134151559610406) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 1134986279256309776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 918839882334961728) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8781587002582412951560) (lf 16577798375) (lf 16577798375))) (node (node (lf 3556941843) (lf 774708755769425936) (lf 17181376568) (lf 3556941843)) (node (lf 31339638464533) (lf 954846689523646488) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 792718756098211854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 8707908114877520871436) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101165338640520) (lf 112155286855710) (lf 135255500439656) (lf 101165338640520)) (node (lf 12953526425) (lf 1135002771930857502) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 11812429872) (lf 1761367) (lf 1761367)) (node (lf 1153060609204256956) (lf 9002758786880050085908) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 1335429) (lf 141304157438144) (lf 127553281785876) (lf 1335429)) (node (lf 794649) (lf 819749701120606252) (lf 794649) (lf 794649)) (node (lf 1400987) (lf 963875879145439262) (lf 1400987) (lf 1400987)) (node (lf 1108003719927611542) (lf 13154345028) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 10268778631) (lf 3375413) (lf 1153029267752779812) (lf 10268778631)) (node (lf 15637880969) (lf 112155421147203) (lf 15637880969) (lf 15637880969)) (node (lf 117111747322053) (lf 864786791201767470) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 8707529810309797806088) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 3318163) (lf 108863462883376) (lf 1187857)) (node (lf 131403384938639) (lf 8264925050528321617936) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9298167937122211463254) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 78074720927756) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087049461892) (lf 1008913528579162128) (lf 130855037943876) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 9297969744653746339864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 1044920335634071572) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576181) (lf 9076536752677232869390) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 6789194535126662774806) (lf 4630585349)) (node (lf 55528894341157) (lf 900815593925050414) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 123151745400862) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 13959651408) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3522875) (lf 1153049058962374692) (lf 9597722763)) (node (lf 1417261) (lf 1135030259721961507) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 7822284277342989189172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 7674638242969750470664) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 3408241) (lf 8707908134668730171440) (lf 44533509398541)) (node (lf 11215908654132681342992) (lf 7822284257551779889168) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 891797947497889800) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 1153012773467504652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 900827138058944536) (lf 1153035867104346182) (lf 118209782161559)) (node (lf 101717107859607) (lf 8265060162915189489688) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 1153029266276384782) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 130851950936086) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 864791194952532022) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564847) (lf 8264952087519248678956) (lf 1564847) (lf 1564847)) (node (lf 761933) (lf 1071984265065775208) (lf 761933) (lf 761933))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 7674737338654227218470) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 9297843639466133225488) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 8265042165009354391606) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256140) (lf 3391869) (lf 1153030368606601272) (lf 936845489248256140)) (node (lf 12148170899) (lf 9298113855443775946768) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 936825696562053132) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976881) (lf 7674737324360576057356) (lf 7449976881) (lf 7449976881))) (node (node (lf 1677893641) (lf 98966985670686) (lf 17181573200) (lf 1677893641)) (node (lf 4362543157) (lf 963864884028997662) (lf 4362543157) (lf 4362543157)) (node (lf 12544308438262509764628) (lf 11141341222) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1024123) (lf 1153049057485979662) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 9002803831672416895012) (lf 13355835527)) (node (lf 11208532105) (lf 963875884313002048) (lf 11208532105) (lf 11208532105)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 6493884492663606050824) (lf 1843423) (lf 1843423))) (node (node (lf 43432789811215) (lf 3391829) (lf 9003074048749571244070) (lf 43432789811215)) (node (lf 26941189349415) (lf 7084324422609508073488) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249747652) (lf 1008911876090347584) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 878297594512916496) (lf 1153052358839484472) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 7084324427007554584600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 936833944174329870) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 1153055654421626892) (lf 16443662547) (lf 16443662547))) (node (node (lf 172045) (lf 13086867486) (lf 135255768875116) (lf 172045)) (node (lf 516147) (lf 98961281417246) (lf 516147) (lf 516147)) (node (lf 65426780905495) (lf 1071953478740197424) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001711) (lf 8707655917696434176020) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 9003074038853966594068) (lf 1335431)) (node (lf 4362280977) (lf 900827139401121836) (lf 4362280977) (lf 4362280977)) (node (lf 4362575917) (lf 109956397858846) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 1098986071620747332) (lf 761939) (lf 761939))) (node (node (lf 9731907717) (lf 3506485) (lf 1153030367264423972) (lf 9731907717)) (node (lf 1044936279761125512) (lf 1135019267223158860) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377247941) (lf 8265060175009817395246) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 8707538817509052563464) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898509) (lf 3473761) (lf 8560226095687728234544) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 7527082309176361648144) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 96767426125872) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501029) (lf 9002677717688710758412) (lf 8389501029) (lf 8389501029))) (node (node (lf 47830836387863) (lf 89620398456856) (lf 8707908145663846449220) (lf 47830836387863)) (node (lf 1499191) (lf 7527136356769936703512) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 738675561106538518) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664330421) (lf 91268994875406) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630683653) (lf 3490059) (lf 1153018271696814102) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 95668451000366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 1135023662652096542) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1071971070926241872) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3440961) (lf 1153055656032239652) (lf 13624270987)) (node (lf 24741897609229) (lf 684626310210977808) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 8265042163909842763828) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 9002803816279254106120) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219409) (lf 3391859) (lf 9003074054247129382960) (lf 5436219409)) (node (lf 12953460911) (lf 7527172381168909221904) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629957) (lf 1062934733338279944) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598572) (lf 96766418878476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 963853893275631750) (lf 963859940656201752) (lf 134153707094086) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 8265096191712208519192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 891802896575283236) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 114358739402766) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 1153051257046138902) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 1008906378532118582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 9297978762848117375020) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980386013) (lf 140753058881640) (lf 16980386013) (lf 16980386013))) (node (node (lf 95117487743109) (lf 3391821) (lf 8707800042780114944038) (lf 95117487743109)) (node (lf 130304007577741) (lf 819734300642754576) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 8265105215404137693238) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3506557) (lf 9002947957855609290808) (lf 10134659219)) (node (lf 16308920467) (lf 774702701744472088) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556295) (lf 1071941932861472780) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315726417) (lf 9002902897670079692812) (lf 7315726417) (lf 7315726417))) (node (node (lf 84122774184073) (lf 105557411520542) (lf 8781713142954398154832) (lf 84122774184073)) (node (lf 12416639157) (lf 819750793317302302) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1098969578946330662) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347548) (lf 82473304375316) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7305658333200028598407) (lf 3375405) (lf 7305739405685070168100) (lf 7305658333200028598407)) (node (lf 15637815463) (lf 1008911880586788928) (lf 15637815463) (lf 15637815463)) (node (lf 1614019) (lf 1135001672419491884) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 8559919828922833928200) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43433863667727) (lf 3359063) (lf 101166881374256) (lf 43433863667727)) (node (lf 61026184060943) (lf 7822194185559232315408) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747592) (lf 8265105220901695832128) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 864770297789153296) (lf 8707755023276515573828) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 1071941932995690510) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 7674521152677973508110) (lf 16309182643) (lf 16309182643))) (node (node (lf 4228112399) (lf 117660831105054) (lf 135256305746036) (lf 4228112399)) (node (lf 1007667) (lf 1135006070465789982) (lf 1007667) (lf 1007667)) (node (lf 12618104419007622332438) (lf 882806692436803640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248936127) (lf 101165002326036) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 6493992586751244533782) (lf 1597579)) (node (lf 303139) (lf 107213927071788) (lf 303139) (lf 303139)) (node (lf 499765) (lf 1135017065582231582) (lf 499765) (lf 499765)) (node (lf 778315) (lf 13288824902) (lf 778315) (lf 778315))) (node (node (lf 13490004101) (lf 3424567) (lf 130852890460196) (lf 13490004101)) (node (lf 3154485291) (lf 123151745400899) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8265096203806836424750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515))) (node (node (lf 3288473615) (lf 3162467) (lf 9076734929752535203888) (lf 3288473615)) (node (lf 35737416622125) (lf 9297969740255699828752) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 698134917183275016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 6789140486433576091660) (lf 8389500973) (lf 8389500973))) (node (node (lf 47832446984211) (lf 878296495538143256) (lf 1153052359644790852) (lf 47832446984211)) (node (lf 65424767508503) (lf 9298023787849274884120) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734800) (lf 882790749182656534) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041812513849524) (lf 9002803819577788989454) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 107762206408726) (lf 11074084997)) (node (lf 15369347237) (lf 864790095440904244) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 7084333445201925619756) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 15570526312) (lf 6510321749) (lf 6510321749))) (node (node (lf 3020005387) (lf 3178821) (lf 96768163708966) (lf 3020005387)) (node (lf 59926672416781) (lf 6715299469142098378768) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 8265096207105371308084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559503) (lf 3408249) (lf 107764488110136) (lf 114910844559503)) (node (lf 11879686289) (lf 9298059812248247402512) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 698140415009931276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1153018271025725452) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 1008913529116033048) (lf 1153051260267364422) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 9298167903037351002136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 1071946881670430756) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913337) (lf 9076734911060837531662) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617434119) (lf 3244321) (lf 8560036937906308562980) (lf 2617434119)) (node (lf 15503581351) (lf 900825483422752832) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 7822284272944942678060) (lf 141300197728433) (lf 141300197728433)) (node (lf 1826911) (lf 1108015261108060268) (lf 1826911) (lf 1826911))) (node (node (lf 774698310208405636) (lf 3359055) (lf 1153035864956862502) (lf 774698310208405636)) (node (lf 130304812884109) (lf 79170071937040) (lf 130304812884109) (lf 130304812884109)) (node (lf 110514274869385) (lf 7822320312737077985344) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1153030365385375752) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 878285499884830736) (lf 129754720993336) (lf 14161207443)) (node (lf 31339638579221) (lf 864774695634059288) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028197523471) (lf 698139315632504846) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657385143260479568) (lf 127552744914956) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 828746454143238280) (lf 109962102112286) (lf 1153055658985029712) (lf 828746454143238280)) (node (lf 12416639129) (lf 95662746484766) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 828759096714264624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852565098911132447113276) (lf 90169885884436) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79791760533807327459983364) (lf 3522861) (lf 8781478931584518651940) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 1135012667535679552) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 8707502788712033533960) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96216999387275) (lf 3490135) (lf 9002839867066505691184) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 6641611572038928285712) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302214667) (lf 9298167929425630068808) (lf 5302214667) (lf 5302214667)) (node (lf 15638257865) (lf 9076842994153359736840) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190661) (lf 918813493921603600) (lf 8560226106682844512324) (lf 99516071190661)) (node (lf 134702322573461) (lf 7379481339386699038744) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 738675560972320788) (lf 5436465169) (lf 5436465169)) (node (lf 7852679253) (lf 6493992582353198022670) (lf 7852679253) (lf 7852679253))) (node (node (lf 532511) (lf 123158389325854) (lf 9003074085033454960744) (lf 532511)) (node (lf 1548467) (lf 954863182198259742) (lf 1548467) (lf 1548467)) (node (lf 118211661586583) (lf 1062950677531951160) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999085758) (lf 7305793440084505690132) (lf 140753999085758) (lf 140753999085758)))))) (node (node (node (node (node (lf 1106053) (lf 17249050817) (lf 108861583835156) (lf 1106053)) (node (lf 6510092319) (lf 878297596391964716) (lf 6510092319) (lf 6510092319)) (node (lf 1564827) (lf 918839882200645662) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951430) (lf 891820488761327684) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 84122371432583) (lf 3522863) (lf 8781532974780047196196) (lf 84122371432583)) (node (lf 12416589961) (lf 954873085252239432) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 7305577260705321746440) (lf 843877) (lf 843877))) (node (node (lf 95667176464522) (lf 3473755) (lf 9002893910262034235440) (lf 95667176464522)) (node (lf 96218744414351) (lf 783705505234534416) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1008923970718318670) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1153055654153191432) (lf 15906726091) (lf 15906726091))) (node (node (lf 954846693886673028) (lf 963877532305375248) (lf 1153035866970128452) (lf 954846693886673028)) (node (lf 134702322458773) (lf 7379508360984463310872) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 891797948303196180) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 8560027918612425900046) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1153011674626949142) (lf 872488965)) (node (lf 1466531) (lf 1135014320024813612) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 1135019264605519902) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1107994370387132486) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3440955) (lf 8781695104366632828964) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 1008923970718318659) (lf 15772016811) (lf 15772016811)) (node (lf 56630151028807) (lf 7379562419573154644020) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990819) (lf 6789194527430081380360) (lf 1990819) (lf 1990819))) (node (node (lf 44531361882121) (lf 3244397) (lf 134152230699056) (lf 44531361882121)) (node (lf 4362477613) (lf 7379562399781945344016) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 792718755695558664) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1153011673955860492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879251) (lf 864780748853870616) (lf 8781587036667273412678) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 9298059816646293913624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 1071941933532561430) (lf 7718215763) (lf 7718215763)) (node (lf 7986896983) (lf 7674728318260832927758) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 1153035863883120662) (lf 11074183301)) (node (lf 125905692565637) (lf 1008913530995081268) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581247) (lf 7084360466799689891884) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 16375832692) (lf 8389369941) (lf 8389369941))) (node (node (lf 3020005381) (lf 3162439) (lf 107763280150566) (lf 3020005381)) (node (lf 90673421238059478307651596) (lf 7822104113566684741648) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 864791189248278582) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 7674728314962298044424) (lf 15906676901) (lf 15906676901))) (node (node (lf 792713258540826760) (lf 3187075) (lf 7674737348549831868472) (lf 792713258540826760)) (node (lf 3691421747) (lf 954842291477528592) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 882790748511567884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 7674728317161321299980) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910025) (lf 107213926793246) (lf 130855843250256) (lf 1677910025)) (node (lf 3825655861) (lf 918828887084204062) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509879316) (lf 882796796832153638) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716105818168) (lf 134149948997646) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 96768029491236) (lf 13355786375)) (node (lf 127005875364007) (lf 105558351306816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 7822320301741961707564) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6376054815) (lf 1108019659154571380) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891648401540) (lf 3539279) (lf 135251071254566) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 6420241635954756255760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 7822338327135587500096) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704425491) (lf 774698305241579536) (lf 8707908139066776682552) (lf 5704425491)) (node (lf 64325255864357) (lf 963853888912605208) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 828747553117241358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 1153049057351761932) (lf 7986913395) (lf 7986913395))) (node (node (lf 101165338624136) (lf 112163272884254) (lf 17181769832) (lf 101165338624136)) (node (lf 864792845495992472) (lf 864790088797028382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426781003847) (lf 11812167728) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609204125884) (lf 6789194534027151147028) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 129752305074196) (lf 1597573)) (node (lf 532497) (lf 878301994438541356) (lf 532497) (lf 532497)) (node (lf 855787295240175770) (lf 1008911876090232862) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1108007568553853078) (lf 1044942876092203076) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 110511187370119) (lf 3391797) (lf 108862657576996) (lf 110511187370119)) (node (lf 828759099600830600) (lf 112163272900684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 8265006131814288850990) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349))) (node (node (lf 9346855575561) (lf 3375457) (lf 8707755012281399296048) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 9297942718657935556624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 85221681618958) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071986469458493610) (lf 8707502790911056789516) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087250813060) (lf 1134996725959720976) (lf 134153572876356) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 7379517368183718068248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553310987325458780586000) (lf 1062934734143586324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 134706483601589) (lf 1153011674090078222) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 96767089967126) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 900827139535339566) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091061) (lf 138546787237918) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 1044949473161969744) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3350935) (lf 8781713118765142343716) (lf 11476770955)) (node (lf 26941055131685) (lf 1135030262339436640) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 96766150443016) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288473609) (lf 3457393) (lf 8781695110963702595632) (lf 3288473609)) (node (lf 11879702701) (lf 7896071233846752313360) (lf 11879702701) (lf 11879702701)) (node (lf 130306960662733) (lf 936833943771676680) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 6789194529629104635916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 918841536568459288) (lf 127556637229126) (lf 118209782145171)) (node (lf 100617327796375) (lf 9298077831044803428376) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 792723704772952100) (lf 14295916691) (lf 14295916691)) (node (lf 16577880279) (lf 7674737325460087685134) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3522845) (lf 135249997512726) (lf 1105927)) (node (lf 56628540203047) (lf 864791188510081078) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 1024093) (lf 1099005862830047336) (lf 1024093) (lf 1024093))) (node (node (lf 95117487743115) (lf 3342663) (lf 108862791794726) (lf 95117487743115)) (node (lf 130303739125925) (lf 774698303697960976) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 8265060179407863906358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 9002893888271801679880) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248256136) (lf 3416479) (lf 114361557975096) (lf 936845489248256136)) (node (lf 16308936883) (lf 8265105194513416765456) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 10403020812) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449944145) (lf 108861046964236) (lf 7449944145) (lf 7449944145))) (node (node (lf 3825410069) (lf 98960543219742) (lf 8707908152260916215888) (lf 3825410069)) (node (lf 3825639449) (lf 1008900880973791262) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 1044926383417786406) (lf 134704470319301) (lf 134704470319301)) (node (lf 1007731) (lf 8781713106670514438158) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 9076590807967389319204) (lf 11208417415)) (node (lf 15637733541) (lf 963875879145463872) (lf 15637733541) (lf 15637733541)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 6789032397843495747592) (lf 1827031) (lf 1827031))) (node (node (lf 43433863553039) (lf 3424597) (lf 1153051258119880742) (lf 43433863553039)) (node (lf 34637904994343) (lf 7379472327789397770256) (lf 34637904994343) (lf 34637904994343)) (node (lf 936859236700815496) (lf 1135012667535769664) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 3556941829) (lf 810737552788455440) (lf 7674737355146901635140) (lf 3556941829)) (node (lf 93091568025198314593337380) (lf 7379472332187444281368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 10403037198) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 6051198666989325418510) (lf 16443662515) (lf 16443662515))) (node (node (lf 761877) (lf 116559171977246) (lf 17181802604) (lf 761877)) (node (lf 516139) (lf 954862082686615582) (lf 516139) (lf 516139)) (node (lf 12618104422856248672326) (lf 1098975076504469552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001695) (lf 9002803822876323872788) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 9076897043945958047764) (lf 1597575)) (node (lf 6509764625) (lf 918828892922937388) (lf 6509764625) (lf 6509764625)) (node (lf 532541) (lf 954873077803057182) (lf 532541) (lf 532541)) (node (lf 761931) (lf 1107993270875504708) (lf 761931) (lf 761931))) (node (node (lf 110510650499205) (lf 3522869) (lf 114360215797796) (lf 110510650499205)) (node (lf 1044936280432230536) (lf 1135019269370642508) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111747289221) (lf 963865983540903982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1153003977105915912) (lf 1925351) (lf 1925351))) (node (node (lf 1140973577) (lf 3490145) (lf 8707800048277673082928) (lf 1140973577)) (node (lf 8781505959783715618958) (lf 810727102998806544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 107762542403652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 82472767504396) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447000599) (lf 83567380250648) (lf 1153049061109858372) (lf 47832447000599)) (node (lf 65424767508531) (lf 864774696573861912) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085524113) (lf 747682760361295894) (lf 123709085524113) (lf 123709085524113)) (node (lf 134705544077493) (lf 8781397854696597929998) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 3522827) (lf 7674674279463350894614) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 107214061289518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 1008923970718318622) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1098992668690514000) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 3473729) (lf 6789194543922755797030) (lf 13624500363)) (node (lf 26941055082509) (lf 6346364587667236257808) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 8265060178308352278580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 1153018270757289992) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 3252619) (lf 1153051258790969392) (lf 79724190736521)) (node (lf 11879702673) (lf 900799095546380304) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 1071941932593037320) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 8560081960708442816524) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386017198226) (lf 963877532842246168) (lf 135253218738246) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 9298113859841822457880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 11007123492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 8707800029585975410702) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 6494001601647080685604) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 1008913531129298998) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744825) (lf 7379562415175108132908) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 1071986464089030764) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787525) (lf 3457357) (lf 8781587019075087368230) (lf 112709673787525)) (node (lf 103915460010125) (lf 864770297587548176) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532530700077023300) (lf 9298167919530025418806) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986864231) (lf 8560181037701221892104) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3539325) (lf 9076734934150581715000) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 783709901133430808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 1098963530625744908) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315726385) (lf 1153030365653811212) (lf 7315726385) (lf 7315726385))) (node (node (lf 101715094462613) (lf 105564055535646) (lf 9003074071839315427408) (lf 101715094462613)) (node (lf 101717107974297) (lf 864786790262095902) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704470204565) (lf 1107976778201088038) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 8707538824106122330132) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1122313) (lf 3391789) (lf 101166076067876) (lf 1122313)) (node (lf 12416508041) (lf 1008911876090257472) (lf 12416508041) (lf 12416508041)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 8707493781512778776584) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81604190059559036492267526) (lf 3408215) (lf 8560118009296671146032) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 7895981161854204739600) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 9298122889031309770816) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 17180983304) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 878307490117713936) (lf 9002902928456405270596) (lf 99516071190675)) (node (lf 134702591025331) (lf 8264916047727113371672) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 1071934784895041550) (lf 5436465225) (lf 5436465225)) (node (lf 1108019665060905138) (lf 82472901722126) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10551960982613777367054) (lf 123151745048606) (lf 17181868148) (lf 10551960982613777367054)) (node (lf 1007659) (lf 864791188308672542) (lf 1007659) (lf 1007659)) (node (lf 12618104422856248573974) (lf 891813891691561016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577847519) (lf 8560117993903508357140) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 6789140491931134230550) (lf 1335443)) (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 112155421147166) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1044943975603830854) (lf 680011) (lf 680011))) (node (node (lf 10268844169) (lf 3506487) (lf 134151425392676) (lf 10268844169)) (node (lf 11745468587) (lf 123158389325902) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9298113871936450363438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891))) (node (node (lf 5435957263) (lf 3195235) (lf 1153035865627951152) (lf 5435957263)) (node (lf 3288719405) (lf 7084369458605781860368) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 698136016694919176) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7231862344203410636812) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238650327047) (lf 783715955561054232) (lf 1153055658179723332) (lf 30238650327047)) (node (lf 30239992635415) (lf 7527172385566955733016) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329702032) (lf 891797948437413910) (lf 123159329702032) (lf 123159329702032)) (node (lf 1103514964915290292) (lf 1153018271159943182) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 108861718052886) (lf 13221568645)) (node (lf 12148056197) (lf 900827139937992756) (lf 12148056197) (lf 12148056197)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 15570264168) (lf 6510321741) (lf 6510321741))) (node (node (lf 5167489035) (lf 3195205) (lf 9076590809066900946982) (lf 5167489035)) (node (lf 59926403915789) (lf 7084234350616960499728) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 9298113875234985246772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3424633) (lf 8560172056890246201400) (lf 97316510998665)) (node (lf 106114751766673) (lf 918813494055895056) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 738675560435449868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 7231952416195958210572) (lf 7449960527) (lf 7449960527))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1153052359779008582) (lf 1253401)) (node (lf 9076653868811560468630) (lf 810742494416699422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 1098968479434702884) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986815033) (lf 1153035863346249742) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 12282290311) (lf 900827140743299136) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695665) (lf 7896071249239915102252) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338135) (lf 140753327317100) (lf 6510338135) (lf 6510338135))) (node (node (lf 918813498284261508) (lf 3408207) (lf 127554489745446) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 954842291477135376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 7896107289032050409536) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 114358336749576) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 89619861585936) (lf 130854232637496) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 900803493189894168) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 698140415144149006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260479536) (lf 129751768203276) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 84122707067016) (lf 109955995164702) (lf 129757942218856) (lf 84122707067016)) (node (lf 12953526453) (lf 954858784151683102) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 882802294390292528) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719085) (lf 8560027921910960783380) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205138888510980100) (lf 3359023) (lf 1153022670682914852) (lf 9740205138888510980100)) (node (lf 15637815461) (lf 1135014321366990912) (lf 15637815461) (lf 15637815461)) (node (lf 46734412161093) (lf 9298167914032467279916) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 9076437670186895654920) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96216999387271) (lf 3539287) (lf 9076626843361478115376) (lf 96216999387271)) (node (lf 91277957943850287122169894) (lf 6715398548333900709904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 1008918473160114252) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 8781713103371979554824) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235077) (lf 918841536031588368) (lf 8707800059272789360708) (lf 117108257235077)) (node (lf 101716973625493) (lf 783709903281045528) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 747682760227078164) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679221) (lf 6789140487533087719438) (lf 7852679221) (lf 7852679221))) (node (node (lf 794655) (lf 138549404860446) (lf 1153051262549065832) (lf 794655)) (node (lf 1548459) (lf 963870381587218462) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 1071957876786708536) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753998954686) (lf 7674728321559367811092) (lf 140753998954686) (lf 140753998954686)))))))
set_option maxRecDepth 524288 in
private def p38553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d36107820903f62d729a5c0ad01bd4d260f580dea68f16b43bb5345815a040a96fd2df22414d0e11282a100454c8e02b9322a683483c168533f8736095a99ec44508c14cee1758746a673005435453378dc212ae23784aaa3eb47d43e09162a66b20b403f53338f7a456a998c401081a0b7a997c2230dde1aa2996c21f038e0e8403d932b84ae4ca6084882a969b13a43804b1d969a2c743c08b18969b1e0c3c38b4ca64f01fc430c861264b2524416488b926e222a991c46f09564c8603f88c7918e251c415531f8026006408153178a9e2cda97fc5c325fb2544477c94111dd48663e6921885a71aa43b88638859b1b0c3ef8733059a14d43f9867d0d861f7c3998735059a14e43f987f525fe4c84200840d0816203499192fd263e118416983890bae4c5a991c7a30bae0cec6a781ed1b021d6c6c453218a6a14e43ef86c326421e8c24685d724ca36340f68d50a64310343ef924b0cfa0cec406531f88520e0422f82dea5fb10a419892fd25c14c764ac88a2846f087493d8236a63710e422a493f92a21f1c410c821127d4c6620c87d6a62f1e6434c8746890f11b42435315928e231a989c1ff16ad4c4631586370a7d4c3e10e8232a61b07e455f47d78f9a1f5a985c063014d4c260918131025e3cca981cab503fa2afa980c30f0e8d1f563e687d49af72b2455e81a31569348e12d87469a4335ec69181c11a4135ee0e681c71af51db63e6841f0fad14ee3718700859b1b0c3ef87330e6a1fcc3fa82cd03d2100431586350c6e19f429f880d05aa036c230920f0f46176c168c3e503090b363fa87f30d861f7c39a8733059a0b54294853b05a20b7433e8639081e20343b6846106ee1e6a166c7f50fe61b0c3ef87330e6a4c0434c876f2606194c32b880d0f4610a420782cd241d4c1e23686ad099e121a982c83b10c54c0e3fa87f30cfa20342148747053e103a980c7df0d861e643cd8657085a19f429f880d0c66176c1c1837d08c20b3420752ff8fbe1b0c29285350fe618e43b685cf0f314bf61c082dea5f71db431c52f98f2a1f9a97bc155030d039e27d863f0a29038e071800901cd4bd632b848d0a7d4bce33787b70ffd4bc63c8878b0d514bae21187210fb5185e223866d10121ffc375842b0caa1fa4382818e8a3b19b497545178a2e185c28e52ef8c7a19d2976c64b0e364862975c80925d3111c40052e7a4fe2152972c209041e2e6a235c65b0fd1063e3f387e90ed61b0c35441898312002c0c7446988d60fec23448158092126a409c005102a204a971c7090a0912fe03884bea5c30cc493044bf88ee181437884bea5bf43d43df9128a5bb113440152db8d7e126296cc6af04654b5e22587fc8ba7173c2e98638a5ab0d4c20752d386960eda968d14f23861efc8e552cf803206d2966c4d925714b2e23a82210096008a964c5ab0c714b1e26d8866a58b1b1429a84a09087252442152c39aea18e2960c6cd00961272461c90d11854afe4a48860a57b137c433c6e72571207640e8866817307ac05c52bb816a040a25cc47709714ae623b84baa56f1bb495ac6f506214a9623b92a4a56708ec01152b18c9e190c63f52af803206f2956c5612557208c42b52a991ba252a953c2690dde1bcc40152a58dea12ea951c22304d1056e0ad81b2a54305540d9529f8b2219f294ec29f065e0c5294dc17902fe008a94cc69f0f354a5e14f8314a52b195c2ed52938de24a4623b84bea51b0f94946528f87ca10a4946c33b08c14a2e23b86f5097d4a2611186f504d14a1e32985910a7d4a16460883b926e20ea46ec95911b9249e49b8926912f1dac3cc4827904e225a941c949117d23d64ac88f491c7211c48848239046238a43bc94f10ed4a0690a8910a4fb49f42fc48fd923223f293fc82111f149f647e8919113d49ee461890d10c949e6214925aa4ef22444a08848a4eb07ac08152738f06107c3ec52718e0a1cd2937c33524bd49b6448894112a149ae14f8310a4d31b943805267853e1cbc11e82e0a4cb1af43cd86990e01207e4a6871d103e24b43b25263a47a1c744a98761125f208c497523d884248f2930c42908c1495620e9254a4bf0f94230520d87c2483292ec225044e103a92dc29f05c921a64348947117949662808638a4af10c439887eaa4631f3491852558f9a193c3c187d8a4a710dc91a4847929e211a928c82908a9493e216829f065e08e4925853305c149363d2873d1005492e11c842d05bd223e4a7888ea49311e423d8638a48f0d1c1b852458b4a171a921c5a50be5490690b8764a47f1c74163523d8c9e1c743ed523b869648e614f842d081d48463e683cd0f0611543eb8829a42a22ca309c7cd08461c743b0892b125a20a440f88dd129a1f6c3099210a44b083c91252378416083c5605235868e0e9a919c3dd03c948c632787d8a45f0f8c916c18103cd48ae37192298d7a1c02913c6c9093d247642f8109928e21a2083c1070022042245cc8271171221e41388869023204448e868aa44b07f456c522387ba0234910c1a903c9220e4988882a43f0c04495887f92b221fa90ec1550045486e2d585dca4331d843ed9217925a48564a7894ca4270184081485192b2214242cc91910b1484630b8564a41f0f7c906c42708c1482e21682e0909b0fbc1634825904a2132904c0a503cd481e19087410ec54816387840d0c71) (ReplayFast.packedGroup 6 0x12e49c69096a71f03ec9c38254a71b423c2649098919f233c4398254a667423c2619082a65b41943ad9090a5db0e540db52eb973607f45b452d9a0ce0a4482d926705e2016484786e104aa1d6443688712136210446680fb095602a42618f232776420a953c6f5097949ce08f81351ef9499e37384bca4c7017c9d1525380a64cb291fc7cd25d948f63e6926292b31b649cf42cd8e0a0b324a7c223254d2526211923e928f11d4a02494180de4fd249cc05127d124de02a93a4926b11d49c7493180be4efa494c46f2719249602f93ca92471eec9994921843a4b6248cc7cd25d5185e30b851c81cf15bc07347dd8f9a1f72118c21d046108be10e822e846b087411a448588da1212245c46d0915245e1e1925284a3087c12844ad88de12b212ac21f04a9094e10f8252921b0cbc933490b8f9a48f245dc7cd24e51f663e687d8895f11bc25747db8f9a1f6a055c8bb0155228645d88a090b722ec42d484f9176213a454c9191151205e48c881691e3246448b48e5923223c246cc91911c922be48c88d8903722bc40d4833915e20ca40cc90d1031233648688cc907b243441e48d79262235a448c94111211da64a78768914f253c4534835929e20d246ac94f11a922ae4ac88aa9133256444c4909925224e2474c93711d1217649b885c9073252441c480f928e203a3b4c9350ed11a2e492868a920f248c345490592421a2a311c90b0c45240e48286229203241c31148ab9202188a454c9090c45229e481862287f322ac1fc48a5914e0fe241bc8a907f120d645283f8815720dc0554817906a02aa002c8170009203e407800490332064002481b903600129cac7df0d864e52a06c69f0e69502e370805f0a9e12aaa04c6ed096d4f3e02d93cea74f017c9d343bd88ee0ef29c0c47727014dc6110937084671acc119533780be4cda971c47925c5205623a8814a5c3111497052c588ea4b1296dc47525b5057e0f4815e85570894155450588f21412124c2210491126e23a849a894311d425044bd88ee12f21abc22706ad16de23d85b6a4631094918449d88ea127224cc47509314f6e37893daa5e7112c979528980e64a22960c4752581495e32d9256a80f016c02f8f7aa80b14b424e5403881210141db42e98b56181a171c2e307fe0ba2a00c4dd25714fde31183f927ee24229ffc6f125714ff603393fb8dda4ae29fcc7050e654eee36293baa477112491d53f7923222aa9fac15527e921ce4578872a7eb0ecc0dc53f380764bda9f8c6eb0e0a1aa2464c813119123b64a788eca7df01cc945536f82b218e22eac5d526dd4fb610f82fb04a91226236848884af087c12b539f843e4f3c17d939ea7d7043c03f426980de088c1d98268a64b1b0c9925397843e4e5a47cc62311f2250448253e98daa4e929f3c06d25214f963838638a7c71c143ef8732a7734ca403d46018c024ee29f0c8730d1622bc49253df8dce130495c53dd8dce1c029edc47700e2181425e53d98cae177225dc47700ce12ea41fc947107d4f5e2608700a7ab19b434053d38dd21c02451c95911460fe29d8c6e727614e9610f93a4a7a31aec04253cf8db2157425553cd8d3e1d1a9e5c399274d4f26223920e8bc711dc37384e30975177e2ef86270bc5127e23a849ea78f12ac465c0fb1082232a9e1c68f0e8d2e3e5c793c308a62e4a9e2c3ff061d4f0e22183b507fa11829ddc475008a4eea99fc21f267d4f0634d869d00454efe23783a1271a4e9c9cdd39b11994ef623b86bb008a136c9ddc539093914de29b85270c714ec635f93b0a77317ec31c53b78ede103a48fc949123e1a2a9dac01901c94ece10f8055267f1b7c99f40858e0a1cda041c44d081d0006041800101094ec626d8700a75f11b40168488a75b1c143a353ab81760542307c60f0e654c963b587df0f3122fe99288bea753087c36f83a104ad4e9e10f86e104ad4cae10f81cb07324cac04153a585e209529d1c46f043e1b8412b84ad072a17943dc53a185d6042a9cfc8cd273609529cec7b90dd614729cdc90d10e14e66317853ca72f0bcc12a53958e6a183e34f87988c1b1834316860ea72701cc95253918b56182a9c7c76b0d921aa2913c475244d4e0e1d09382a71b1b742f684aca7170204418c90d10610ef6378806709790eee1dd840307794e0e10f9382a713111c906538790da210649b8840a70b002c00381b2a7071b5402e8256896f11dc25b538180da12ea1c9c23f03060e3e1c983fd071d4dfe328937d8cd619f29bdc4e50d7e1c023d1c7a31962108c62347a38832104c20a8c4e8377112c3ff41b78376004c0db479d8ca219f239dc7a30d221e7239cc73b0d1e1ce29bcc80510014dde4a98879926221e29bac7830f0e33ca43ec8bb10f94dce14e8300a6e31b34124536f8ba218e2309c57d0652184a4a6c301129a253c440536d8ed61e6a9b5c76b0d921e6a9b4d35326c94d9e0628f5aa6cb19b433e536388920ed29b0c6a700454d7e0aa81b4a6bb471c8e1874923894d6e9ad91c28467087401882bf04654d6e8e487c1229d4d663b5879ea22b445c88c874922294c761fc931d12954d5e11182698de609a29aac8090d054d4e23a86510ca612829a8c33b0852111c233534f84224d3a342c3ff080a0cec23346838d0a189434148ad87f222ec456489d928222729a7c20903f62da2972c21125c9)) (q (ReplayFast.packedGroup 6 0x13fc38750ab86960ee2854c6db00aa046c853c2fb214b01fc9948254a123137c9c0508789b61272463c051279e231c03e50798886483a83ac4c3171d41c601882b7261d41be01a8365046941ae02e839904ad41a6312860aa0bb1a3495c5059885a496a82bc0d90a8140960c0921aa043069c0af501f8c5a19f280ec6b9261e49ec2444b3996722b040ca8ad8a03710a42308fdf880a0b92002c83b00093f6e01b82348bc74afc11a454780ce178a22bc80d08ae200a2a0c5410c52151a589c30d0dde4a8a1decfdb204500be01783bd1626425a7c6c3db08c13e0e2218462919721e441b405b80b64f3c17a88ca92830d2c1c44935a506121a166c2a70d5100be1de8277212e047c7c1854f077a00bc13d82730146029449a875b20f23e344a090ab0f7a0b327eec7ed210d24d683490630f7e24d22ebc5d709413e369339024928325047ef81cf15893e2617a8b069f0f1a5c3994f83805e425c7c1875b211e138c84c4f83877a0194139928b20c93dfe37193ac9efb1ac40548033057a03349428486859b42a485690a5059a429a7bdc44b081d3dc632a87e29e330e0c2ec4f098dda4a421dec02f09820ef4271828b20b63e1484b8059211e4b6483343bd877a426260cc6510bb52e3e02c92d8877b425c1de875b20cd24d63a7875b20d641bc3f69070877b0a1c83b9097077a4262467c6530a790ef63df90a121461fb43a7909c81f31c1449a402fa12e03e458980f904f6425c0178f09203e03e44678065254e09dc1de8c1920e92cde019940e919f4094139875b203903e680f8f09005e03e44678b37051a3dec7b88f7f07323df40e48b8e877b425c2a783bd174133ee35a8488919f3c2484b802f203e03e459b828d19f6153c78c88cf051a41640e48ba0919f016c4678fdd20c533ee146907d20ea408460cc1f327192cde14580f8877b33ec0ca8c1481f303e41de8f871efa21063ad9096877b03e47c3802f203e3c2484b8f711ef60ef47c182871efe07241438f7f12623e347ee8f8b0dd621042be8ac090830cdc9d687551f110ef61de8f8d0f7e0a1c7bf40f9a102407c784802f01f2425c420854f2659210684b884103e64cb45d08c19032e4e6c82e875b20ad2106810854f212103e6840901f1e1200bc84b8287166e210480d810d027e03e42a79075271b07245af40f996be30640cb80f90392416207cd39b01f202a47904b37a042153c08f8b3706825042999c3fb077d4c5e01f92738d7e1272933c1c9023e2b1280fcf85203e425c8409332a03f425c933802f1e12420483b9023023e07cc80f9273212e0a2c9c6501fa046072455a4b1384f62c4c7c3501ba03e408408f81f315b13c267848f849e33016c78c901a9fb717b48504f09a1023f6c04f8f08a123406c02c90211e33233c80e4f09a12e047c848484190823c241cc8f18a03f047c98b4f199e323c2436a805904ae21c4466940b03e640827eec39927353f6e84b92671f0a407c9dd90971fb604fc7ee4fdba12e00bc81181f3023e3f6a99bcb17079a2caa999c28d27194bb6317867ca4cf4ccc03392672106133c84c501f9f0a425c9df9081203e423c2a7809f166d424698b908ea10b175c913508180ce12e280fd01f1f0941f60339266a03f00bc04f909720464efc0f98fdba12e15dc56e4f6f8a0202e278dcdb50c713c660f990249e1307cc80d484183e6407a25ec50d090d00be031802f001606d47848063097a499c017803b0072210484b4f0980c612f4933802f007e4ccc84b484181264f2a25ec02f007200fc012800b00c6425c04c81b9072a210425e8f871f063c247c0940f117a04249d38f7b16271d6c1398f7c897b210484b8063005e00fc01c800b013206e41ca84bd012a00ec589854f27362cdc09081151e3609cc78c4b139e423f6c08a8ac102d22c4c1ea834b071241d421383d1164d210603184b8897b12e48429091099e420207cc05901f221044368257274e1b54848402f80c6425c7b784b9005e0a2c13d828d20c641647bf907502421b8402c82f10a9e0954467886d0986210483980fb0d7e02a424e8f1d0a721d6483d402f80c6425c7b7939f005e12f425c909727ea4cb225ec063097241f401784bd04ee41e43ad9062897b12e425e9066a0fb07647bf90750a9e41f2017c06309720a1c1398f7f20ea41642a7939b072a41f405381b902a60554017507d813e047c59b4fd980b24fa2464c6d504a912f6996875b20ba4bb49cd402f850e09cc09f8f7f20f23f6482c8f1d043e0164054802f0e9e41f425e907508de232499b44bd8dda12f2853c75b0ea6429a9cdd33727364e9aa09c6bb0e01503e2869306a10b13242619084919f1b8417888cf266d5016362849ca14b1d6c3ac90a4a4e705349dd8fdda0ce1d6484d4f6f80c612e484b8f6f04e609eca02927309724cb49af8fdd17424fd62a78f7d0eb63e1a7eec1cf1fb949ce939809f27e950167b7827b273d4b66a0586e105e2233a7b7cf6f212e018c25c908f24e60f0496c53a3901211a296ccf850a9e4b627b7c063212e4e8ca02809f027e0d04a0794110a9e4d7c7b754119742082c66d540f8972423aa02c0630972425ca02811f1f09501684b93f5a11e2cdc2a78f84a7974efc59b93cb0a9e3dbe7b781ed1e114f2e79081ed1fb54efe08f812b1e113e2e2a7854d1f154e8e145939f80c6) (q (ReplayFast.packedGroup 6 0xf24a698bf89bb7115498d843717b22fe41998ddb247552f625495290c9e497c20c82ad17d20f3492a878312a2254c44888d72a2616e43289365297a15ac2ca8c15182613ec28c851303da0324a8a551397d20cf43c183cd0c9e1f4c60b873b02e643f4a658321068e2f645fc809f2a2554a692f84a92a4f084c60d55258e7a1d04400844d17b1548ea5e87daaa431c6c3ed54bd8e2252f4a4f4f8d88863e32a8fc64f292553363c194f0a4bf12a4602842924be533460d525f895230142238429041a08445af8ad9067e497aa8dc3d908c1538633a94b391e2250aa50c347078e532a66fc239069a0e2252dc44708c112a60fc94b303fa2e4c0fd8b2729465284a7b8ce3084a193c3ec894b0f9a12a466d8669115613ec3368cd914b31654329867c89535284a7b8ce3084a193c3ec894b11ba2144a708a5f14b6168c30d84a919be19ac66d8a590946181c30487b70322069c0d58cc3191210fc0fb80e90aba153c90c831b013e051a644c0d52a35296652c856b0ae219f43298cd894b3186c30f8c888953186c30f8ce3084a193c3ec895311ae2544410894b11ba538452c8a5d0b4a3374328936519b615ac2ca8cd90a32144c05f80c9095232262b0855f01d203d439e8c890b530a7c199844d062912a62d485a50952179c40d87c3118a1be424454a1a9ee338c212864f29c2528466d54e18e221c6ca5e8cd8a94319a43e687db1296254c46b866d2942194c3288cd919ba15c427d88ab0b76144aa50c7db12a6235c4a587cd294219f4a7087790ae213ec455851308fa16ec2ec8cdca97b165432980d92979547604f922caa330a64a8c828ea9a70d2c04f833d29a5546e0678022aa331ba414f87010d760b82a8bc33d04720a3aa8ad01d06e9544e14f844904b20a3c14b8311047a14eaa88c09f03cd543e362849eaa1b22a44aa5251a4a21f62a85c37111e7209c4795509868e541e3c494caaa0b1c6ca81c45510521f6aa7bc65529ed5406a2f8512a9ff1654a71c0d902a152863e6862d29c619f44a5859529421f6aa7ec4fb0a2553eea7d87790f02193c21287db19ba06042ee862d0cfa1654a5054fb8ca2195466e878119c553e63348cdaa9ef19b4402867ea9eb336c4a988d712961f3432794e30bb619b423e867d0ad6165466c84fb29e71c6c28954f1868e532e20f94caa9df10fc33381a30f5607dc1d3889d10a953b6364849ca9d715ac9b254e98ae2481aa73c8e5128553964028682a9c7336c2d1862d115619f427d94e18b2a3362a6fc5af02bd537607f830ea9b723cc4138374a9b3213c47954d788aa22e44a254d5874607cc17e54d3a98a08e414c828f0dd248a2a68c66901ea07daa59d28d2965533e21494cd8676520aa65c371112225443ec528d8852111c94654c9a4821f5259dc1ff03f62ceaa63c239298a1f7c17054c584720e2aa61c5ab0c1153063c387c6999b07fc66654bf89f61592a5ed2ed0a8552ee0c0838ca97301ac01154b78b361a0aa5ac587247d52ce0fc94b3067e2b060fd8ac0a96707e4a588ba583fe2e92a58c429290552be4aa88f10ce952b606c82e4a957191c45d54a987061ceaa52d4a5294f082c0fe8b5ea94b2e4c0fc8c04a94707fc0fe8ce0a9431c6c66c549f8e36304aa4ec71d12164ddc161549b885651e2a4cc6f1096d525e214833f29054ab633481a3094a4ab40fb54958d2e1c02a49c347083e1e0c45d8169292349b41b8548fa42a22eaa46c39129171024170548988c2521e20282e0a90b02ec0f85483888e202423354818c8e1e043ec547f8f0248c29e6d39d0dd64f32a3ec44708c951ee47785c2a8c7032ca315479867211142335477894a17daa3ac197074d51ce1a388a2a8e319ac33f546388fe51bca318516a8df106c32280cb28db05cc0f8546b8ca219faa34c3e5068211a2a33c88711cd51963e2882112a1518e46b884aa8c31bc425d545f915e2552a2ecfc103e64122a2dc5050c7151664a988d70a31515e16f82a30e6551562ee85d928a70124a0254518d861e6c34f8732a89f0964187544d80e212e2a25c44307b61192a24c6b920e1511e0ea935ea88b2b1455c80f5156941f6271907ca887014408c807aa88307448378861000150fe8d884df238950f6097807ea8771b0429d521d80d2487240bc6e104a919ce8388125264d13f60aa818c88a3055c1ab421b80d62c4a055c4fd0156205c473862307f215943398451043550e60158125264e5072a1bc301110620da49ac935105950d633687fea86701b49fd54318086054267dc5c119f550be411890085f3066440942f78d5e00ac36a8051105a20ac95f8109124208d449c88c904ae0d1c20d82f705f250b64518875058d50ae34c93cca853153c991541186ca08ba366c6cd2821509e26d853aa76b4ed40c654258ede0d5aa11c0410319508647b85eea83f011424d541d8d5e41c2a0dc6cd00961282a0cc4432419505e05892e285571c2c15554158d3e1a3c3cf53eb804e01449f554118096127aa07c51f0c714fd626c8946a7d31ab49df53cb8d7e13944a35085809242124a3c045128d4efe24484870c8a16949cfc5192737235c48053978db64e5a9c6c6db126d4a161b39284a65b01c443352d98a0e4a2e35c8486a1231b9c84850a78db6009c08790a6a50b1adc11a44bd8d7212f2933c6d9004e049c2a69322a15b) (ReplayFast.packedGroup 6 0xcc23b8e2104f634d42639560aacb25a423b8e2108ea38442628921142a219405188311a6a558e02b807eaabb18ac31b84750a8a5574315863708ea151415c8a191a9e0ae4359847708ea1bbc200862b0062144470387571c1e1c6c51387eb245209ec2608d2b2ac3015c339555d88ea557415e8a190a2236cc137955f8eae383aaaecd3f04de1d5c6a8555b83d207ac5038a050045556615c8d3ea5f3196421792f8aaaf09641ee829683c706041f181e2aaab1b1436185d8aaa71c2431c5551844a088c187554f8b56176a66cc38719b155361528314aa9718fc92f55498f1a1e4c35455478d321a343cf554589ee13bc373929091f7208c47d42cb8c6618bc30542c585960fac162550d842252960ff8ad6a2fb08444b94ee1a2fa3b8426391a291071f34a8642179106085ca5255338c8e1e243ee92fd2489528e383850499bb0224254c337029d085e44182170952528a66dc3ff07f6096ca6e4cd98d960922661c25b051d329e1ee825f051d0c5e33787fe86270c5c202831298af027c14c49198c7e52bc48c44a99106085c2548cc303fa315ca99863b0ca6336432a8ce30ca2337439087cd01961084653894b12a6255446b882503e2336c33484fb115616f428d553383fa315ca99954519b613ec065864d08421c7c2b8851911b6213c0f881612a2155160fe8cd92a6653ee2ca9364994f193c210953303fa1f6445d94fb194d550e2d288aaaa8309641dd550daa1a1f6a67ec7b719f954fe12c9403062154f60d581e4aa771b0412454c1879a5302a9cc33702a154de2268800aa6b10541938454a9f31e9496e4cc387c653dc1ee8883042e12a466154f5866e04e418a4cc3878254cca9a81fd194e338c661864f068e1e0c45d94cb02c205cc66e94f929e954d6329865103fa315c6538ce319b22e8466e553383f607f45935531888e2024a334b878caa2e1aa69c641117549be2158447100e119a634c21b029d2cee3c483709107085c634888316752cf6222926e910731a444182170952534c404851d0e7a53dc59e84210e3a07ec485895310f20f94234831b066a48f4581856b244a30140658653166954be39c9202aa2710ac405944a967b07ec59e54d383f62bba634c883042e12a46345467884e0f84232542d863e0a7438f80cb058d3fae14e80f506013cdea89895098d331a41f28341274533f60d683b8999b19b433f4cb59e6e07b47f54c69a8ce31a41f28427196a10ac20881ff19fa1f3438e890b0c9e1e0c4a5895112a625544488879104a027c1a0846929a60f1c666952b285a110418f829d05860d6c45154d38822534c0f8837504520adc14c828f21f21ba4a09552591220dbaa91c447100e119265ac1ff1969547e40387e6a9ab0d04906546787ca0d0452d542d83fe324a634c1ff18d14f5607a926d8602519c2b24ba3888a54925d0c42128de1e2442789572a452e1e40587e896fb192c3ed49ab853a50b244ec77308a1220e10b889d110612a40fc89aa96df109c23249ab96de26ac4d68617101219b45d3864f0e3a242c4a9895510f2235c4128b7d0d022e842b58595173e032c92f4b7d8842194c3288b9f1746032ca379225170e2df42139478982b24fc9184c138e7a1472602c80927a92e9607a94ee9583228c43a82c2913b07e45d2488383f22b0241bc43f114a20dc44e888329a92fe642c888496bf49b41b74ad98ca251c24f0c5190c3a19d210bcc13180a085c60e89e107b22fe41e083e507be2d7ca8f8be893c3304c60289e115b2296a5ecc25906212b666098c0513c211a42548bc5042e307448589511122109c5f484231012306c108820d0f062b645af809f182a0c7c5ec952b17f254b61a383c729a60dc2a95c3ff07f60ff412c83110fda0edaa94c347078e0dba60acc13180a278423488091836084456c820d16be12a45e2842717d2027c10b8c1d0f06242c4a9887912a2224438e8423182a1bdc14c822905860b2c1f981ed06e5305610b8c1d09522f144858953125e1c7460a876493c3304c602833506822f6456c84a9178a085c60e89dd8e3a108c48580c112a621e491242179826085c60d8c0513ba278430b4217982630142158807088e11941f28c13180a10ac5af821715b2111c40395278682119aa92c3392419489614e831f058d304e6099224aa471c8432587dcaa3b192c48c4c139826549aa8cc2592a2b0f7414754a787e60abc1b74c158af2305292fc4fb0a31304e2548bc5082a497c3298c13019618ec32a8c1d1232255441281f102c2194460b946f17d2529ca7fc09f29d70f8c0f3525f89522f1420a925f26ca15ac2ca8c13182a13ec38f8805183a192c3ed895311ae032c28c525f89522f149ea8c150ad6165460980cb0c9a13ec193871f0a322354496866d2a4a1d8228bc66b0d0112a692f844f294a497c912925f0952145ca934ddb8cda200a28bc33d0952376c1ee809f07c62fe4a7f8be9068e53dc28b549f904e251228bc4a91826193492f84171bb60f041568c1d2a2a527c3c1895112a6532c44888d703da05cc0b7836f182e407432894eb0a2d545632795229bb712a492f8ddb183a084ca7b8c1aaa2723bc2e354d382c2079aa5ec1910be5241e1329362903320644834ddba4be489492f8419095252f4a8e8c1728fe255c45c842d29a6376c18d832117b2027c11c9518a9a7)))) (q (q (ReplayFast.packedGroup 6 0x50cc70e4f7d804a2bc44b3850f1c6202fc024880f02c63622725c00300a203342878e4a9caf1acc83888651062218c41d8125057a19cc9f58003019a143c7188d6d1c36136ca194dbb926a1acc83888651062354c064802503d64af472b867327d6015c02a8d6b1b76372272bc6e31c3a131c9bd8e0a98e31acc83888631076049415e802518e203340018673098248aa6c1ce1d099638aa638c02518e2143c6c18e2a9c9735b4a198e1a9b071b8c9bd4c718a221af435986e31c621c0426084df0ce6015c70349359aa6049415e80c9004a100420682e50c6e07a4315863503d6392c72b92cb008e1b0411f82830a8a31c449a85111bea371c6c281d100aa01ec4158109267e385c3b585db0f3d24d63718c49245213047be8d7f1b0a360c02a86b1079e24d403d4f7d8c5618d40b985db18d531c631586370a8a100431a87eb0bc23df46248c7118d61e240b98d929efb14446fa8e151b0a0da438d8c4e9caf0af40128401081a0b943158dad00aa3df43f58dbf1cae1b8c03b86370c565564ab1937b0a89558e638937b0f061e040268c49030631aa7bec1250d7a395c7be95598eb2425a7bec6e326f61c046d984c10d62121c72dc8bf00fd395e37185110a1e36cc9bd90969c9709bc6db4dd183d636ee186810a9ae714447be4c4b8b820dac6254889a57e22226a9c74d1c8528761d69384943737ac0a34a1383d6396a503c6370c6218ac31a81eb039a510c4e3c10b25851c5e0b58b70819307a40f587170192088496595630046271c50382bd1b75281e31586370a8a10342038d531cae281c1888dd105e6032c5194a0784de1d4472549c78802103417280c903d607a411080230d2609242038a13138d032638b8401081a0b940f4840703d6286c5038e5f274228741888223004603246b98dbb8e9a35526b9c5112acd032672f8d531b76030c0649564943b397c0f481eb2ab6556450e8e571b760bcc17a80311ba235cc111810100460434ab24a1daab607ac08581e903d63974111802308ea2872ab3c4750e9a384aaacd55b03d6355417a810b1a71397e72f95591aa5281e50d871708021034172863703d2101c31581eb0a8a11d40118223062237ac72e955b1cbe281c6a94e5f856e0af46dd4e5d9cba0bd41788dd29cbb18dc318862b0c6a358c17992c29bd707ac0854a1b8e2e100420682e50c6e07a4203862b03d637ac6a18ded1b5e397c15f854508ea008c11183111b86556c17d810b1ac91c5e200840d05ca18dc0f4862b03d61c5c6f58d432ac636bc15f8e5f0a8a11d401182230d3a270c6e18e5d0466378442f86e100be042412a82eb0216286c07a8d649cbf36bc15f81e903d64e8428785111bc6377c23a802304461a5472f849caac7350c6f58401081a0b9431b81e90c5607ac11092cb004615146ef84770a221ac40198de1143203044bf95671506121c05188c51a4e20ccab15567898a131c6f482851a4d37f66e382f11ad1281e6a08d391a7e0bc415c955a8e2f281c200840d05ca37f40f481eb0e2e0ae415e8d3f0442008cab387591a95559e15e84771a9207ac0f482b91a7e4b2c6a38d412ace017c3708d351a3a00b4263955caacf1a8434d9561881a101c980555d83d6042c93a82eb021a4292aa8d32900fd1c5e200840d05ca281c38b862b0c6e1514aa893a09427483c0fe8a12aaa307a4200862b03d65544011871b144e1fa440388051426084c5115551880218ac38d8a250fd2201c4028a110426287a9d0c1e903d6285c50c80229c6338c4287850b1a8d38c66a585111c11388693a81e903d638467088023138e027c0fc899c9c23270c04f8d1983f2266a50eca1d1432271c07a8d690a2234e238bca07080210341728dfd0c6e07a431581eb08ea4b2c011869d1436346472f8543142e397438b80a312ca15cc0618d4a8e2f130438b85711a9634bc84b8e1b0192558268cc401081a0b940f581e908ea008c34a8dfd0c6e18ac24e854303d607a423a80230d461a7496584071a320a4c69a95510e8d34d609d92749a331a7434a8700940f100420682e51bfa07a40f58d531ba2281c01182210d2a1a746dd82b71a6a384472e8e21143638c468c886b257e50743808e4a9c6308846a98401081a0b9431b862b1c62285c2a18e5f89ca139c1494e318442030c4b280a3052613942b88e309cbb4ae46c7c4dd09b60a4a69ac401081a0b946e882211b76354c15b869d0c6e18ac23e94490a8a217c50b81090a1a030c71889651a32388495c92bd01460a4a68cc1eb0dc2017c68c4a07880210341728dfd1ba2354c39e81eb08ea11dc7088e2100661b8402f8a071b760adc35c930f1b1e217a503cdd108ee388402f86e108ea3844019869303d609245038e4b050a34d409284c700fe20ac6c7c1091a334e9412a93a11ae5281e6e884771c42017c37084751c2200cc68c840d080e13143568d8f1cba230c4668489090e2cdc25584ad0c8a14242d28665114e237c2b280e905e20c3c0658a069cbb017c37081eb10e23f6412a875b1ae60bac7188e5b827604026c7c4751c2211dc71084c50dee374402f80331a6a0a5c092837f070201fc6c78e5b105a4a0c67d4dfd8c6e07a431581eb0446008c23a85452aba354cab38dbb04d609bc6fe8e4b0f7e397c3f68e5caacf11d47088033056e28640619565aaca392c23a8e110d72) (q (ReplayFast.packedGroup 6 0x55946988de52aee13046db812f09be36c4abf882d257e4a1470a94491aad37060f581e9017e1aec39b86a10d46008c01287392aca34c45038de5081a101c3ef957709be55e46f5831104de040c260810d2afe55f46e0557f80fe015c70e557d9ab620b495f94491c3136c66a28df71bea36c402b957b8d7219caabcc1470c6202fc39c87df0c5619fc2ce5577817e525635d94950e6d559635d852b0e6e1a5c9bd5305a60a033299dc59324e9349648e93969a1f164c3804a079bca02fc3828a071cd24cec35d80850a0e55941378d0f1a3a349469582b7289200c4431883b1a76374468f4d0f817e1c1435d80852aca09bc371957327ae343aabace1d098e382aab9c02b004e34fa687c1eb017e1aec04287052aca55cc2c9810304de141c7348de51a1e015caba8db31a8e049415b807f1ad220b441c8d3aaaeb343c02b80bf0e0a1aec042956504de141c6f281eb2ae6164c08193e300fe20b494184870d7236daab9c0bf2ad31aec29d55658dc655943804d0f817e1aec04285070e0a4af43718e691bca381c6a48d0f118a121c35a86b91c4a36d413795652451343e09288331a1e4fac6f58d6aa677142471e4cd9808e3362503c509140e38f2931c477256539563f68e54940f34c428480bf0802103416f86c7140e498c95e80bf0e0a37943718d4f1c3a3924013812500ae1b7403f882b02124cec12a826f1b99498e6988509017e100420682df0d8e281c0f581e9259609bc11d82390e0a1b8c38095650e66397c95e840d03d21004203862b0c6a1d1c3f6830f0fce49d43cf810d0bb606140df80011056042498a8e2924c63762ab2c40d080e07ac2c9874702060c3a503c1eb03d24b2c26093fb140e14ec6994a078982281c263853b1c3d281e260853b1c1d142605f840d03d210040f58509140e5594ab492cb05be39a2ab4c4c127f655a4ab8c4d31c1555a669684c51a5555966988509278313547155071a0e2134c26a8e08a0e334bc2678d2a940f281c2848de520e21354ab24a078a1213046f280bf2ad24f0426984cd1a9e103420380271a264ad418a87511b7a384ca0e852b28a621946c88831140d55a62848de52ad241c2ab7c0cb15cd55a60f581e92596379426995638ea2384a95ac40d080e07ac08592b5270150be416807a8a131424733ce671bc939ae08581469ccf1d447214d138ea2388a687c02727d601fc6b58055061a3722284c0bf2ac6142468781eb03d24b2c37b8e1d1cd64fea687c7050d8e088431884071c3a11dc37686a925221ebc3ff4509aac607ac0f492cb1c1634c46f295692ac6353c09280270da64c8c02b807f10564c547338665105e222c41f8109105a4a0c05f87050e7a1b1c2b586ad0912121c32285a50a0e142439b8733055a344c68780a9127250bc377874705d60cb40fe80f6a85f37643f687df1bae1eec6ea4d0f8aca343ca174d138e7a07ac074810b2aba159418688df1a26229aab1d5631a9d39a63628e68aac734c46f295631b6d4a969528292aadb13c410b5569aad23792ab5c2eb1bd555a63ad8e2aaacf1d6cab2c7511c69558ea1c875100aa01447218dcd1ba235baaafc133024a352a9f1c119024a34e29e0cd370ea23792838c7511a6d016e05481130aba016a735c0bf0d8e088438281e90c56102c31a81eb278213cc01186ed008e1aa43f685db20e21dda734c52b0109398e73186ef0dd6375a731ce630de6374a733c057095938163f68e049ccb39947308e670fda39a2732c6c31cca398c9f18e6a9ccb1b0c3b593251cca3764aacc705265d26a64cc81fd13514f0623a847709e53c660f4862b0c6a061c78c8184a6c31b14725522b8d5a1abc6ef804b1b5d41c63ef840d08024e5439d8f7d84860b7a72fc1e903d61a949b04e4b8a56127271bc53f0e6d38c64fc81fd14e936ee0f481eb278135ce206840703d61b8c37483110215354e11d87369897218403d40bf817e379238bc12d0a1a2bc205fc0bf1c810326200840b18d605cc38b8c4907c60e2205fc0c9080210341728d53017e35cc01d8c4b03da362a6b9c0bf1a6134ee05481130199312e31b84010c56102c68e803f007a00ec2a28e5f0eae35446258d3b1c6202641468b711a8a0e241e78c489a771b8c2759228989734ec69f8d47080218ac20586351aae0e442f08c4a817f02fc6a7493580ae07ac085830d1a82058e370955c817f354c06480250802103417280bf126a36ec02b81630eae35c46f582eb061a373c37082552aba21ac26392bf1c1e08cc0258db882c7015c2378125004a02a43ab8d731c1e012c0248db91b1a0874119885f10ca203c418816300f535ce09284c71ae536ee0128dbb0eae387a6ddc2bd0c6e18ac0f586ed2572130426c85451c9638dc0859275061a165c6dd85111caf2f1c0ff8c6e9b77383c6dd8dc69c9704946b9955e9c6f1d5c6b84935817e24d428787571c5d24d631b862b0a86049415e80770802103417289349b77015436a955c98e3130426a94331c3d24d60a88af0817f049415e8d5301920094200840d05ca18dc315840b126a08a410e86b320e2217c432883118e236ec2a18e4b08de015c339807b098e132c7048e3700920e446c4836b189202fc0b1880e9c9718dc31585430d6641c4432883110c620ec42f821d024a0af403b8025080210341728e570982392c03d8f7d0296) (ReplayFast.packedGroup 6 0x7a40f581251a7e4b2c9438d4700fe20b494184870ea61a1c6aa93230a9e24d469c412580ae02fc35d8de5081a1004114802b05be01fc416882b25064c549458d470ea635549e88d2d1a82502c370955d1a7103266f28509140e001403e80bf0c6e1034200862b004e20e4114896705be032429f8e0727a2499c70940c9940e04946f288390802103411482df2abe00145208af1274231940a58049092631ac0648a1b1b0d290623a8401081a08a416f8de5140e557c0f481eb1482008c0a8896494831004206822905be37940138a072abe0014024848f092e2bbc633814b1436361c0b58173000221841174a1b804e07ac02b92670ce601fc343882d257e08bc085955d02e635fc6c88259162520e66f28a070a12001403e80bf0c6e103420086310c5618d441c82df1e36015c013955f0d76499c03f8dbd10564f4498a93111a5a286a41cc125004e3794503955f017e1424002807d0c6e07a431581eb259614fc540826f050637246fb805500fe20b4415882f107204244458d3b272e2902540ca07004e3794aaf80572642015c31b8a070c5607ac0f492cb0a7e04940138de52abe1424002807d017e2a0403f9267105a20bc41c888b1a762906137822103d207ac4e387050dc64f443a3823b04720bac0118a41079a0cb2540c0271501271e31b840d0c62101c315863503d60c444e34a8180ae09bc1418dc528161b84aae8d669437015c6994125824a20ac98a8109105a379415b82ad004e281caaf80bf0a12001403e86bb14362a049338cb31b7a4f449888d2d1a6736b4a0586e12aba3582696c4750dc607a40f582230046123c3804cb3a4ce4a0c15680270c6e07a4318862b0c6a07ac965853f27a2384c24386872646153c961955d04de374a540c2b7055a18dc0f4862b03d636d4965853f27a2388c9cb826f1b91286e6f28a070a12001450d807c824b379415b8a070a12001403e81251437015c02a8dc904de36d2092cde5004e281caaf807e80fb18dc0f4862b03d635446998e2f1c3e009caaf84cb08de015c092807d056e36e411092cb0a7e13c47078a81150602f401180471b1a4cd4941881302ce121203ecd511a6638bc70f955f024a015c26580270c6e07a431581eb143636e411092cb0a7e13c47078c651506008c02382431b1a32cc0b4817300fa22fc2424a1b824a015c265802703d6499c03f86731c9a20b434388391a7635c4aae810b061a373a092c0570996009c0f481eb0a1a383c9658db90ce61a1c2b89322800b281c2848de5143638bc00287531c9900166f28a070a12286c6998e2f1aa207ac0f48477024a088c0118025017e18dc31580050a7e383c4b38db90e0a1b1c6a9496789a234b2002c0bf0e0a142450d8d5103d607a423b81250446008c5038de5081a100436292cb05be36e410e82b70e6e01246c68d332abe35440128507091e125ca19814b1ae22bd44b38051015234ec0b380049437049450380bf081a100435d8a1b0e0a09bc16f873727624c426abce0b09a238aa50dca071c5637943a98e42824b281c09284770c6e07a431581eb1436355c965853f258d355e05f812514361c1450386bb0c6e1034200862b05be4ec471b4a1b9436281c6978de51a6f1d4c69b4a1b9bca281caaf8125017e1aec23b8637081a07a4200862b03d6355c6a080552aca286c29f928700fe20ac084939724c63552ab5c07f26524e5aab2cd57140e352c2688a1b1a8d355e09293df1aad4f8e0248d88a7af36240e88df8a77301549dc9396a58f02fc35d840d03d210040f592629aaf3794503955f024a02fc35d84770c6e10340f484010c5607ac50d853f1aae498e382873705be08849594d57804e373402a807f105604249cb8e429a3f009c68f8dcb1b8e36b4696d44924f612f268fc02700aa01fc416882b257e04249cb8dbd2892384a50dd2c7024b281c2848de503d207ac6a88d331c5e373c50d8055024a009c28684d100fe20b441592830212121c343893704aa55ac6b84a078a12281c71e4a1b9c1e4b2c1494a07940e379405f840d0802101c35d8a1b05be355c68e8d3727c6498c696826f06224f5c02d8deb1a3d4f8e11d8dbaa7bb1b94401533b9a82374c6e4805b1ac5498e11081e903d6498a6abc401081a286c16f8a071bca355c1378e5d27c6101c18a822103d207ac11d8023028e25b294cc3111bd54a1e013802d1a8d355e200840d14360b7c50381eb081a101c085826f0621286e6f28d31025e281c05f8d311aae4a1c35d840d080e286c9e983109cc331840ff8bc29437281c05f95651a62355c94386bb1bca4a6450d8deb0802101c7308b0327ba55d294ccdeb1bca051c6d85287817e55946f28637081a101c943859326760c549f192991b6336c4190831f15d94a666f293e3081a101c18a8401161a398672e827908c1370694c8734961b2c340ff8ad09aaf02fcab28d310d76281c6f2840d03d2101c315863503d61cdc35086a3004637046ab85d904f20a0c188804d1bd64f8c72e8e6107be0f940c44e619bd637940a38db195ce0c9c5804d57817e37040f581e90d761cdc35086a30046009434b95651a62281c6f2840d080e355c137804706221c0426084df1bd64f8cabf882d10564a0c98a8e611b62382a730ce251cc24f3c6bc4db199f6362a6abc0bf1b8207ac0f486bb0e6e1a843518023004a))) (q (ReplayFast.packedGroup 6 0x387c6e7840d080e0c447268a1305e635c4577c55d146d28be23b840d080e2bbc1888a131cba28bc2628d1295df36ec516c40d080e20e669a830f27591c5e05f840d080208843518966825b1b1401f84e71c9501f6002807d04462a040968d4b017e20e438286370c5614fc20681e9080207ac13682df0e2e008c34987368e2f00ec0f68d88825b18dc315800500fa088c540853f1bca10340f48401081607ac516812d04f609dc13682df162611dc011803b012a027404c838915de1c5c2678a331b0a2adc0b48ae88e2f383c6dc82b70e2d2c4e3ad8e0f1b72387c2868033056e1ae498784c3151749ec2434a2d800a01f46f2827b162520e66f28a2d10723544520c7511aa920e66f2800500fa28b41368b35148218dc6f2800500fa18ac1118a810a7e28b4200840d04da0b7c59a8b37025a02fc545809510722bca59bc22303d207ac23b86f50046027495c4b359c6a1d44717483990722cd42868717012e319426184cf1c3d2cd6703854d1c252a2e0f481eb00461a4c350873694830adc3a98dbc946728cc6a34a2d80fa09ec00240c982da54ca03ec07d0192319a089ca8b2ab5032603e927500fa379400281130802103416f8a2d019228d40519432946b18dc318862b0c6a352415b8f1a81930254710407d945a1004206811305be01f40028de5017e101c1878a41019239747bf8a0500620adc518941d10c6219441d88c3146a2cdc6fe4a35825a1b1401f8a8112ca028c24e85071a7635ac01f8dbb280128c66b882f11b9d28166d682f11ac103266f28a41080e10341878a2d0802044c16f800501921a7450282b7019636d451894012621032603e8de5148204b4203840d061e28b4002863703d218ac0f58a810a7e032451a8022951702545734a8183d207ac23a803f00452906203840d061e28b403e80051bca35246a08d3902420bc423b81e903d628d46dd80232572028c4b54a358c6e18ac01f853f012a2c14583856d013a2c0a516c07d000a379420681e9080e07ac5408a41061e28b46a08d390242153c1788a35160e02540114a2d880e1034520830f0c6e2a04200811305be01f40028de50c562d34516853f166a14345458cb3056e319404b8716996704b46d694071ac21b842a780a905e24f1a545c1e903d6008c9d08cb3151528b6203840d061e2d3409681e903d600fc6dd80230d4628b43a38e5c99670adc2a78d60945b25ac0518a2c969b07a40f584c3166a00fc6dd80230d461d1c72e8a05146a0adc7c54b359b6635a46e382b70a9e0bc46204a4180fa00146338b4d14812bbe59a80cb15dd290652084c91c792d3605f8401081a044c16f80050d7635cc9e88b4d2621319e206840725312c4e3ad8d5095031004206811305be02fc31b862b08ea1a4c3508e3694670adc6d9411380fa00146f280bf0c6e10340f484070c5607ac11092cb007a14fc6dd80230192044c1878a8114664eb472e4a33946628dc286854f1ad12a066a08d390a9e0bc451b411380fa07ac0f492cb0c6e18ac29f8221000a00f401180c91bca044c6a384c3148349d44d4c0a3042d14264de81f913f9044e0f581e9044200f401192cb022649d41408401080e11846fa845313b6027c0fc89a8822704b428684c312fe028c54140c988ee001420084071a92381c28689e703da07e40fe8d87135e298c0ed846080fb00140f481eb0192386c23b807d044200f4011407d9482352c6f292751ada044c03e40c99a96379409480c9000a07a40f58a41259614247044a419a9600146f2840d03d210040f582df212e0adc50dc0951c21281e68c89c292cf0b7c39b4509850a028c7178163898a085a064d27500fb372c6a580051bca10340f48401080e07ac1878d6d05e225b44b58023007a0b7c84b82b715cd00166f2840d080e07ac5038005019234bc70d955f02c638d403e83111b96042c179814b1ada1574583407d940e032469780051c36015c50d8de52abe352c284807d03d207ac1118967212e0adc13c8df91502290401184751c12131cabd4a4180ae290402484c71c112a066fc8d8927ae312ca084a41856e01fc339882d0d724afc704941127c5259e6f28a070a120014137807c82c7259c05f87051bca1424503800500fa1b8c3a380c91a5e386c02b8a1b081a101c520830f02c6372a520c0bf1bca1424503800500fa10342008a4104de0b7a520c6bb27a234b49884967940e00146f2850900fa02fc2609568926b381c02b854d0a9e384c6b487050dc61d1c18681631b8d03260648967143615c449a48399072352250dc1e903d655cc9659286926b259c0028a1b1a92132c6f28a072abe032428380bf0a1201f435d84010c564c8c36786d90dc21b746aa8d411ab21c1449a82230fda1ccc0a58983031d286e6f28509140e001403e80c90a1a286c28380bf0d76379420681e9080207ac3a985851c26386438293d10e660b7c4028221153e4aca50dc967004e3794503955f0192141c284800500fa02fc20681e9080207ac96582df27a21d4c2c08dbd1c46015c99186870ce5259e06485071bca1424503800500fa02fc20681e9080207ac68e850d1a564b2c16f93d11a6d03260648d30824b0f8c14740c9817e37942848a07000a01f435d80c90982132c3a9853b1c4503266f28a072abe1424002807d019204946a448398a9a3552092c0571bca) (q (ReplayFast.packedGroup 6 0x13c01e805b099a1b4c72a8d4f004e01fc991882d10564a0c98a8e171aca098c3a88d7484c701bc6af8d650e7a1d6c1314e17800a01bc720854f0aba098c6d38e038e0a1bbc6914263809e092c72086c7002a005c200862b1252398c7018e171c86382c72487050a56098a70bce351c721fb471d4e059c2e1fb470c4e038496005c35684870912141c2dc8e0504d6380a702ce410f823992701cdff1c0a380a72ace551cd3009c6a74e559ade1334002804f007a01fc41581091bca3f646e64d718d5a121a02dc005009e00f46f48d511ae2009c854807f1056042402d8da500de373c370893680b737a46b88d51000a42a402d8e4d007a013c013807f10564c544948e551ca1098e089873281f334bc002804f007a390420684072ae628cc03f882d257e098c07c8e4f84b60c3a131ce1f1bc228d44908db481f3001403b829304c600f402795731c8234bc519807f10564c5407c8e4f214e3e2ca1c8a409c9f4eb472040f9800a01dc149826300de00f402795731c8234bc519807f10564c5441692bf002a37a46dc8d511ae23694a24867300b624a470786b71c9a394407c8e4e94674cc451990a91c3e13542698e1b1c0e39a468950a9899a38f2853cd61279e36f27c5ca331bc235946f48ded0da2397e2ae93229a5f001403b80731a5e0a4a710c4d926c138466f484d31bbd37f636d939704aa0bec6b24d2f880e0014036840d00e60c3c038804f007a390469780bf1c4237f46f68ddf1b8635946f48d4309a6429a6fecdfd1c2235d43a88d709c23384441581091c9624e49c68e4c9c97373c71bc7511ba5388626c8df89bfb39042608df92ae238f2697c005007a37f469793c11c7934be036807100e6013c7108d511b4a35c46e78a311a5d3886027807300e201b43ad80f79ada36846a58dcb1c22009c05482f101ed384600093eb1b1137f6002806d00e601c46e18d651bd2350c6cc8de3004e135485493eb1bda20ac08493831be21fb46f94df98a564b026f5c6ed0e8d37166e582f11ad9363699d8dc29b13071c69e4d7f822e048c69c4d539aa635ce0fe81ff14f1354e4ed821313f90c9610883249a8f14cc9a449f9931207ec4fc4d3fa69a4c0a69bc6bb0e6d325e200862b0e721cdc36187e693d307a40f586a10d46008a308c631032218d43088407081a0c3c6f18d651bc2370c6f68df113d20bec2f68c969a6b1bac3a3413d827a49d2699c2eb02120952697c02727d602a407bc0f7105534b636f92529a570bc40e5839928864ca41284d27923a4c3a68ec04101b920fe0f481eb044601cc011480f8d7200dc993930e860b0c14083468985f61b6c2a9938e81ef087c41f810904aa094407b86890332203a68ccd19181207e45cb4d19841607f45b14cb385e22c12638c06d1bd531962658c70969b001c0854b3783fe301a516c06b02150c961928a2c966b07e45714b139bc638d49cb8dca95df193c21287da9537378c2a68de0946737a42668de09437259c4f4c5530a9e388a103c9e914ca081c54d49a7934e07e44eb4a1390f222da4e5c5531aa925de20386311001259e31b86310c5618d46b692c30a9a35aa38bc1951b450c9610981fd15c5044e3f6818e817f1bb49d6407d8a560b9201ec005007a350c09181111a4e01846b2403d825e04a408e8d1d00c234e2002c401080e001401e80a5022601f41408461269901f60898005007a02949a6800500fa044c01e80a5017e16449a740bf817e10042038467081a0b7c40387388227001401e80a5014602740f481eb0226008c4af81f912b5044e002803d014a028c4ae81f912c500f605f800500fa37942068401080e1c5c01e82df047a08ec394822104da0a046dd8e5f0d52044c2308976822702fc002807d025a1004206803d05be08ec6dd823d0442397c38b87290d5211dc14082851bca101c23089670656297a01ec717017e001403e812d1bca07a420381eb02260884363803d04da0a14124802308ee272c907832512cf04a44b3432594be0c9450a49cb9b761034203920f12ef20f409d8595061e4eb472e8a3b03fe272a41ec96303fa25da089c717000a37945098129022620f415b8a1b007607b46be4a1b842e379415b80bf1b764ae451a84c5282636e241ec1e903d6286c0f481eb12ca2b3c4b4802303f2026455b41139bca04a428380bf000a01f40968db3146634d4018840d080e35a469d883d10ca5074707827b061e371c1788112951700dc35c8a8b2891284e03e80051bca085c5898a131a722cd408e8aee966b001403e82171626284c69c80bf025a37942008407012a36ec9d692b91aaa259c6a482f5051a15746a2846108a63232589c0bf000a01f4096840d080e2cd418a8311256a2c4a59ac0bf000a01f4096840d080e34d49fd830f162709ec4b34aef800a01f46f28401080e284c69c8aef05e2350413b84611b612bbe0f481eb12da2b444b581f90046026455c4a2f83fa2b3a516d50d1661259e6a38d51098a352238bc0050e2e01f404a859a9073382c71e84c51c391c5e0f481eb0e2e1a4c34a80228e2f02fc002840d03d210040f5871700461a8441c828512cd20e60f581e90e2e008c35080bf0e6e07ac0f48717004611dc6dd80bf000a01f40968de5081a100420382df04da20e45178e071b8e28b41888e1314260bcc5778d6890731034203883908ee) (ReplayFast.packedGroup 6 0x36ba40ec9591cba20740288a1d023201fa50ec82b02122324725495981d220763a8881c810b155407c805b010a2564086807324ea045c6b24959943a01cc08c8958943b01cc6e88a1c953704646b64a1d9ade04646f248bd9b0204646ae408580b603e423b883f0082362c07c8477107e016c02185551c8222f44169283257e287467d8e671c8236dc72389210d860ab4042495992b220743a88d6492b303a440e87510702378a45ec1cd0001207631b86310c5618d496183811c6915562aa805b008a15ac03b86d389ee085a2aac05b0aaa1b4c40e80f908ee20fc54d8958903b39040f5810d0266037440e927b117925664ac807e9537390441692830eb622f24acc0551b111b4e07c8477107e016c03b8e4103d603942acc2db0525155607c847700b601dc72081eb004a00b40158029107e098c29c855884c736cc6c286c705b609241bf829681f3016c03b8e4101f21c141318555004a00b401586d30ad6256429c956c92b307ac07282db1b6613d49dd46d39c8207ac519855981ca0b6c6db45559c8207ac2ac875b0da6043406f8d4701ba287415682db118a155484b46d38eb6156472086d300ae01fc416928312b228762838d711465256602b807f105a4afc72081eb01ca0ab416d89211b6d1b4e72081eb1c3614cc6a3813901ca35ac15682db00a236d403f8861124115667208705000e1564369850701ae25649418d710eb628ca2acc043008a001c05d86370c6218ac31a82ad01aa256494192bf12423c6c6d9812f0ab125664ac882d287925660f5805700aa01446e48d6b12630c3408046d38086010402280bb01c60434369882d00fe000402b805500a606fc7038d871b6a37246cf86ad288228746fb46d39c824afc3698d851b661abc11a873706d61b0c70a46d3a50639042ac8d8719f6389436187368ab31ab423680570da601fc991882b262a12b454d87cf0fa2344410e881084c739040f58de100ae098c2ac807f105a4a0c95f881d117a039402280412456377c6c0848919f616e46f79395192d22f628385330a72378c9838dde903b390415682db124236ba2acc1eb1261098e02b8e4103d604341318025005a037c29c8dde84c7043472081eb04c6037c6a380dd0a0e14e46f182ad05b6377c9838daf118a155640e892084c704343698d1501760114021922b1bbe36bc13180e3055a248442f8865262a230c25584ad090e13ec332857327d1098e0228ddf24561b4c72085070a66121c6f188bd262a15f425540f980b6390407c810d04c637846f680570ab200942aa45599bda351c3a78de28aab1b4c68a80bb1c8201140218ddf1b5e1d3c6f1853301c60ab4490885f10ca4c5446184ab095a15642aa93e884c7043472086370c6218ac31a811902661d449618e351a8e001c93a40f980b603e44ac8d13017639040f580570da64c8c03f882d10564a0c95f9315095a1d4468d8c651536384c1318539124234be15680e495371994356875b1536121a632cd1b0cca02ec02280431c2636f4356928b0eb62a6e27d93be94830b6c84b4a338a6614e470449599c820094016802b0ea2098e0f58e13146636f207cc0f900b639040f58de11bda1b4c1318f8b1263009452042639bc2088c035826326462a6c1c0c13924e9098e0f481eb004a00b401184751bbd03e602d8e41081a101c0f5831101f2015436a82631bc237b44ac8d65070224c49918a41805a00ac6ef8daf146714e44e3c2db01c924c654d8139020d0e0602a8007004a5572131c0f900aa016c05d87511a36098c0038025008601fc6de82f7138d098e3a88d1b00aa02ec72081eb2ace14cc6a380e502720b6c6ba8dbd00560bdc03f40f99c6e370a02dc00500b601ac07c82631c96370a131c00500b601ac07c8e411a5e098c1c08931004e29046a149318daa0014027803d00fe20ac08488c91c860bcc6f0874126450e06002804f007a37a46a88dcf1c9a009cab540f99a5e390407c8263946642a41318e1e81f3016c7208705000a01a40358d2f009e00f449880f91a9237246cf802700fe20ac08488c927060bac69a8e2681f300f4002804f1a5e016c03580691c821c146328931070203e43f68d5a870339043828631080e009c03f882b02124c546a58d991b2e50e44648d9505d6041c69a8dab0ffe1eec99f82171b52366c2c987df070251426a5ce410e0a24a469988c905d634d47244d339bae1fb46ec49319c3e35446e78da5004e1b84498807f1ca220ac6998d3498cb3904382800500b601a40358d2f18ca352c6ac8e1f1b9e36944988d351ca13566697805b18ca0014027803d1ab221c44188e6900fd3566697805b18ca352c7208705000a01a40358d351ab237246cf93831c4d3566002805b00d201ac027803d01f2009c03f882b262a35643ad8dcb1b4224c471c4d599b3224a46f84d4b800a01a4035804f05d6352c70f8dc91ab223226a5c005009e00f46a58d511b9e009c37090a49a970014027803d1a9635644648d898eb6370a6acc005009e00f4438883100fe00040138d889a97352c6e580272aa22322632cc651c5e133470d40f99aa234f46a08d59099a24c202dcd2f01f2016c7018e1e8227044c3188407081618d43bb87df0ffd380e6b58de11a92390413193eb105604247ec8dc9000a380c689426389aa386c26084d31bf2381a02dc0f9000a))))) (q (q (q (ReplayFast.packedGroup 6 0x143459040f7809e005c70d883f00e201b407b4113a622016c17793b10156379402d8e412ad2044a177d311000a013c01e80ab1bca016c72084db1a92009c03f882b0212044c45e806b00d237246cf8e290fda4ea471341138ea6388a055c0ab004e353c055802b022636da131c73312521aa2089ce4100b600940558113094601dc0f582db01ca14e44ac4113805600b40f580db250e36cc29989c68157015c012805b1c8207ac33981130156036c2998d470272039408682ad05b601fc4159315214e203c6b493cf1c2502ae089867300ae128c6f2802500b602ac137826310d201fc4159315214e0bbc4b38a1b279e38d2177c05700fe20b49418e4103d64c8c25586d9055a039428385392516384a131c06b03d607a4111802308ea128c03b8958815702ec02b846f081a101c18888c704c603a4633810700d2043403f9323105a20ac4178109262a217458984ad0a9a152c68d8dd31b4e087c40b93a7038e17a417782ed073e06740d180ab1025098e46384a310d24c8c4b38a1b04c6372a089c6731bca390402d86bb0e0a1b8c08987330e6a141c2998539055a0b6c35b8e410a7214cc37187050e8e0bac36e830d10d2096c520486982662a6a36ece410a7214cc28380570dba04cc6e58a33102e21a494546dd80ae01fc407882b1b8e042440b46b780ae425c6d9813300fe20b441592830212121c34393230a9e1d1c6b082eb061a205c6d6411380b61b8c72087050ce6015c01286bb081a101c0f58113143a043403f882d10564a0c95f81090e8e0bac40b86b7061e4cbc55d80e504de141c29986dd2516121c6b090970d0e50a236ec4751c821aec38286e31272128c704893526461b747024abb80ae39040128673143a043403f882f11163794156832d089e2aec10b85971aa52aee03b814e9483015c03f882d257e128c720930f101e1a1c704893526451ade7208025143a016c09c830d29ca290415682db1b5a4c3c6ec86b70fbe3752520c6bb0e0a1b8c089893903d2101c0f580e50a0e14e46e3928b1b5a08841248023241e354a50ec1eb01be1cc406e4939802e4ce2089c6e30e0a1a94353811292531c140894673800a390402d8673117a01a403586e30e0a015c01e807f10564c54084874705d6205c6cb89291a6522f63718705081a101c98086e30e0a348c002467380ae00f403f882b262a04246f2805b127222f450e86870db23554339826f214d28769918e430aba35ba49cc057007a01fc4158109000a01ac72193971b99231e36c86e11ba522f62518d8d1cba205a40ece4103d6037c06e8507055a0b6c6d786b905ef121c93d930e81b713949b040858a0e34ba040c05b1c821b9ca0940259bca001c002804300820114012805b010a0bdc06d881d143a09e45208057127222f40e888c701022aec4159315214d231e7098d690232231a45ec007000a01040128d91117a357436c8e5e927337fc6b386d912712aee2aa81d127162192520ce071b0e36d46b58df70d720464a2044ab905a20ac95f931509561a1c36c930f1b792876003800500ee0114042881d268a04e44acc4ef042d20760038005008a55d206dc05b05ee1ba40038005001e390435d870501b64cba17bc81d010a001c002800d001e390402d86bb05ee001c00280451b8e372426380251ba6319c36c8d631273046472f481d810a001c002804500b6390412580552aea20746338e5d127220ac084939704aa1b847114939804a01fc08c8d6e926f18c42039378903b001c002800d001e1aec17bc7050dc61aa406dc0db0e0a00340078113880218ac089426380aa092c08c807f1056042498a93971626502c7114085800e001402d8e41010a098c37380451c1601146ab80550086009472082f7105a20ac9418109272e38ac099881d090e36dc7218507101e0ab49e8481d8086390435c881d1b790bde17b807e903b003400786bb080218ac38286a90226036e39980db0e69021602d8007257a021417bc1331c55021602d8007000a010c0428dcd008a0bdc13c8e0b1b6e37ec35c94408aab1ae4837438182e605ac55d42f7800e00140208d8a84c71b9c35d80f989be1c02042c00727be016e03b8e4100b6021426093bb1c2238f426684d509a641c45198e0701f2001c02192a481f311dc72081eb107e351c0728dc702720ab416d86d51ad236cc49b802b123a248205fc2210086008a042ce3d00b601dc72081eb01f211dc2aa8085004a00b40158029107e28cc13180e5103a2902042c55501f2016c7208085017e0bdc1c08477107e011470542f780b603e4042847705ee20fc02295631bbd0bde02d80f90aaa021405f8e4105ee207471a87511bc50bde6ef8dc712b201546ef8d6902320bdc03f481d8d8a4fd217bcddf1cba287205fce41146602ec0f58007009e01cc03680e5269224e416d810d1c4236cc03f8d171b8e0bdc6b440858aaa03e402d8e41081a101c0f58085103a001c027806d061e24e429980bf1a8e039408682ad05b601fc4078daf140a287249ccde31272372a40ec0850aaa03e402d8e41103a0e061c08dcb00aa31921c0c40d080e02fc1c0830e98cb1b5463249399ada0464aa8893898cb39042068407017e5574187481d810a155407c847700b601dc40e8dc31bc60154632804305253196720853303d207ac6a3802301ca043411082ad101e) (ReplayFast.packedGroup 6 0x13da5c7c44d252d2e1e348868d0f71271e4e3839096fb103c92e82a30d512ce6037894e820b01a40824b13808a1282585c3ab24712c0e24685de95771d143544a9b8f621aa2520c73d0ec503160628a358ae6497a519c5ad0bb128c615190ac943b1d0c8564a1b8c6614f2502c71b16f927e6120829893d30a7c90549cb8e7a0bfa4e3c40905cd25ee457887a92db08e414c496b887e4ab24b3c42529391a2602c8688815702ac95a463d8c7a171a4acc41b294d24d632f924292531afca1348cd889633f2064c41f019123260468ca6918f03fc66e48bd8ade552a434c42d298912f601884bc90bb00dc80e484180b24e923b4c7cf0ed1175e19785d6902f017c40b483f866e336a40ec42b2a45203e03194468e2f1064908437da3ea1eec3df916084c71b1c131411386fa044a07bc6c901ed1b7623b883e8d6f10ac5c3468789d24c5a339c073254d184602593708c1f111c97493f10ffd175e226874504ba49aa2a6d2c127760b7a2a5c25f00c20a4a29ac42f03021e541c6452584b24d8a0ddc66d037512be20283fb067a0b82256c321263512ae19f8466890b1124a27440b89f6191431143ab88120ff411c82e087530c4418a80ad29710be6216948b07150bde20c948085df1cc4235426380860b6c12442078a4a14d431c415787560fb41d4413d80824ed2089c157284903e602a88c881ef01242eb40bf83d207ac05f40ab80da04f2048c6c30c1d021619b92a28103001c95c405b80d2042a017c1fd19d10096012802f1a6100f61f2828e805f00bc720803d0112130424280051b7602049dd92b91c3a382c2618e2a807b26a4017c4851c8207a40f5803d000a02049a48539005e088c011847704f60bda017c03d000a4d1401e8005090a3904205802f09824d2429c820703d603741568507010210340f48407061e016c0428a0512d625b40114085805e13047208485007a0014040840b2692141c29c81eb01ba0ab410382f904c6138c1778e0e80b703dc13180aa807b0244017cde5005e001401e840700ca1034030830f010a016c03386310c6a018c3048e41146203e4089808d1671044e6cb82f11abd03e641c812d0226132470e408580ce18c431a80630c122c2c568808d0e2e2ae202dc02f000a019c318863500c61824720956900b60a14042405b880e01942068061061e019c6f08dc3118e016a042c00500ce01842038065081a0c3c01e8e5d01f22c0c5858b07094a28d2017c4851c8218c431a81eb0102037420593bb055a12ac6dd804f00ce019403080630c1200bc17c88390dc61b9404286111b450be60f580dd055a4d242838e410816081c13182f88957390424281eb2776102c04081e90c6218ac25584ad014e0bdc23b883f00460a441f2867d06490bde9a48e4103d603741568507081620e410382f71b72383c131c6b904c512b624293491c8207ac06e8729055a102c040804f00ce019403088392ac2021410344ab9c8212149a481eb01ba1cbc3804325864a27e2242c00700720012205c1eb05b6037217cce071c12371c5c78d6885ef07ac06f850701ba0ab417786ad04c62102177c75b1c11098e01b82f6840f36bc6ef80371039044e6e28de281f300f4206840115ce0a1416f408581f239040f580dd05b6021207cc6370c6218ac31a8dd31c2638d471190752585021672e840d080e0c4404280ab01ee01dc42f8109272e2c4c0908d6281ef38240908d688157425c0908d60810305046a34077806e1ae4987405b9bc2017c6f6806100c635946fe8d990aba0bec4388bdd119a0234257819516fd0096720802500ee020402d957501b6360a042c107160e286c4b3855d1c35020603b84c1010101de720805b0d7601dc04286e701f101de03b80858156387203bc0771bca009402d8e4108ee20fc9de826301ee49d408681131c1611dc41f81eb03d2008c11080850c6218ac016807f105a20bc941888b2aba31c434382eb0cfa121c28380e5055a203c1969097089e15c41034085810a371a089c0551b9903de23b8025107e03dc02a80511ac503de2038477004a20fc206830f1bca07ac0f48263004608844f4807700b639049de86e70e8e044a042c1eb1b5a03dc042880e84c701dc02d8e41277a11dc012883f1bca103420381eb009e01c40368869061e098c72e811305b60a0c072850705f200b403f882d10564a0c0848485090e0bbc2dc8687272a09546ec42f99b3a371c7098df50db64caa177c02d090e1a1c35a82551ba9098e37393ac822721a408987531c122c4c0169550822707ac6de8e130056203c03f82ad105a039494192d881ef36b46e3802b1cb64a2a03bc0ab1bca0094720805b0d7601dc2068407000a00f400b80f70226098c41f806d210e0bbc187814b26624f4472e8d1f160e272c69c4263804a37940558005007a03dc089804f002a005c720805b0d7601dc6a4802700fe20ac08482f900d637249cb8e230e0a1b8c13142f9807a10342038d6b029622f47118a1b062a3e22177c0251bca02ac002803d01ee044c02780171c82016c35d8077081a101c41f807100da421c187814b250e01fc416828305de350469e8d391a563512177c40b080e0ed41778dc71b2e358c236850d015225ec56d82f916410bbe25682ef1b3a12ac6af44ad9bea359c255c50d19650bbe203840b07820e6469583b51ad2)) (q (ReplayFast.packedGroup 6 0x84c59b5383885a52329bcc1ff042608345ae53718d8a1262589c6c516254d8e20183fb07214d8622587b11ca94cee596878116654ce654d88029ef70d2c7bd533583be0dfc0f253318ce2084c972820d157d4cbe3648798938f10b40228049138d4cae10882132949325e92e8c97081d4ca6033814e9a7b0f8c69e41218232048476f50e385ea0bc4871532785f64492991c6990d1a1e62990c23902494c5e79a82bf20cd4c5621b83a4a62342f41cc902e9a5334a44514abd87922af2983c3cb163d4c0e009800703194c0633381a303ed4b662c08d4e9fef1a94349879e8953027c25444ab888e12aa7a1cf4303da3fda255c429095537b66f688baa59701bc30452c787b611a2961cbcf03f22dda95ac65925e21f9a956c3471c271e0c7094fd98ef23f62724c73b1cc644e267dc89d081d336e67d8cda8edf39243b752a78e8e4ba2952c6bb24e10d76223835ca1531b2c3cd4e63a152398c66050a98f0642a2080ced302021aa294cc06903693786363824899f7378467d52978eaa447a064c71b01914a569848e7102523ab26e6cdcd245529d61078a749b9b4d446e649398012001c08142d3a4920b4a080c939003a04026e6cdcd24554a2e148828f014a1c026e6cdcd250f4d3c93ac3e51039494e33795369b9b3734915521187c608fc04c828e9b9b4d3c2239467242237340fd8c3a9b9b494c9a783e508d20cd48fa829d0f0603046e65267877206440fb5263883a1924a364d6987ca35a2929c1fb179d0c2e0d2830aa457083c0fd8c0ea42307ec5f951f583f62f8a5b7c57d24790d761ef8b6e82df05bc1ae81f0a2c301bc0ad50a98f0232f2713c41b056a0d9c1ad8e26a0df1c7483750a788260dc2852c22906d9421e10f93e104a541d620c87daa0e35244831506f8f061f5a831c41f0fb940761f284689fb305841b84f8ba42a281241ad2150fae0d8e43b883506c60b0a637cc6f1a061c7c63f4c6f8e3631ba177c43105dd1dbe3b78aba9f1310c42074f1b85be1c1436387329da7006c00a81009cf31eac3e34e698e4e1cb454d4e67900e4d42732c6570c72149c2f04e638f0e342a72fc43d28e539763db93909cb71dd42d983569197396c4658cae9cb70f341e38cc89cab0d4c1db4e51868e0dba726c32f04b2112493545b58b6a1dda725c355081d3926352802106ad391e00c800b01bd05b63c4864702da532a721c4432a3538e620f8a049c6f088411182909c530fcc1a28e289c2b05cc70a4e358072037a6b2c4292a352296a9288a48f0b112c6b2446388860f64231477f8efe1e143454e2f82e61e1c1b84e23891a13da6e2c7791c45232e1e48ca486bb0d941ae88cb058105be20d816e90970964242831308123712422c6df04a90c2e1a8852485570c2c155416f908a212c451887902dd38ae87e8dc121f138a61db824b05fd05be1f9835b058105960b2816f1035389e45689570fad37063618dc08e431c844a94e2586a2103a711c22906dd388636082e2967705cc59d4e1f8c9e05cca834e1b8d1a1e6a70cc191272233c2424c84911220db270bc6bd0f35385693b83709c27193ca654e118036003406f4e0f8c5e14fa704c3e11039381e7a08ebb021e3e82702c41505852aee3a18aba858f10541634e03800e061a6ffc03b051d37f62d686389bf7007400780dc9aa308fc6a84df7885e1e5432c87ea8307125c0c192949beb195c2a286330bc137c69c280a69bdb18542f94de9896213d26f1c31106260a949094de1832e064c61b4ddf8d3e1a5c3dc4dd98b56375e24692949ba71b0c39a4945914225126e8d5370ffa19bc37987b89b8b1fb46e24dcf844a088c1884dcd88460ca438e89491b974ddc3eb4dc98cde200a6e3d0f920c60afc7974dc586120eda6e1c5ab0cae12342ec4dbd8d2e1cd26dcc5ab037136de32b92c8855702cc1554db58f5651d26d9c5b30c71272e12589ca9033252ca40424d849e093440c4daf80d206ca6d6c6e9254535d66ba82c09b571eac2d281a30be536a61a588cc9b4f049c73c4da58dc64f726d0c5b30c11367e14f832f05c135d61148d7480cb0184032830e920f06a44834d9d88120dec1704d9b801e00840c34d97885a1e4c39687e49b2313147694d8d86960ed26c5c5870a31362625994c29b0f255c3ee4d8588120b7a6c1c039014d35d60b083889ae31bec3b1437986f2103a6b6c06303710be612282f89ad70cec9074d69867611a23a4d12522421d248914d5d889a35726b3c40907211f6620c87d89acb1edc4014d6381d2092c1894d6183020e3a6afc74525b935763a2874318e1356e37d87ca9ab31e94a5e4b038f2a2c0a6abc40505cd355612580e905f935460be83889a9f1bec3b24d4b835612cc3064d498c4e18cc2a24d47844e325a6a2c5112275350e151840e9a831c7414e82c29a7b08e41484d3983d20d3491c4d33a1ba411c1cc91589a5f5474a2f80c49a5722844ab4a3590f2212a390c0c311ae28d2062c64b0e420312691c01d0205347e21c843b17c5346e38282e09a2f1a349e14d1584720e3a689c3c918013446084825299fb10241ff840d059933ee5dc81a316d1337620483ff0715336e5c88cd5032a3002659c34f0eed329e49788b698df1c746374c97869a008a638c42d247249741a786a895371ed454d42cda4ba0b342074c67887610dc6004c658942) (q (ReplayFast.packedGroup 6 0xae403b45a18572531a136c47508ee20e42d0958927a2130413684c5231655a43ab958484db11d423b88390b4256249e884c123be09b48f0874d2b0a28da136c5a123be1a147e08475231211dc41c958927a21304350869b0e8e0bac538810d02823d74136958500660af428890df0dc221b2136c27704e609b48ad91212132560c03b88631116114c1964a718b36167c329955c946f561c8f34685a7a204ec69145a1a7a213043888a710d0a050429985a08d0b1a14297871114e2130423c847b0c724ebc51b84790d0a14bc23d871114e24f44a9986392b12008400b809f027655cc8f087f723ca19bc0da904928ba17b44fa4a37aa661a14ac493d108ea1cf4924813b028a165454f828504f60c4c51b8fa91f363c347c28f952892017c6924a378e7a15748718a36953f4f4404f95891f8215744d8820d153d49263888a712a665634260859f2b124f4400b801d0206563c924828b1eba3f040889590a493562479a8f9b02224922ac7c01d002e040cac4958f1e1a047492455918aba260aac7d58902524922ac6c4c12ad154ce342871114e256249e884c108ea1bdc26295332b0a55a623a859f2af2464aa99c52f2b121314ab484750ea246343f991928d0b1a143888a7109821682538d3d108ee11d441c828b00491a1634286a10d261cdc538958d214529c69e8809f0042003c1428239030a54cc7ae81ed20191a1635086930e6e4f440a28733086208a416f871127a2051401286a10d261ccc39b809f2b12130423c847b2b1a1a142cc86550c7219ac53884a51a3129c64db8a71040627d2ac6c71127a2051401284c12af21662284d4110a1116862d09579296d562e36d906a91132224196558988ee1becab991ae9a47005c691484b8896212aac3d5790b3d56169ee8145224213148825583a1320ae48ef5581856e3d7a9eed3dd22f613148e153dd8992130c8c453d188ea11dc9ee957327a155fe3378638846f00dc11b53dd88ea11dc260869b0d264f743808eecaafb19543995249aaf249244c384a51305492656c866b130a492423f865312fd55ee7648ed509863b7aabcc47908f619dcabbc6790c7155a623a9568aaeb24749425573898255c634d86930e0136462698d909acf10b411c8d6724955406327950115dd55b6497875caacb165cab2556b867a08e417155699c164922ab3c7812501559605184eeaac710945025561884e119aaafc5790b0a2a3aa39c47508f651caaaec66d249155462e0848aaa9744a42f6902e84a70e6c1798252aa671bec4d44d6d83b235b2a92d525025e047473d55259f36045c757543d8f2a50f2a91c4230e3a19043ed54ed8d861f7c9b64a8b807e489a460c50d151520ee41d88c1091552f62ed94ed0bb91ace35994bca88f511ca91903f03e63ec2a91c4c928b9511e82181f31f69238e4718674a75f19b42cf53318caa511a59ac0d902991ab64c9871b12fd049e9a79309166a2b2a087d2e526622b2c1058b3081f71ab426993ae80ff0154087855d01f5009e013812700fd5436995922b15c607f459852eba6f24baca83c1f90416303aa65c6cd0b22506aa63c6e11082531648e8076a88f10aca2354bd85724c3a791c2b91e4552ee364921aa973061ca33818ca94f1c7c38e8b44a94b1b8c3778292a673112499c42378d7208da69dd4a5237121b64208d3b107621b2a52cef7098e464aa4ec91d1249523603080a681f702a417d80faa4f700dc93d48118db22042a45c367230551d6329867ea8e719442ec546d8c6618a42ec51dd8cae176211bc2370915456684b91dd06ce4562a28c14508d1380e0098e02a4f749ec245544f88561f92a23c80b0fcd486e328921aa503193c33a928124614f96aaa93e50e655106215880b08cd50f61a583d729751f6649f87d8a8730cec2148f8ca8531b9c25b50ad8e4a42b279bc72b0f221faa3c4d4ab0f123cda6d5c6671b552c0e0c08b02815750cc05553a5882e4e92980c43f26010c2e1ee830a943b0a9c50e45b586aa16d2a13c40d004a1c4420082e49b9f00ac84b43a99b9e0ea2441c4191105509621694c6a83b01a49af4e4b83d2392aa08c1ff041a266217cc6bd05f14fae76484cf1dd94f861068b5aa64f438c7ca8fc505e63e6a871d0e3264e42f24edc67113b54e9621093eaa043084c9d24e7f8022001c0724d7382ee40824edcd730426276a098c6bf27c1047e098811f1cfd3ef677481171f79502e008800701b9501ea039112962714e4589413385521c3a090c121280e04cc73d404b8096126aa03c1211f694f5e9e88ec927ae3bb2a00c6330c5217729fac42f0fd50e2e20183fb07154fc60ac8186a7bf08849ef533d884e4cf29f5c42518c54fa62d781bca74f0d3c9d353e389a645ea9f0c045093d4f469e89189098e46ba9efc22505c14f769e88ec927af131476a53d1899a134c8b853cf8e220092810c5b320413d6e15c82b71eb54f1e9608499102a1b241c749c78d7e127a025c04b138d4c260ff8671269e083455a4d9d885a367294ac42f2a921faa736d295261204ac09a8e6ca787196c29e53c187c60604904538f84424e3a9dfc0d700454ef61a5844b076940861a6902082bf06dc0af53b58f2e0e2a9d3c78f268d2df62168b7ca74b07fc4eb4d459a8a45429d0c0a3029d4e3e111828ea71b46848e184cd1dbd4e2e2258802966f) (ReplayFast.packedGroup 6 0x7f45e74963801e03449df4737801e1b1caac40bf801e02fc00246a1801e4d8455d469b8d361a847ac850b1e911a86287851122f51a6e8e28f5f0a1a462a017cb37005e3092349c1ff04262f0a31ec1ff041a2d52062c7870c79003e00780c51aa515be14f83330629142633687fa898b0ccc82c447988962002136c66f2985005e3378606801f003c00b833f0852111c23083e504d911de21281f087a70f4c9694201888a0cc493540e188522cf2010c80725d1003e007826c803b15ac977400f801e005e5118962801f0f9404f834101c2288c01089db0d26003c23c8017088a2cf45d183ff04920c4414c825908ee1a4c2b5869b0e02164c0f38161003a289c5078a0b068e0f1c709401d932627d4a579522802f038434d8693002e343c00e401787ca027c1a0869b0d26005c0078299052e0924a0c92a2803b027c1a08017001e0074100447987ca027c1a080e10d361a4c00b800f003a10ac59e8f8d25460a5c3808593040111de511898d004111d60ec860c8403039473540e184da080423a847701c2028427740e188f20382136ca230a110386511802113fa15bc52f86a10d261cdc13689fd13b611dc23a91a523aa45fc8e784c501c20d0451f40e195062854007801d01c24d9c4bc426d93fa09b452b4a5f93fa55c252bca150e3e2a0a4fec47508ee27f42764a3f8ea2445a4fec9fd08ea11dc27786a10d261cdc1458a3e948f0afc15b9116947f276c8e28a3ba2261d348e349fd93fa288e4ed851c9433132426a8ec48aff036429f456f8ade2a3c2bf8a848adf15bc2ba8a8292ff109c4bf4a03900e51a24fed55f004127d60ff8a0293db201c17744798d421a4c23c84751bf614fc2a0865b0e69276e06280210d421a6c3498477001e11d400e820113da50444ed80a113ea13bc21484270b2603941248747066e0f940a3830d251527d6350869b167a1d1a4f6c0c512c700840ff896293cf02842cc49bd883228124b1c21112c526de2668ec6936303b47d749af894a157a4cec73d0ac9266633a948f1221264e320863f152d2636330866313d9261e223840e930752cc3e546a58ae213eca2c40218d4a008453c46a5889e354a23dc6490f0e4912168c0bb020715c492f40218d361a844c383c10d4a28ec4c18a47083a040c010847b07ca0f644de8a57068e10f41b8888d112222644a88db524aa2aa455988070cde4a9a010c021001e0b422f0c2b703e111ee23a847b0ef21e0c3c38ab30bc22a8a4c3c9871566201c4c98dcd1319264e4c38ab3100e11a24c6c3411319261e4fe81fb131a0d044fe81fb131a14244c18a47083a040c32788bb12aa20940f880bb0d4a005c00e809f1cd51a964c18a47083a040c3508693001e1a944c388070f362acc3c192550c9e255441281f113fa07ec4c6833913264b8451182490e6a1c7489a82b72161264e4c38807156614244c18a4702060f041ed8e13068e295a4c3c98708d20f942844987867237344c64967853a0c7c4b34983930626161a093c8930726340fd89fc8207040c284497f87a63e0a2f0c6590bc120e64038dcc8207354c08189fd02c21a4c352847510720d640b98aa30f36177a41cc26d1512291c1f0883892bb1064928410382c2040c551895d02e6291a4aec3e304da2a2449bc161241120e635681fb13191ab605081e6820711d423d86590bb503262b78918818b0314064869b0d2611dc23a95650e01031606288051072040c2c880c501921954350895d080e18c420086ad0fd234dc3ff8937065e34d24aec6552ab920e6a7280c48d5b005c00793490009031606486a10d361a4c23b800f0d4a11d400e866d10721a0c33e879d1012194c38087990e6613bc051828b051a0a1405280df05c6366c1c786ad12fe2574062497f841e29fa356c9930d5a031241cc0c90d361a4c4c3883912e3165c3804969888e52e241cc6a10d261ccc41c8e412af247ba088c111022e39da41ece7d02463c3a41cc6ad1306279a297c33124f10316577895312aa235c41280c512fe26144b4946f12e1031610489b1135e03144ce4103aae2032613681030a5e25e4064820f14bd14be08180c90d421a4c23b800f08ea0074276859129ee1ccc41e852f14c629fc38d8e412af2037c41c452f841e20f2081c47708ea08042cb84ec819320244cc89d30caa1a0c29780c9021a005c00e8103136e279e0fd8a02936f003c00e810d01be26944c1c71b03f6279a064c8090d06274c297865513320324234831b0ad609b423b8017003a085c2cb810312fe264c4c189b7084a46f491f855d1fa1274e4048ccc936f1c4435b86ac934b3dac0888fd09333202434189878b2208024aec71b0e3a2862064c26d08ee11d406484ed042d20e60618f6a840309b410b40c9819209b410b847708ea0a1c27940c98042005c41c85970b220f941ef83d9036603220cbc3471c3d032600b86a5003a28fc081939d019226dc4fa8201130d0326a7b86930d4a1e6ca398197132625fc4ae8985019225c20cbc197134a08044e941978f562a1c0cb81a313312a1e819811d1ef129c6aa5910c947f11dc23d89ad8cd6182241cc3e504da26b4010800f07be28fc0c2816910723fdc5438787202514be35086930a5e55f251bd10f20ca0afc7984889856e2224a24483988ea11ec60c426d88ea5624136957327b909b6ab9826c8d0b)))) (q (q (ReplayFast.packedGroup 6 0x18ac38887eb0d2a1a9c3cf8015000a18dc34e81370282256c9e1848d042e4ae41f28221004a005400f83d9036625bca238994807b1a5435381ef007a0da43ee853d084e116c2f0879b12b6266c7fb901902d229224cdd0250e3a07e44ff45e187ca0da229ec7dd06d200f40f787110d2a003411280150d4e089c00d840f0c6a18ac31b8005222e03940a0853d07be256c3cd85e101424f6424f45e184421a54353879b12b6005400f85e107b206cc812896f92de0ae46be81c11b2925be6c081c11b311f761b487dd07c2281a3eec369007a07bc34a8223001a089400a86a7044e1f742078005222e1e6c09b830f2ab628246f78dd505e235e24adc00d003e076c0c247dd88b61a54353879b141244e43ab828d24010da601e81ef0e221a7434a800d00361f745128e370e360da450b47dd807a07bc38e8e370e221a7434a800d00361c7c54a83698e02028c27484eb01ba15021b0c361057e0af483643619e4a0ae479d403d83de0d843ee8469084e1a54006801f0d4e088401e93410f360da4504902512b63f8c15c8ff092b7256c15c81cd1d39256e0e68eb686d3088489c90b506d240623eec36108cd178600f800d030a08846f78d931b7e0da615c899a86c307bc112822706d2103c1b48461001a005400f803d07b24d0450381b31a423fda0f7c02524ba07bc1b0836988b64e3a1b0c03d084e0da400f800d030a11a41e0841107b226841b089bf204a268c32787dd068e252c4a8889911222cec4d98ad9136a3ef44ca43618d461a5439a81690d2a1a9c3cd836120290da623483c1084e104434a86a70f360f642f083690d461a5439a92028bc3290c4dc9021155e294c0b4864f068e41c21b4c20d204907be012925d084e3ce4208836908b617841e0800d003e027c1ec934113421a54353879b004a4974208896f03de256c11090b492df28944cd8a0d0c9e0d1c3c1907083df07bc4add02506c307e43c189fe83df1a54353879b004a497420886a303de1cd489a41ef8d2a1a9c3cd8223044a0abc15b8f6d026e0c3c80c836102d226fc4d1899f03de1f3421e88ad1b0d178634a800d003e1a9c110801b01ba25bc4b283e52682256c3cd8ff502d23c547f082b71fdd0da6006801b06d203744c78aef12aa2094327896512de1a8c34a86a7044238dc39a8e17139a3fd42f049cda0f643e415b8f4486d31a8c34a800d003e1a9c11083691c6e027c39a8e17030a45a483d8ff906d626864d081f913990da61b48e368bc344d485883650bc10da635186950d4e1cd470b809f001a007c0c2900f0442073c4d0836506d242c201ec223044200f279cc02524ba109c34a86a70f36003400d810d01ba1a8c39a921d1e7244d40608a08a43b1a8c34a87350d4e1e6c094832914123da288bc00d002a006c06e8004a1c70894113842927be4f3c207502194861e0c5574ff5931e1e0c4b74e31a04238c2745cff51d7a073c7454ff583a607347fa4fd5a1c6071c0e68fd4a1c73a2c0e08e92a17f074c0e39038a15b14cc16f4fff92a6255c43c88b9058e0fbc22a4ffd821a419410789d6907b07ec4ff871d13850446088883c9b371d046cd4e878d3a00549664e859d0a3a1c80284d11ff93a1e26384cb1ffd3a167438e8509863a2233dc5910cf53846006801b01ba0bbc70843bd877a423a832c1fd03f625ca814c5910d05292638e8a48941328243c18a24a04b26843c189be933728240b4899a9fef1c744df4ff395124b5a7e9c571297d3a4604c823b051d2bc63ca9024950f1b9c9f341d184b24b4a0e5d15d0f7a47aa0e2d4a715e21c6c57d41c383863a4481b81d11fa5070e0e18e8903963fca0e1c1c503863aea18ac315150e0c3a7e7c011000e037a7dec1a3078e1eac21f92349f5f060490d4f8386960f5c1c64f798f9a191c4534f31894a159a787c2a721593b1618e931a9cd31af444b4dfb888a0cd49074db599fa1ffa6cdc0f51f9d34563d987af0d511cde0c08d148adf0a7c2b78333061e496c39b82de9abb19b440484470ffd144e23f85129aa719bc3fd4d47900a10bc3f34d378cda19543ff8cfd10011f663c183cd0fb1349e2cb8682804f13440134d25805601546938256859f0b3c16c840e9a47014408b81d300f50e761ce8399217d343e819839b2051023e04d808f004524c60358930801f02b4020800e99fb1bac3f48705031d32e614f926b07f60b8264bc06d0971047e08f8fbc99131504308909698e319ac17446818ca6165434046d7834a06a44b142538dae094a627c70701621412007c00f24392e4e007933896fb003c5be4b27801e4a5255dc00f1a8d2ace0078c969553003c95a4aa3801e39a254fc00f15752a6e0078d5c952f003c63842cd801e0b32547c00f19f92a260078a9a8753003c1d44a87801e5562307c00f0c1d2a16007929a9507003caa44a7f801e322253cc00f2685298e00792f08c2f003c30b418f801e063a354c00f0d51008e007802294bf014c0e5807a902311bc4084a57a5721a5c2824a3fa46e2e4c1048b26944f16943c4c6470f11288e01f849a942b518430448bf8e764dac2ed44bd897a1c7438d8c48897b32e438f8c4e804f12f445f8026941f1c746014a0b8c7a4b0a4fec787046927d601d806303aa029a4edc5ab0bb1264e00782e505c202b4959498d888e37224bcc40907fe0e22349c6931cc2) (q (ReplayFast.packedGroup 6 0x83c4c8ca65132225f44b0859726a929964be89d8932326449aa94e514fa19b45418a6108da11c42c38a62932325f44c8859112fa27942b5897d08da11c432680c30a2a235c4a98a01084a54824c8c61713b115be199856e92fb53dc4be4981a736145233dc6530cf525f64c881fd12fa19b4541497d92fa165c4c086830cda20243ce85cd14d526062cb8a650d0525f653d8a6d130215c42be897c93032a342c3898094db2a145368a6094f719a453d4a858f9a11b423984710c9622ac46994f2903322ac40c4a838ca64a7a540c7b70c1926460fe8a7d10121a0c2cb81fb132129fe1cc90ce94db193c3e6847308e224044118a6d14f707ec4c04a6d88de11c4609855e94d3202456c4a658cd220245334a638e365402526c7810c8e4bfc17b45cd8c8e11b423984710f9a1e04a3d89028b93172430a85cc92e3256c4b84a4788e211cc4534a3d889254fa514cf5b148d28461978484941b195450487e90fc60fec21786c926b250d2504c52b26e1281e226833324d527feab6895293af0bc402c8250801b00346c9456f801a15ba4e1c00d1aa126fe00689fe936b003450349a5801a28224d0c00d1419003e006800e932700347f9408f801a023a36bc00d0dad263e0068d149313003467e4987801a26fa4b9c00d1325258e00689628d4300343504971801a2e4a4b7c00d164d0b4e00682d292cb0034554495f801a2a8a4adc00d153d1f760068a888c1f00343074717801a2a02354c00d15091a9e0068a828d47003453f469d801a298a30bc00d0c2d063e006818e8d2b00343544023801a008a02ec05d27510c969db87e684472ca4110c1fd15b5007e0f68f2e803719043308575133100562c98150801b00540068988802b005400f8324802b005400682230d4e088400f8a7b13ae38c438b896f00360a3c14983e3149a0f0470b8971147a053c1a380e929de29b44ad8e1f14d1007e006801f0852261a00dc00d0446088438b951512dd00560068989089e1f74718400d801a0d0400686a30d3a1a5400a801b12be29944eb896514f60cf419b8a110e6a1d1c514810b0e3a366a4b2d4f71c6120f638e883c92bf38c4a7b87dc907b15e432092188edb02a40184717813e25ba22cc641295e52aa10cc5df0a5a4d92006c4590432003438b820f14f51c5e006821908b21c5c1088aae8e2f0cd4351869d0e8e1472112c44d134104061e684190e2e1db41f69490801b00347fe8458801b0864112842908ba116419a86950d461cd4006801b01ba1a743538101107a2692112c22504321a8c34a895f1c820cec39a495f92be1c7419d89c292bf07ec22cc98f12be25cc22c896492bf08644af498f843226d46da845d12cb08644c786a30d2a0cec39a89650e3a39041124db59b6a109ca3e4db58432263c351869506761cd44b2871d0d2a1a9c3cd8ff5240525761e6895c9b2b08f46cf4d93950a4a8255dc65b0fd5090e1218aba9b234e4c14b4d878fbe02426c0c07327f535fe058852325c52676074899c927f19043c1893f117535f635e86bb0fc506e60058007037101fe17d807f270e205a6bcc33d29c535460f48a7f284d350623f95008adf112414f830f04ca10c42b78a7f03d238922b7c43108920a7ca1392d50add343e3378d0e948f291c799447b82e611ea69bc0352aa134862678d909a1f06b472e4a25863e2892627c055272d0f4e22183d293b719444ed4b3b885e50f254ac65b1e6d2a3e35e936c94eb101454740ab80da02aa294c529189d28c63948a3089c313849fe436388360d8a529c2bf1c4d05be210816e849b087c126476f87da38a2113c2270edd29262268dd080974dc40254a43883641ba512c4231a810be635d82f8943f08449154a1787c63542506c66f25ba3c3c68a4a098cde34543ff4a078cde27fe2158447100e36d401049ef901a4bca4f1c5af0bb526fe4028d36937310c439894ac936b25cc4afc7dd12bd269e32994fa864b0c9483287dd13ad261e9ef8711004a08961128227130d25c634e869512e100c60189305261d26264d38989100a38c24d3c9b5131225be4b789a6936b262410c869d0d2a088c1108e31013e0a4c69387009313201c2158219088e549a4afc2131311086610c895f29ee07fc4c449a387860d1c8534219934653dc10c49b3865e0b7a10cca75021a08648be49a3934626cc19a801e9367111419890e29347111c403842b24ba04347698e1108ce11946bf82871a6126863368800933f03d43a085711f71266e0ec860a932b193c3ec495b8cd619444ed921b03ae530c743879c8fbb07f43ee866d12b61a8c34a86a70f3a19f43cc89ef0ca61e0439989e30e3647aa4adc1fd0d461a7434a895b0b2e165438082170e66278c37d871b23bd253614e8741129a242a4b7c20b03fa26524adc1fd041e257a3eec1fd13fd17863a0926c83a30f540e8416d868e05b217ac2fb05ea42ea29ec4ef051a13b21cec53d073a343c816439d87420e7485b453da1fe0e7481943698e3a53220f7c29d2639007e223801e807b165c3ce401f807a10ac00f83df08c1007e01e800d0036005411282270856103c00280e50c56009438887eb222e18dc34e86950d4e1e7c00f92290b2612349e1401f807a003400d8015044a089c215840f000a039401287110d6e445c00f89c303fe287a00fc22304420a4c012842b08c2) (ReplayFast.packedGroup 6 0x20f627285d8905347146c391c88ff347149b8917a8fcb11f42e146138e8203bc3094363a42a1f341b193188c4711f428a460f884620f22e6c21108c911ce3308c2a88e31e0c4ae446588e611c4232447395c2183c2e6833b08e51736570860f16a22bdc57081ff169e1474404873d08e60c6c2e6923c8c1f07f4597447388e62cbc0fe8ae08b97242c414953488e711cc404846907ca2b240fc8ae08a37370487e4473969e11c60ff8ae088df002c2db446d8df615dc9034465a9ee2d3a1bdc1130d2906ee33781ba86ef19bc2d586590fc61fa43c881bb87f610044d295531001008601081ff13be06ec01081ff04262764223821112c208344cb864308e611c44808623115221e44aa83771402109492a92312902273c3bc89f107c22e8c9068d6113920cfc1148a2513890dde0dd802103fe084c4ec8447042225841068997100e10aca33949b08ce512c4e789c9067e274420e8347138a10f414e88ac837700840ff821313b208444b0820d132e1f345018a00827f196434e87e2804306ec5238ab100422a8452e8a770856111c403846506ee26ec1f083db148a04fc52a43778376292a0e1c6590fce1f8c1fe872b0e4a1f744c9934712b5055e215951e804306ec5238ab100422a9c54e866514ba29dc215880725f227ec522815714aa512c0fc89ba82af11cc23787ab034649f47de4143814212342c984f6822716c465940218376291c55881c30376008433787ff088e2982010c1bb0f6e29540108a45027e050a010c1130041050e4ba8aa0822706ec5238ab1085e1ebc3d9866f082e108453b8a21136a111c403862b1b2e183c5be87e51b3a373419f898a804306ec5238ab1085e044c30287b302ae00844c786a702861f940e1c80714c100860dd866f148e2ac401088e70376291c558846f08e21cf43f6870508d62a7454985710abe19a44fd41578376291c558842f022606443db8a550f4a22840ab8a6b0ff21fb44c487430e1637343158a39081e262c21e8345074e0f241e58a7728d226ea0abc8a1117206ec5238ab1085e044c30281910f6e29543d987a5131e1a9c0a187e50fda201c53b89c1086e12b410781572a6a28e44c5824b140e28820a1c46d08de1b148b8411383761edc52a87af0f66291c558846d08e2299c550864914d61fb4089898f027e29142178d970d4e262451087e50cb610843888a931b9a032c4c5851b11b621f49128a5d1472526c53b413f8c9210741a38787078e05cca8585ca82271fb40dd8aa10c92291c558868f0e0a044c3cf944f14c1044e0dd8dcd13161d0c51c8a9d0e161c143fc8a47156211b4238842f13121f94235862b1526103c2b88113027e288421080cb0e3e14544bd9224827f0dec1bb81bb05ce367409f8143038607744dd4a6b837619bc5238ab1004300845304a5d83762972533c1bb12eb291c558866f12ea298653b8a5d83fa27ea523c1bb13f606ec52381fd14ed293e3a084411fd5291e0dd8a471539172e236847302e6172a523c1bb148e26ec525c1f913f5291e223864f0f9a06ec239847113f607ec334898b1156252c45d94d5148928ae0b483cf248d27ce2d5848d1bae13bc0bf81790966008c4b1850125e927ae4c789a51aa611346f549898fda262229fc48d0b2651b429f49df8cc227aa4e0c1bb07820f241e683d114aa29146d489ba8193198406449bf8af219d24bec3db103925d632c89be91f700fca8741bb837623ec5c98a990cd227ca0ddc8fb172606ec30b8aab0a3a1cf44be897508e611bc2388f7911be157c54c48fb91f6199c4ba8649037611b4239846f0c2e35743d285ef148e23dc3e688ed03f227042e2953102e6292a47dc97d037614746ae873d0f4a23ec4f5497d837625ae40485cd8ad61a0a0ddc9df14ce277c4ec85cd14fa53942b58805172629bc0dd80f51456113411294350e7a1e9447d41bb9726277c53789d90cce173453e94e50ad620144be8a5d08e611bc238856112d62384527927f164e06ea2e6c9df13b225d45c989df14de199c2e6497593be2a4453389df152225f452e8e2512ea15dc54889df14d619b4a7b879d14fa16545548a609c4b277c54881fb13b12a465488aa58ca2274a47dc47308de11c4332855f11f617ba523c47308de291a548c617154a2024336867f0d06194c2b58aa9152137560b48e84972737544ef897d17262974530858129ee2aa453e4b939baa25f44048ad91725384632a880b0cfd375633589df0ca619fc33e85951c2207ec6ea4e1193be20244ec4dd5901225d24f2c7870b91277e6ea89df03fa27926f7cda50e01375633686530cfa16540fe820f12c137463548023092e176a6dfc0d91b6b1cc4ab54d9b896e12e434680070939364e24e89da9aa301c495c4d1581964e7a67ec6f127012e4e236846f232646e424d8499000e4172593c7a50bdd291e5239420954700fc03380a693bf07f44ef4933915e24ca4efc50712fa277c5514aaf8ae2157a554c46d08e2298a551d4f714012a7e2038401130d2a3639e85a895131c44ab549df88da11c44ef89e50b02298a532c321083226462b88a8892fb19b45328597132225f4236847308e253943ce8a0113e2191c17b878112a2254c54188ef11ae27942e5871b03da146a544c741247d29964be8a6512c12a16144828709ed29ee18683be94db0d2c1eb88cc94cb))) (q (ReplayFast.packedGroup 6 0x201c6a74c758e3631d28b0c47d29f90a9e1538310a23303f488bc0ff0045353e226866f2a6e1d0c4d287ff0f5e1d1421889751b292a4e218844d06660a7c69c8a930c560094a13871101aa482c3f583a9048a1e344ad4a93889a0ccc14f8d4f20b2482c06a82451525124624885de9233161448c51158f065282307c741063e183a5adcb5b20cb08340ff8b6096b74c245ad8e13841a4c4a5add37920ea2d6a6b2c42101961c7c88a4b5b841a4de42238d6503fe2d6c5b585852ac61c6c4aa8341241e2d641a383c71c2607b44f04d658c7e111c33887850e7a07fc5b584250b0a1c6c90c90650636359450551158b0a278443d9224a1ff1d0461750fd88520cfca8d50e39562008a85bc31f053a110427d874127a9278631f88f1115e278285ac1ff16b1429e22d840ea10f0a840855075868249ba1cfc39f06053e6604a82929f2708445724c1f8af2307a255cc5f27f6181a17ac4ab05ea3e641798f928e1b1c3428250719cfe051a82ec71b0e3e2de2816c71b0e3e2f4262ac71b0e3e315253cc341241d091e351897505ca0b8c1518a79048e1a521a9c35312e909a613486069edb030cab7470d8e1a103a255d11921ae0bc47dc43f9900e12aa1cfc39f07f136ce2b8905c9a6f01247b6453f8cae14fa454c64b1151337e195902c94571d646d94385883a28aa1bcc38506f11ea622487a8954710b466f43af875e458226ec4dd1545284614f8a1083a311240e846b58d6a34da4a6c31f1299294e3e68a529fff10547ff4ba98172008a2bdcba90af62b0a837c5790b0a3392836c71b20e941a615082a30a09198e3308663181141763a0905c995b05ac656505d8e3e4172762c4151d892e263c1878117114196211831f247d418e351924aa0bb0c7c3b0502d86460ca461e41338a0604ca3d1c41d0f45354e6a9957ea04b1b9c303502186fa478a250c03f09413ff619d84291c85346e68d87468a9b4b042a682e09ff3195c24a85da9fef3e6c08d8eae87231b0c1c84d1b8546346a18bcd35062d3fd61f282969fe71f84393945a9fe31e1c61a4feb8d52079a540c1ad1501388635d8e209f1318949cc47858cde1e127c3cd4923b93d6e2d5803b1eb6029a7bcc2a101713db6a0290850fd500ee01f803b0bb53d6e031806729853ce6151869c84d309a43044ee1a5123b8279bc2e51b161cca797c4ef09ea011437f84a09dc33b4c37382969da70a5c55f828e9d0f50ec1474e5d917e177272dc52d05c539563f6860c9c6f19bc4a792892595326e0758c9a958f2b1c8934e31a65a181a714c6250c5e1512713c68d1f0d18d631a8d529c4b35243034deba22a36cc8e7875123a936ce3a6875723a1326e0768c9a9b53515c1714d9da5124d5c3064d9781d603bc5b14d8b85ca1b1c16f4729a5aa1ca26a9ce5b081d246e5af9062904f209c48d4af18cb22bc257bcd5315ee30226a9c0ed01de2f5a6a7c66f0e4e1cb454d898f25b9286e3138a1a95ff10dc21c8afe99871bc437284f480971264364804a9967263c6a94b7d8fda2df2636c79714cd317e2d5860700e24e42615c6e70c192e4e32d896e96fb28c44c74b5182c237625a7c78b165f256c4d04b278f6e0eea57bc0eb19192b86305860703564fea564c6cd05c52b1e7f485c122092afe3608700957b00fca024ab183d236ca555c03f0092077a554c0490319298653080d300450e061c08ac702d22c62553c4f509de1afc2504083853e020a550d39321a52a7655e8abe95330f449834a9395360ea2384c709152302d42824a7d852a506c2794a779a6a20020d8c1b1035e008a537cc9b01da2f92535d37519621e04656472f8c4e41a217bcadf15ae0bdc57247298e5e1ca434a4a6194c2008a4d9c29f1365171e3c085c6936f3b8469089b722dd299e24a91dc94c329e47b74a5d87c60cbc11c808d198527c60d589f094ab06ac304806703bd292e1a88f88948f10fc0fb4a458af22b7251cc26925bd2886338950d14034a3409349fb8e7a1e944c649f1834e008a4efc023011e54f21e2c61b0f1105b61e2816c936b5184305481ba8c24e423d4c25907ba39523b4c80505dd1a2e3c387ca8b4f0594345422d8e3208b4162416782ce206c345877d0b4e1ea43b4498b8e824dca3b8c77102ba16da4bac72d0e4e1a52450c7411fa5173623288a1131617344ba89b513b30c6c4ec49b58652277a4bac5cd13160c6ca58898b08ca0cac4da45cd931611944ba85cd065231ea4bac9751316228423285cd06460384650497593161194195897493bf0cac62f498b931611940fd8c3893b3202480e49d18d2250324e7c6530cee18e24e4c0630379262e4e483a5138a262a4e4c3a51316119428e873d084a52d40fd8c22938b194c4e94721884a193c38d8721140926ee23f8514874b0e944dd49c1879212b24ddc465136b07ec6064997885a3e0a1d2c20f08c9093612683a4931711942e681fb186d25ee4858949a6ee25224bac465042233d24b0c58b1a9d11ce3318472924f1c6c38e8c6c920b249c482446f88de127a010c021210d1dfe010877e82cb00840b2424d8042093240dc021103524160108904923f008448f468b80421a2a409c02110250fa6077874107d12286450846503f62d9a231c3d908c60ff4292495d8df61f22454c71b1b150fa638d8587064648fc3b083eb07d2487a450c20908c9) (q (ReplayFast.packedGroup 6 0x429416f4b898862371252ec7ab2982527c5bc4a4ba4b6509c7f980fd171d267619984311366367c0678711004a3fca4a7cd390add1bbe46e8899133915be199829f14b9091e2268333053e10c42b780ff1386292c96a824704ce1d14503431784020c5c5ca894f086207f45f98321180230b41e487410ddd253e5ca8359119607f41908417086212b445988b7111e24bc5c4866f180230b41a38b790ae21d04a74833d013e30cc3b086f70cb216ac38887eb0ef2268c1b781610452295414984af129d2e2619e8417095a22c444c88dd064219346008c2d186e13ec2b887410cca1eac2af89170bd2379c455431784022e245ca832103fa2fcc1eb844b062d2e261008b89172b07f45f14b8983fa0cf41ee8321079a440420b84ad116e24bc616874129d243ec37b87ed25bd2de60b98b788ddf0cf404f823907c64c8487d86ef1a352e0e33483ef81ea228218bc33d24020c5c6f942c784022e0c5c486930c9a032c0fe83270e3e15c427d851911b621f416383ef058a08a446a892d11721c7c19392d92a6a1d9460d83c10dee028419b8298971f027c19b8146971b0f34a9a4b898d26105c32680cb0e3e040c0fe88db17c621f49124b8383fa30b25bfc19103c912b61e684ac9027204ca174b7b82ee05f40114b798f0e268a4cec333053e113433287ab262a092c503899d061d2dd6199829f119634e452eca5d20c50c5e19e831696e316ac8b44ac3902620b452f48298196318218bd1d106960a8ca124201840220a418b8b71158607ec5b04b738cd638425b8c61710122b3438d935116e12d5e6cb8b7f01da2d5a5b8c73901c636c47b54acd959a07ec5b549bb88f65364a3748978d723f6a375c16129090c5e37588290402525c44b8b710c2e14742238d5d10121ce45d787af15b21c745d5878124061cec3cc84270d1e51e418b48978c2e1ce444b833920ba2024a418ad9084e1cec5ba873b20ba2ecc5db89bb171a15c42cb878723ad225e30b8b7320ba1ce428e8d5d101234d456c868f112e0d04a41842716eb2e249014b7397662de45b590b717051bae4148201292e1baa4ddcba717662de45db8b8d0ae24174a3146eb905208043758b710c2e14744048baf0e7a1c744858953125e1a0c2b585970eba1bec5cf46eb93761f4c39c851d1aba202439e86eb16e64d542cb905d042e52647b586fb237a05048ff8f0326f6131c8cd4b738fa61ce482e8b730ae247642cb821729322eb48de892d094a48544858b7496e7032c5b949bb8c2e14743368d5d17762de45b58bb30e7a1e9482e864d0196199c08188d311ba23d47e983e903e62e9c92185970f3a2eda2e3c5a50b8d20662d288189053080441489ba96db22cc509c8ed08f521ee3329542905334fc3368a1316ba21ec5ca871b0c961f4c3e68aef1296254c46b892f172e13ec2b88669020653f445580bb08fa168c4148597042e2eb496c847f0e7a1d0418d8b9916f600943288b8f25ba18e407e850528da4f94347905926d920a65ca85710e361e745cc878110521a0a509c87b142619b420c8a0512a624bc46b895110421c6c32581fd16c615c4532810329fa2db405d829f066634bc2cb82170df62eb496c873d08a64b743d2924b0f8a1e0c5ac4d2f8cda0544051821708fe1e745b24bad8b021bec3ae4b6d83fa2d5a457c8af24492b2e072814893772b2c4dd8bad16da032c3e9905d0c96242c91b8952975b26ec3e9905d0c9641b44a988d703fa2d54065810316c52b2e5ca8a1383fa2d824ddc87b040126be32284fb0ada26ea457ca131d8922a6217898690f753dc5ce883983fa2daa1f4c66509f615b44d7433f9aea07c2100c87b25d62eb419f8acb176220e45de83e917020cc427d8dfb1716080471c80bb12a6235c4544839a5d620e419fd2eb10f62eb45d883f9177a111c325871b067e10a423083c11c86483c5c88b8b1c721e0c4a994f111ae07b4081487ba5d62eb45bb887b159637344038d2e90f721ec9758339175a2ddc38f926f177a192c0658bb10206235c4a9890a90f72ddc5c08bad0e3e193421080cb244a21ec4579064a16f15c433490b69a5f2ec46978bbca4bb192ca6652518ca2177290ed21d096d20e641c8acaa4930ccc92d52478fba200a91fc337090948de46b8103172d48d6218872d0d7a1faa36ec3331386001c199829f080e270c36e94dca43f10c490f522ba5724e04994521f8e5a365290ecc97243928ce3ef8a3312e9292e14f844914952e165cc8173170948763769393062541960818bb09b63030c0658ab6872336a42048390939710b4832493f8f5624fa1dfc44b1006272c1df4cdf99be36c290cc3d51b19480621892009b8b0b846e287eaa4030d2c9004935832224d28e8c34b08964742900cd4323a30f5443486a70f6a098496951cf8d46270c1a88082a1fb112c87e41578f961de40ab516f88120ffc1c65065847226ca4f0c9e120c945a632c955506ed0a9e38482a70a0927864f0937896b7028c0a849e183fe08345ad867113c2288455a8b55239e45a24f0c1ff041a2d6c33889e122d345bc5b549e183fe08348b48b550e3e1614a9180cb13c225528b4cb5b22d207fc1068b5b16c60ce45b5871b15de254c46b88bd017608028e7cd2f16c545f606588bca2df10ac4039479024d08069708429053e362c2978da90e6609ac3828200a2d3) (ReplayFast.packedGroup 6 0x1f3c3e8895f186630b43a08baf13162eac17f80f301e207c4116824f0b4d08ae3378439035a1edc5368d0f17e630cc1e684ad116222cc43f888f077e0d144af419d83fa2f8c14e843916d2113c135865b064e105c61b85b71802067468987ab138222c445988b510fe21dc410895d183602842c98e790f921de437b93f50e220f8c4578e05017608a40a48d55052906760fe85b717c607f46008bf3068e0f0c61b829d08722da4227826b082e54d445888a30f9e1f44616832708722fcc1e19535116221fc4c580f10e8222dc49788b311da21dc44c8347053a1eac23d8baf122e30cc5d3819d17561c64160822b049916de0fe8c3717c60a7421c8b69089e09ac1938a9b085e2cec1eb834b1866169461687410cca2ecc4958baf013e285c2db86d7034a06a40a4802303d602cc7bd45b787ae10bc2db4bb3889621fc47a82ff04964ef46ac92d2953707f45f98be308722e340fe8be308722da4227826b064e22c445b887f125e30b44c580e9175e0f7404f81490dae07923d4c72b15361ea419b83dd12b628f23c8cb69064e2fcc1e68b88827f28740e1813f0f221d144c94baf8ad6164c90386fb18352eae05d8ba70e220afc2a08c89091a15dc60d4ba78ec21d7c2bb86f71836027c7114b9f8a82150c24b850100452e662548533171d2e5e04f81de9727370c570411397261c943958b2f131e1e340894b938cb64fd450e8b930f261d144d04b4f8b56196c2ee8ff9169d299e3c88a66972b06b429247b187ba0eea353c0f50e824c045fc937284cf1e343d8895b25a63c3c13386a68a4b0f742924b89866e0f7442591008b6f16dc0ee4b7f813e096419b9361052e0a3c360895b1e1e1f7451e45258a4a0ff404f8259066e550414b828f0d821ec24c4c66713112dd61ff923e931319a468347b18cb6262478787dc8de702ec5c741d1953607422dbc44b0cb606040bb83d71b1a42ac37987b113122a6c2db87e912de1fbc27f920495371c9439587dc952f1cac5c94a938df615dc3b245138b02144a457c415115d284e4c487fe919323241508b7a92eb36ac9739300929f02840f2484988061f86204834f06291dcea37817310910cfe45888b31146211c43b8345067d0d5635481de84d709ac017435387c615bc0bb8aa285a3033c35189f1010e0792163c23b031909ae1358ced05a20804163835306aa0a7c664833d19f21c6c3258aef12a6235c08180bb03da492c65788cb25590d5667c8353199233b46478b7506aa303c1f18669195e0ea645092a91c710d4e04f8ced133a0f746078c8f0cd20d542208a9311410b46100826b05a20b1a122c431053e0b8492d844d1a7209141d487450e862a6c315896e85a30b44676857106a63324218833d0ee60a7c2268d9f24b6487c11c80bb195e232c1a383eb19e219643f5878b12b6281ca7a826f1bd51dce19e82d119da15c427d8353199210c4647874116ea0f041f18caf083a0d1c509894f19ea1ecc607866901ea159446f888f12be33c432c87eb1e722e221aac0f5181d0b463888ced0ae213ec1a98cc90c9a10c419e802506aa0f041f18caf068e1dcc5098c8f053e113404185d7181e25d43ba82d10fc233d2168c3471f7a53bc44d80e911aa0b445c74a13868e10f43a0894f19ea19bc607866901ea159446f88e7111e216c4af8e1903ed1dce39687270862263c67a894f0ee6323a4a7cba5181d0d56388833d004a1cb43938ced0ae213ec1a98cc90862284c5ba829f089a020c2eb834512ea2a5c1aa877511962dfc3f0c66f1a9e4b743f0894f282e354a5bfcc0f199233d43d581a329de40ec0748e4f03792dd604f8ced0ae213ec647843d0e82303c33480f50aca2a4e473885b14bb2dfc0fb4a138e220cf4012872d0e4e10c44c78cf514261dce04185d70ee625d2509c665191e1d0460780f50aca4aac980495f883a38ba1f5c41d24c61e1c70a43538c9a10c42258247181e323c2208ced0e8219a407a8fd311be239c423885b110e07dc0c88353191e303c67680f508820cf404f83dd03ba05844af80bb03e20fac20e8303195e092c90c495f85ca051c20482a1145a0ed21a9c44b12be0f741dd83b904c20d4a414d26329b211ea1d1ca1312790b1e1638ced18c233e4211864b0e3e1f6c4a988d71052040a163c2c7181e2974630871f105219342108ced0cd2040c46988db10a2226442781f102c2027c19b94eb199210fc65788cb068e3ef49318cf519e219642d581df0bba06443c8878b03ee0e8c4ad8d6294bb318438f8ced10521934210810311b621f4226809f066e0964aab83dd051e08a436082c90d420a6c188431787c64822163cc61191e303c85b8cec84d7080413582c7062e1c6c525c1fd1875267604f833d13390c5e18b844d053e027c19e899d16ea07f46008c3b185a1934ab1895311ae040c05d81ed24964ab45f9499d8bae0f7412c95571c9a3b4c37f86a0862f07f418b46efa26e114c8b546358ae253f218bcbe318762994616426b858e080418b8247089a2dd40fe86ef186e2a4c5f9824708620a7c22686351a9e19bc600809f133a08ec4a780bb019e27c45258c33272207943f6826b140d292e5bc927724c5253e199843114951bbe22686ef129e2fca377cc2d0ae213ec20b864d048e3004199829f08620d1c52e8c330cb21bbc44688d317121c4408180bb03da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfe1af835b14a60cfa0b7c7cd17c60a74327816f14a60d7a318cd1f0b950d7e3e68ac106be18c2324c647103118c66e582c286c70d8c459462187fa4cca30cc00b000e06f230ac433081d17e603492cf00b517be9f58ede8b6f012424e4569a856345c3d0409780122d32045c0970116008a292c33d0e710fe60df92ea874f18ac3188a1312ed09ae0038184803f007c1fc83a7181e082c13543a783f209aa180c5a511f236aa0d4c1a906010c0e0d283c28603069435142d38986085a135c26b05a6007c06c873105de201c5cd956b003e10c439880d924920bbc4038c8f074e332421e8ced0e82495c3bc88cb195e10741a38c0f174a19a407a8cf50cde14944dc82e30536101415182290d963944452898f111a1884401885110fe23742b2874703ee0c04181875b1b4a0e8472943a7803e1cc406c956b003e10c439880d924920bbc4038c8f181e110467680f524ae0e9c4c48cf5089632bc29289b905c6102415182290d961f742db8cf10ad21a722dbc41d08f616dc47583c110a2499a2b4c3dd04c2500a292c33d003d09ae00f83f904d5123e4af949f0d150b4e29282d3003e10c406c873124920bbc92b87790cb6105c0fe8b691802344c6168be3138222dc45a892f104211b45d78c1b20ae150c364848f0a0239e461b8b7d13e20b2a292c01f0a4a0b4c92b844f003e091c97583a78f0a29b468783a68a4b0b4c00f873101b2091c0fe8c3717c630b4292956b17e5149620b84ad116622dc476892f08f611b45d78c331836123482b43a7aa8e50543a342d3889e09aa15ac0fd2a99099e1a8817929bd08ae4b18b9e833f1de455d419987be2072026c5932741007e83a819f0332099c0df826b003e303c026811319da26246648cf503461eac115873d056a03a4980897510aa33c493f8b0328ee338215acf0f066e196c5cc831304ba25ba115c11319ea262467682b501d208aa15ad30112ea215c67888231606059c670422b866e044c67a865b19da12a45cc8593143a338490e896f094a1d148d9419f803e303c2928cc918c2323c0cc8267087a0f8c04f831f19da19a407a898b110a216452e4199803e303c2b48caf18c2099c0df826b084229cc2268ced04563324465843f068e0b4c39e85ef19ea19bc116880319e21e940b9878712be0fac446888f018e02f444c893d074e1f140cf81990ea20ad22f7c3470cd2068c3d58fbd29de024c44d889f01d21574678884711fa17e4a3b85a30c2a33846eb86eb03390b4e00f8caf045633241a38c0f087e15a413381bf04d6232c676866918c21084169831b013e17bc67a822d19e2257c1f5888d01760ac446e8b8f02a2228c074856b0c4215922f7c3470cd2068c3d58fbd29de227c07488fd029e51dc2c98ce085a7007c657822b19920d1c607843f0ad2099c0df826b119633b43348c61084229cc16980e929de33d41168cf102e61e1c4af83eb111a031c05e885103ee067c0cc82b5837e043404f8337102634a47418eb5056a336474c42d3803e32bc1158cc9068e15a413381bf04d6232c32d82d319ea08b467886f307d50b4e6578cc9068e232c60781bf04d633b433485e503461eac7de8093113e33c447e82d328ee33840508593091a551403884ee85a706fc1358337171e12a45cc90311b3240cc6bf8a1d0e8a2e1c3fb82d2845715a411582668b6f05cc3c394db08f515a600f8c8f181e1104630829d063e32bc13384210a4a33241a38ced0cd21a9c3a080f519ea4dcca1b866f11022214310888f10b22364936856903ee15dc251819119c202840f294c30782257c678452584ce14942d3c1ad0785149600f8c8f181e1104630831f04ce33d43338ced0e8203d49b9888510b223640fb819102ce338405092328787027c91943bf884250b219fc31f1355099e00f95071735093e1a08e42849b164c2a0422d8b56299c33789a1165e1ebc3c58b92845706fc13583dd16fd070e0518593029504fe09f81c30e4a1cac3c5895b1325007e00f81d1889e1a4a00fc20b003d067605085930291059e2bb8f30803f07f4227826b0cb60c9c0b38c2d16d2007c6338c011a2654d445888b3116e22d447a888f125e20840ce8113186e19943d5895d1836028458185931866169473c85ef0f921de425186f727ea13c429c9538833b3004616865b17e62de4619819d0b562d3c0b089a30ef2370c2ec8c1b092a15dc37d8a41134106766898c01186e1eac4ae8c1b0142164c24688c72a89007e0fe8167089e09ac5b4804d172a007a026c65b07ae01340e893f4809b10bc226879304cd007e0b381fd186e113c1358b69064e2fcc1e6804d171a0fb40498c33171203f407f86a9003d05c62c9848d2a89007e19b852507ba3f9c36b801e812711ec479895e809b059c0fe8bf3186e2da4227826b0cb622cc476847b186605c407e80ff0a4a1aa436b81a50046024c24b804d0f5228742a28df50c5e1e2c365897082e307f43c8816783fa113c1358327082e2da44fb8be308720a740ce822b180208b42178af11a2630b461989c10e82192445888b3116e21fc423892f13160bfc5d780e901e603c4127809f07c6052405d88af067e07c4389871907ea05c40b3422d83fa105c1938b6917c60a740ce822b1802113c1358bf3068e0f0c14e843913ee0c9c4e088b1116622dc43f88a3108e21dc447892f0c32) (ReplayFast.packedGroup 6 0x4fc5eb8857116b359459b8643160621543fc8741122a24bc3b186f70df6050c10b413f8426190c5e1813f166e1c7c06588bd118d04fe1098643178603245f38935116a085c33187f91032244c5608821045a17cc2178bf7027e0cdc49f48bd91aa22f24dfc0a10b2627ca21ec1eb0879260e050848d0b26376427784b30d5125d67438312927f0f7442548bd917a2c0a49ac1ff01921c94338869304262cbc49a8bd710ae24fc59b8643160621543fc874112222454423892f0f1a1d8c05d86fb033b067410b493fa8de28d41df49358c861fe44888847171e02ec3c646618cc226fa463c9110ff122d62c984a88ff3198c42a86748fa3164c10b8b030df6260c2ba478da4c62cba392c21303fe2f9a307c18d03d24dba2f9c1ff153510f632b86390a021a72217c3c70f5625721c6d151057243ca18ac71f02050bfe1e3893e859b0f1ca844093868e0f1c04940c98c860324479419f8b0a309a064c1ff116a0d6406481990cbe1f4442b819f042e162433a8915125e1bec3b187411605067e45a81ff0ce21a4c06487d1033e2b043078b02833f0d64064819903fe22d454b819f07ae044c59785a50ce21a4c3e888571aca2cdc2c9865f053a10bc58187410af219d44878911122a2ecc476892f07e21d84455871109f22aec39293c2833f07fc45a834d06b203240cc865f0fa219c43498857059a085c2c488190cea2b0448a8913085e24bc41082ff166e1bec3d587c3033e1d9217fc675122a24bc6d98b02859b2a5c0ff88b506b203243e88857069a06643388693053a1eac6b28b370b260f8c0898b2f0b4a2c0c21e865f0e8215e433a890f10fe23d417f85f304960e640c88d3322ae1fb48a9411383021ab2064ca9707260b3433888b50d262a5c0ff82170b120d3437d80c91536197c3d588190cea2b04487891311ea20843e483c1013e0c540f28935165d032610b80c902262c0c56086611031032659b871f071a2bc456080c916050e3659b82170b1219c4597847f0b321fe2166c671116a1a4c54b81ff089a19c41c68b370b262c0c2bc91cd059a20321c6c38d1536197c48c8b4d15820c54597438d960619840648b4d15822bc4597434d84262fda0cfc711033d0b3650b842f0b26034405083e3066e25d4463808b16f607a41a6838d0f1a0b325a6c5850e3e4bbc48888d522fa2c0a597c21318152c0e1098c089587186473f92af01c92b061098c109537084c606409b82fa026c0f34a97916a4caa539c0d1011522d645a88f294bb08345b148b5930a07fc5338a5d06b2548c4a888ef1bf61f440cc88b50cbe206410b93c1120e07b42e34a6784222b3a52ec98507c207fc40e8f92920f084456f47958af22f2229ac61f0ac1078e04f81e287270cdc1f1834b04b20c2c4839211004603f4152923e869f33dc0d18cca862b0cdc1f181810f2a37dc29a83931ac245bc201834f069a09044ad8315056a445a529c4371805249e4938c7c948b301c5d18ada948302940f24a21a8fe302a4d0c27f04de26823f0c44d1a7210b419980d90fc2509c04147e1885a0a7c19980d901a225c41728d8b0fc2008a068c2a501fa140406880b88117164c045814f02a203fc4b147e181fe1f82239c65f08e528763a287b31319285e346868f152d284e98f92988a6f14dc17349f78e36040a03ac08904b601d24d5c4cb235d04860908ff7280d2686189830f0dc629d24c9d0430bda46824c5d3a70d291bf637e86ff0d2915ee2c2857a8e931d244c5874d0ea2477a4c5d1e90eae47824bcc23f1bfe25e24c4c14f0a66051a4bbd1910bda40f24bac25d0dfa0a5a4b8c333053e10b47be41838b56060a479c8f326f125be5ab9444913f07fc44f419983fe11ac41a89850331207e40f9522833328840cc89499f260844567860f15b924ee3568593014200540a78917801e079247ec0bb116923e61068b6a91e7261498448b78c1e2d8a45ac29d063e2524a914269a51209a2459c0f501d62d2a44fc20d16cd226e2c28c1e8e6f2f144858c1c88d720d4995821308d607fc606446b88d607fc608866326f2302442a860f2ace4a045e18c0b0ef20f8c39b446b83fe11aa446c0d905c511ae331864326f235cc3388c0910aa1d0433a890f122a237449783e3013e11ac0178db31fa62f0c074833d028e0b4606a82d088d70f8c217846b1b7e215a235c7610ec61c4437b86fb08d6085c2c9935d0fda4b423e7c7f70f9e25b242bc321063e2f0a42ac579181116362c68a44906b1f440ff8bd2802b028400a47f7813e545a3e8c7f70fa1206632095230b1252ba3fbc98503fe1f961088ad08fa307fc1098bd68f9f0be49e947a98af22f723d0caf716011e4e34c8e1a8f2309049da45c588fe26bc0f685c48aeb19842ba86748f1702540a8472b85423dba029c05315851c963bc87e48e33106c0f8836505910cfe20d8441067d1c4e3c187c7127624f447a92151bd91bce22094d08dd729d4188469d8cae374232dc6d704ce258a0b7c34102dd18c6220894c86bf4eb4346927082df0cf419b816f0636303c647844118c2007c67c8caf0e3a0a741af841f0f9a20d21afc88106be33b21adc48d06b64bd20b7c16f0a7f07f45f9416f803e05bc525435f81ea262a1adc4ff0a82374c29f416f86360cf419b816e867f0a7438e87cd067d05be68f84130d2618c438e81fd02dd)) (q (ReplayFast.packedGroup 6 0x265a1b8c6590b5617743bc87cb127a250c44788d511e20dc433a816103da187431185da8bbb19642ee8d370bb119160b9847f13c9187e22991448b930f8c5bd8aa28aeb0ccc33785a90aea1fb406a80cf13e2182a2a6c2170b321534380922b136d171e20c95048af70cf404f83e312d90916199844d076a34e412291190e221cb442480252471021e067829f06660ed46b986a313e2021c99a920a8aeb051c4f3814c887b10f434e401b80362c0a289c6c1134108ae32b822a895b191428941678cca059a246c6470b8d04063c1810080eb03fc03a447387c61fda215c41309590f162bd8200876b03544b843a788020e9a0ccc835190505c61ac819881a7034c3954157900a2832062c671005e022e0ff821301163044059c0430e4a03640ff86430e6210c492b92490ef2027c19e8d79028e26e43e88409080a02cc1e083c700b628b41da834c8117010c06c8db51581010e0ff801d0c3e05c43218bd1178e2f240629562803b05c40ff80c9011600745338043178a2efc32186571792006c2ba8bd11226208437d897d17820f1c0ab417183fe05c21b6c5ad0f35010e021824e862b0284246898309de2a1c27b424f8b260d6c1a083e50e6e0132021c42b06820f9459e8043049e1722108ca29212d05c604583c5083605c418a83e5014a2074414952312a2224410889490fc908461f2881d10521e0c59e833508d254aca96821115a90c56045821707ca2074414871d2a461e0c15a895112a61734410892f05fd0ad632f8818855f023c910802282e30ad4045834107ca0074321809f078a0c541b6822905320a3c37b86e9055e085c0f2806f2546343c239817111362662157d52312aa20944a9887912a2208438e8589103e0adc15787190f061f2a1b6d52312a621e44a88891083628943c1952917aa343c5f0865f0f52266218ac2b5011651a4403809f07ca0d041e2801d17ca1e5414c828f0dd20c540f2806f2546343c6b28171184d0c5604f834107ca0a6414786e9063e51a4403821706da343c18a8c388f2b2f9418f809f01160f941a0801d01921e5410b920903ca05fc12486ff14723fd23cac0c90c220c7c045801d013e0f946b28c27062a30e42d581e719b2477218ac6fb0b12190c32f8675122a24bc87f8762856b022ca34844706820f94230952b107e0074403809f078a0c5414c828f0dee09743ca82170b120db438e952312a624bc3ae873d056a3faa1b6c36d18051e5604f920903ca05fc0bc86a9223206f4aa684a90cde1fb43c6d2bd05d10db61e387010d7641dc87a82b922b90c56045844706820f94230883f003a51a41e280c9062a1c741b6920902fe05e43548cd922323784aa687458fda072e0e591ec86db022ca34844706820f94230952b107e007404f81e703ca05fc0bc86a9223206f4aa687ed0b5619bc5704315845251a4223834107ca1184a95883f100e190c20d8c03078e0d1c3a29209185e05840bf81790d520db488c80d111262e3c61388d701760c523a2c3c70c86085c37d842f1872287455f915a885f162432f94e1085d172604f8299051e163637492a300de0792021c09f068210ac54a82490012001c0218e6a878b022c0648643078a17245fa43c594061e3200ec01d078a07fc5e543c583fe0074533801d01922efc0b9874517a21e541e2401d803a16340ff89068b1b07fc30f801d019208445728ad302e616341e244598e3a309a1e2c3c508b120a60ff8f928f6b1ed498b82bd1e451ed684d958122451e360ff821115a51e2648b81e68e6f028448b86ac859b0f94a88401d859a108c045861f003a0d041f2809f0e6e1e0ca698951112254b40ff94d312a624bc4a888210f06111c23083fd119a2ff45078ba105fe2fec49d82168e6f07fc166864101921726a91895511e219845f642ff8df616243e189fb0eb90b36045801d0c3e032439d82cd03fe30d417f8c0307b623341fe824e85ff1e1c0b9841b078e0d1c1b883eb112a223c44880cb06820f9404f88e5127a2544613893b1d8217243e584d30e6d0b360ff8bf4833f05cc166401d8e8a0074064878903fe067c32f8c31174230e20cfc63f0a0e24640cf82ff18691e260ff8bf10cbe24645fa47459406022a17fc8e328dd0076064861f01161d140ff801d186a30c43c1865f05fe4a045fe94690682093c1f2809f0ad654ac0a888fd17bd00760b9878d1872534c3c489550c3620944788341013e498c00e93aa8f1b05cc32f8829144e11ec05d8c2711da244497785890682005410b474583fe2fd45f88bef0cbe559c2bc8bec8c3f49d4045456582aa06f2185c6c30f3508b60d69232827f21345c6408b83fe084c0458c1103fe2c0c32186710d26548c062c95511e21982045c1ff160619c4349864301162cdc065871f0206235448886608117084c33181ff10aa2c0c0648725265619c43498643027e03a43fc890f12222374476808b17ae215c3a088b50aca302c30f81730189022e0ff82130c864cac3fc8911108e0324392813f01fe022c19b801501761e34116817081174cac09f80fd03fe084c32187f912262084488888f01921c9410b830b01162fda185c1ff068e0f1c217895f0be608b4605408b813e0cdc1ee830b04b2022c76987450f69099e0d282668f6b1ed451e4171814205c209fc13f265505960b288c4827f07fc1098bc3126a) (q (ReplayFast.packedGroup 6 0x1c6c27d857110ba54022c2c4f90f060f3492a895111de208423d8d5b0aff49544ab88b903fa10ac4a988d70c9e19b42bf8bcb17be305c199859701422a0c6148151184202ec4fb457f8f3a165c10b44f9892613e40fe8bf489f313e427ec1fd17e113e600d853f092613e42b585950b2e13f40fe8bef17da2fac5f4871b09f6350227ec65109fa193c0fe8bed17d62fa4332871b09f62994a8086fb094a220c5e9847d0b460ccc90e85d924ca46ba27cc4fd0cda1e7432784190f9a07f45f7848d0b4a52044a5895111de170c23e8bed10f613e427d8beb0ca615fa2bcc59726c915d688c814e8a9b16546bc446d88da329c215452f813e35e227ec1fd177d124e00d94f7003d081653582051639123e3f68133131d12362468bef0f022fd2246c7831fe1122622687850f6e29ea235ca0f17810df61be902088933ad408b8f9c86fb1de4491837d23c910ee3f887b719f510c6296941e885f17bc21791c309a24622217c4d527c50f1666f834325bd012e337804a826b04d408e8fba84cb414c0f98fca840b08141328781078908163c38783040a30d21e2c20517dd0dc600d8e48868b006c6e6432598c61c7c67542e58cce0ad63e6864881d720340754265840a2fd2123d2fd0919083638e871b18d507fe38e871b18b103ae00d8dcd1661039e00d8cec81c337647ec8dc281931ee440140b395ca03ac5f2404399360c9200dc01b01ce006c995401d8876294a00dc01d0086006c07080c90fc2083400e804301c2032406c80b30672509c2148447053e103c1a282df04520b9438889ed0036190c20e824704ca1e0c1e3891a8167111c05940c98086007419c926f0192010c00d81ff041b083485a41ff8086006c31e820d056a15e40ff8a5c856b0074021801b01c2091ca918955104a0ce4320841b0f060ad410b80a30b26054405d8371113e07fc0f8926316a22d92021c01d0ce2010c97083e5024d010e02193088167175c05943a7866a0f64a958e4286633934177c2590d4102ce14f8331085214bca138728803b02cc00e81bf24de0d04984401d816649bc1a080b3100e19c400e82ef078a1674083896f1f7d0bbe0218e670165007605988070ce20bbc00e81268167083405943718c82188a059c3a706e2190c05994d312aa23c40ff866114b90eee4d48150874f091c1b8d28d074d0d6e2c9835a85ff0dc492a42b5aa46254c497895110421c7415a82ff113d0e9e021863d048e07fc45b8e1286e3397c4a540ef94de03ae07780eb185d0d5637483ba869b0a7472f432591662c3a133c063036903ce21f80f284cb07fc9f0424783fe23e2113c3ef25561bca109c61909f9070e5c28169195905c630c8aaa82cb420425c814b80da051a079c31f0d4d02ce0ff80b281c307fc070834101cd038600d89e1041a02cc5b08b670c7e197c2c280e724de0382073c01b26f103864cc8b6a816723cc5ac408b88920a7c19980a104ce022c059401b83fe006a01ac0190b91006e021803501c2010c01a801b04260d4c5f3401b8c86084c00d8c1124aa255447887f8810702ec2b581508037084c1ac8043006a0a7c19989b9048e41bc3318bf7078e0d1c0738c0b0cb2020c00d8043006a091c5fb8333053e26e48378c070142190c33880f3029616ac2ba815101fa03fc06a89f106a9020e123844d08620a7c1d387e90fce020c192872d044e2924503414b808600d41238bf706660a7c4dc906f180e10c4321867101e619bc2d5857501fa03fc09c89c31fe64922079c659181210c460687ab0ff2244448988d51042175c3e387790fd61c448b08a3281e30ccc06c80d1062a070a062d2530e862692059c14b061e0994351408b81fe03f405086a904ce446424995450bbe13dc0d6954f151e1cba01ac1ff00864a34021833d006a006c41a80430142084c392866301662b04045956727822cba059c171008610b410986631606028432187d32782302c2d287f9018a1d04488847304720f8c4b684fb114e1ba468d8e44806b07fc021928d006a006c02182130be621545eb86630b4e0d341e3834701ce2cbc19e80b281cf4bbc413895e816719bc0508043137e02cc06a80cf13e236241aa40b3966e16ac10986631606010c0a3942701d2228446f921524aa2b0421886592afe41a405a82e50e4e141201ac043067a197c00d80a10c86010c04586751332243c48888dd108e2354476847b083a0284260864304262c0c06289d517ae228407480f301e2051c05d80e703e2040c01a86b102ca1222045c56b0b0a054406c8c1e80971fb4305401b842e07fc021804b01c2012c00d808b158210940218643021a084c39287f90fc224447c58a448037006c045c04300960a7c1998671086226e42c4809f0bae487c2a6404b80864a3432180b306b211ac32f85890cea244490a808b072a012c2ee408b8cbe190c0ff80430b1219d44898821069a1eac4ae83c1067a027c3e7404b8fa6031404580b303fe010c2c4867116762cbc025847f0b3245ea059c1ff04261c945eb80b30037006c56040b383fe1bec2c480430e4a107432187d3086202cc0628719069a0f1c1a3842f091e17cc1b88b2e8e331f4c062872503fe084c3218b030ff21d04487891111ba23b41f486450be6343c597469d867a0542311c65f13311776021821303fe2b045fb9255144248c439281810ef2) (ReplayFast.packedGroup 6 0x3fc8e74325815a3f3c723934b1c6a25cc11d93f90d760a4a180c29f1e36496a176cc11044f00340fd8b32810f0cf43c5400d98220c0400d8c11001a33dc6778665010e338c2528cf90cda296467582ed064a0fa4470927f044e17da192c01b19f219b40068cf7010e338c67784a50e7a1d0464892dd29321bec8d79269066e027c5c386c12a310bb600d8cf90cda33bc3d282ed0e7a1d0496e8c9085db006c67c866d14b233ac677808719c630440068cf707d2239c46e885b12560bb42f586f319222eb43d58325133a332a176c01b001a33dc6778cf90cda2964675808719c60fa4470927f1822199425285f1044f06441e1834e83c70624535873b2005003600d808719c633e43358a5919d60034679847f03c613f427c41e38036089c30d85a319f219ac52c8ceb19de13ec2b5800d19e6021c6718c1103c6324485b83ef18c6237c46a88ed095a26bc3228711017655ac65841e380360034679808719c633e43358a5919d613ec17688d511da12b44d786450e220c9405d81e285db006c67c866b14b233ac00680870a7e2e746798ce30df611fc468893d09ae128c3048607034e1e943e187c914d60f042b793c70abd089e00d8cf90cd629646758cef09f615ac0438ce3001a33cc23f864d0df616146088669130215fc48089030176032c46f88d711de318c1f784ad0c8a324438881e3898a32c2006c01b19f219ac52c8ceb0b5633bc00687b307ea182c6488191182219a4113400d8036021c6718cf90cd61e7437d8a5919d6194467784fb0ad616ac326800d18c64e9419287390196146446d884f03e2058490d85db24521b244a38f64801b006c67c8ad90cd61e742d5865114b2021c0f1844d06660bb407f80fd02724e044e194c318e24f943db87af20b20b8c00690a924350bb6199829f0b520c3c3f68d8118e1078e00d8cf915b219ac3ce8cef0ad616ac52c8ceb010e338c6488741182219a407a83ef088207e447388dd11b22e7442d88871256343c3798d71199609a40c894c303c6012c9c08cb11aee3e5c20e82ed073d0fd63d98d5e87e319ac54140879822021c180c1f91739021e608801b19f2169c3288cf30ca633ac31d80a10b2e0c0467b8cef0ae213ec2d283f107ea0fdc08185150e2211f404384f70d3616ec06a80cf239227c4734872e87ef006c1fa8cf90b2e169c329865119e60c0467b8cef0b4a19a467580a111a6236c46e884f07de498c6488cb1066635cc1da857487eb006c67c85970b4e194c67785a5014202ec34e43f1803633e42cb85a70ca633bc2d2866919d613ec2b880a107ee0fc41fa80bb02920544074831b0666178464843f5803633e42cb83f50b4e194c3288cf3060233dc67785a519d615c431286270142353406a80cf13e2253c30481df078212cc5bd83eb1961021e00d8cf90b2e169c31d86530ca233cc1808cf719de16943348ceb09f602842058901109e208c1f78c910666054405d808724c632c22d2cceb0ae20c9439c91c48603006c67c85a70ca233cc3298ceb0c76165c2d286670602324467783ef0ae213ec4118e2d12010c0600d8cf90b4e194467985970cce16943298ceb0c7618ac677857109f638b4180887b199623ac23d8cb12476318c1928d148b871bec8e9405b82a2052419b805a8b4f006c2bc8cf88b131aec9fc44f9a2f613e440a81ed2011161670692db1c7d15fe46a88ed0b89157e1928739231514fe0fc8c1089fb15b467744f9a2f6507c7ac44bd889a50d2236c239085a492c4648940882b0fec7ef4413803647d21d4c31b139a0ae415e8f1c82cf006c045816718c2303c6478441003e33e467680f51299059e00d8c8f181e006c67a8667003e33e40b78caf19da03d43a092550752252c67488dd01b2059c00a8ce08747513425c9081027f4c0c0ef408b803604fc236813f011653dc27e8101082504fe045813f0036007c1b4810114950da600d853e827f022c336813f079a0da408084150b2a2a0ca7281fd042e123461a83a31ab5105608083cd03fa1054a728597042e1bec078847b29ce1a2a078cc2101e230a220acc27137630d2080c3cd064e290c38e810103da3ffa1b4c66d064e1e74a7b856b0b2a165c0fe82170df60da461380f1185d0da63c1864f06d104fe3368a59027e0ab40fe8beb0e3e53dc39c873b091a47aa09fc66d064e0ab43ce94f70b2a165c25e81fd17ea2fb45f4890b242e2a4a078c327082a19342b880cb0e3e13ec28c88db117221f409f408b8036022c078846d83fa30da078c08b09f2124c078841383fa30e2078c3cd0f0649544a8895312ae208449788b9085607f45f08bcd089a19b40788c310afe1e7437d85950f8a308c3d2871b10061cf45d640f192ae22e40fe842b17c225444488b79133a2ffa045c01b0926022c525808b09f20f3424980f10b2e19b40fe8bd1185e307425286fb08da2f94199921d06660a7c22691af2292369438082791c4204e418740f18cda1e7407881fd17a230d4049899d180503c60fe8be5186a2db4215408b89f2124c2c2801b0f060f343279255129625444ab88dd11de208445c847b1ab610ac0fe8c1b179e2f8c6168665011615ac2c98c250e3613ec44180f10ac2157c0748a8c81e317a42f387128117006c92a8957117207f4616842b17c62f3c60d8c3312a222443c18413011603c46008c252a52)))) (q (q (ReplayFast.packedGroup 6 0x2d6a463c64f01961a92460c9ff15dd22fe19e9260917b02842cb8150916f132477648b589aa26aa459c3010e82198a1bdc4cb06f522860fc820b1a321d045eb489f83f2082c603489ba2be072482648958c4e407a449d0cf21ce17b4815488f8896491a443c3fb1aad220e32a92348987130c4db8d21143114368a091510a1a3d12352c71b0d4a558a43ec1fd047921ee3a08c08898726dc43d84d109863b5a43dcecb099645ca42ec62925d91cbe397937c8a07194c7078a5885430a8406780b90a063cda151c66d080a0a7c1518a772869215e40492f290ab19546a34835906a39841908670909f0eec32f86710aee1c744ff890a909b198418f869c90931f3ca0948478b4e0c8432f4835863e0c9c1984829a26e4a5c898482780ae01ea411d3711591207e28e93cd1ab9206610582008ff313dc00f84fc8fef04dc3c4420d841a31e23f5c1fb0b851fa60fd84e68fcf242c1fb47e5a4822bba2a4c31b066a0cec1a08549161a0d1422f87e50ce2197c211871d161a03043278209121619844a98955125e20944b081f1126e078a3f2c54906820cd49438b0c8a93185c19a854917ca0cd42a483410c2e07ec5874549866a0cec2a4834110122b9c6208721187e194c666454990120d0419d833506362a94083871d0fa61f94329851d088e50d4336873d06be34d47208fd12aa6168c2a481fb16de2f722a4c71d0f9a2c245838ad10c8e19a4577923d1296152445547e58e3a1f4c39c80e31ed63db458281fb17b51f4625d87cf8d1a36f222cd02d08b22f1a324c1c50d6e192438f84fc8f972e1c6ae47c78e3a490448547a9868e252c59e88a3053a2c323cacfed039a3aca39bc78109ed163e33080f50d4106a60d4846c855325e415480228a9f007c406437b8a9e163a120c24106f5090e216840f1566090c06a87368f1708f40fe85a68e8728ac6f587530eb647ea39bc3fd1b091cc68e191af05a64622396c01b0e571064a814145828a27d2274c4e9007e127a1bbc44b12b62f62115c595045506ee2d586550cd62a7c1bb8b710c721c1c0dd898f12ca142437682e88037006c68f416f803605ba00fc01b003d080600d82008e53006c66d47278036398a392c01b18dd1c6600d88ca8e27006c633470980363352353c01b14a11a8600d8b688d3b006c5bb468b80362ab233ac01b164919c600d8c448cc7006c5f1466180362e0232fc01b1945163e00d858e8cb3006c681464d803633fa324c01b1685191600d8c868c87006c65246418036333a31fc01b199118f600d8cd68c4b006c619462380362ed2310c01b19a517ce00d8cf08bdf006c64e45eb8036342a2f3c01b18f5178600d8cf48bbb006c68645c9803630922e2c01b1801170e00d8bf28b77006c60745b580362b8a2d4c01b1735169e00d8cf88b4b006c674459d803631322c2c01b196d15fe00d8b1a8aeb006c5c5456f803632f22afc01b195d152e00d8cc08a7f006c5dc451980362e4228ac01b177913f600d8af889f3006c62944f7803631fa273c01b179d135e00d8c72898b006c63b44ad80363422244c01b19a1102e00d8b4887ef006c5a943ef803632521f4c01b19410eee00d8c988663006c647432580362ec2180c01b18590bbe00d8cba847b006c61d41e38036324a0d8c3dd065e0274198952b121906167d181f32071043e9919228813b06c4726832f013a38842c482e305060bba04ec1b11c9a0cbc1808429053e492c5088259021e078c1f48217064a08f4171829327f21b0c273809d269a4c7c0c285df163a0e04809423d821e284472681b1065e0c04214829f2496509c0f183e9042e08f411d83250b3a096498f818507ee0eeca0d935309b2102c2d58c71117e486a1ddc01b269a0c942ce82010e120964205866b09e63f542fe86390ca219e439d82d7963a0b5a192c59725d5078e5088e4d065e096426094330b3604ec14992c127ad043e0d88e4d065e0c042148a1104b2078c11e823b021e1304192943325820fbc4db410f87760fa40878a3f04b20fdc205937f18c9102e3a187dd263e4a6431043f784b20fbe14086a087d3555c0528216864b006c0f1823d03623934197830108520964192820107ba1a82192c1bf069d078e00d81b11c9a0cbc1808429053e492c508825905c60a4c14893f90d860f74362820103c6028c1998217064a0d3e00d8201041607e468c8571180d0c9610581f917ce1e0c2e141e384b20a441ee82930a96043c336810f269a4c7c49c81e3030a13043ce8b1d07023f8478a8fef2006230480542d7870240620f1c939014d06c600d8a11015a3934384832f04b20c94214842d05ae0e7c149828f294a0f7410081e301fe04e406a86a303621bfc07f84010e86256c3ee86210b6a06bc39d95450ba619b497541b187fa1c0435f834f036212221a7d433069e1fb4310941d042e3a140e6957a869f1a0c97541e380360ab45088e4d064a10a421682dd05ae0cbc12c839f05260a3c0f183dd041608020f1c0eb2696010402283dd073e10043848259069e0e54336874312b61f740f186511bf9078e0e18a6b0e76078c7f290151d1e3f8480b86b10dbe34921a7c01b2696010402283dd04020e7c37f94330b360d3c1f481691d0a28fa1f4ccab16221c84654439f815a04dc71a434f99623754671433384160032192c32f1c9a284412c829f064a) (q (ReplayFast.packedGroup 6 0x2362446c33d111900d600980349153003459947718bfe1dc22fac01f0be913a635f84e890ab215432e43f58cde0fd23f7c8a90cb91dce3f793f4867f0c7c19f461d883e246a20dc41b0ee50a9e05a82a6862b164c18a4567a10250a4217426b8d7e16da059c01304d5010e02180b28ac7159c30e8562832f157c31f81970be5104e209819891c32fe437941ef884a1f340f7890a830f025c3698186919b4e442d58e30887b16ac62f9391034e10f228dc1fd16590e160fe8b2a856f07ec603416f868a0fda0b4c6a109ce08f410483f7121625444488955104a05a453c85c282d308f432784e708460d643c183cf02d223840b78375070a02ec15b82290b8a0f6428d831c8eab164c2c883f68e970a7c2148445081d150e32982e32996150a386c70d0c711d0e3a18deb0eaa1d2a301d35326f9081e2fe8603040d1d566f5874f0eaa44ca36bce070dae369c78548b5a69a082c459c1f915ad22b604a808921c5213e0f38e8b040105660ac815d103b077c47845298a52141405a81468fef41340e38ef08df71bec10b46d38032004c085442f885e1b4a2c0c581042d143e2878d448cbb007c32e47ef91c6195432e47e98c6616cc7bc80228fcf0254044813b02822ea23f0c1a30bc11296252821683c7078c32f47c3900e152a3d4ca370f523c8415c8f528f530adc15e90928f2b1cec0c487270872404a0dcc1b926151b5e08d81151cdd19d654c8a9c89e3143479f850b1e81130e27884c3042d19c69eb82168cbb0fdc2fa861ba50e4b922fbd28707ed17d6704950c88ff11fc10b43a98bee186c2fa431d89ce170c1e783a8833b198c18e829d003e08f400d8301116629944a6923d12f61724074857701760672317cd1d1cc917c617b82008bdf16ac9f2457fa3ee479c3dd91f8889318bc33f4439887215d40b98622887305a421c430783f2303217bc6530b2a3012138c21b017107160fe82f682b71274a5d849a824315fc1d68121038a09dc0ad41c58cde01bc134815d0365056e0ad83ad00de09c422683df024209e49c292a10366006469c8307029e17c406e94e526ca39b432982010e7207143ca91df0eb64712183c3ad0afe19bc13c821b25ba181427a415b824215fc337844904e24d541d68447167201bc0ad81b303d217bc10d8307214e20022f7c14f024d112609083ad07cd04862bf866f04f20eb403783c103b217bc13883e507c613d430292dd0436053c2f8937f29ca048432e4135826a112232ec64503fa2b7c56a8ad3032e2b92322cb1f165a2ccc0cb8b108be3053ca8644f5916a13d410b45efa5464a246f488b5042d15fe9f7827904ee13d42bf82168b6b11346ed457f84f209dc45a45358a920ee2209c1e307730cc40fe866283c7078c586857f0cc24a343388359077223f42a487830fa60fa61f283ee83c715fc330928d0ce20ee43228a43129651a40f18663113219bc7de83e8877315242bf8661258e0d641dc81e287df0ab438e83291c55078e0f1841307ed078e22388070cbe193c53c81990f06078c32288fd077753c4166c1610599078e403865f088e29e40cc87830a920f9423083fd251a19c4485895111de23341f4847b0bde201c32f928d0ce2242c4a88821088e0eec46383ef049e078c37d87c3249a213a1dcc199100e197c2a484470cba19bc3f783bb07d20f642bf8661251a19c452188c70826252c4a883ef161a237447a88ef013e11ec7c685ef07fa093c1dc81e303221b5c2528577028e17c407485348aff07e433144fd821a28043f4445d900e08f2205c447117d0fdea868127081649d41fb440b8fc219d4093950d081610943e683e51ad211a427e8549053a242c4a58e5f06ba15fa205c1272a1a0f94a868447084a16d43f08675087e049c22e8461063615243d4857f1ad6102c27e47a9888e10943e68675087e49543d4928f09f911763e987cd0852109c22e84fd0afe1f9c38e8347078e1e0c4a88957115a22444ac8e2a8fc3049ca8683db11ca543409385b50fc22c3427e83db0fee20741fb47f7863e102e485894b10fe293c20547e1aa1a50e409343b582c23fe2122c5970fed090e216833d076a11343f0829f048a34e488c830f0542096c12149018c9627dca2f89bc8d4b193c35242439386090a20ec41d082e157a47ec645078e066247cc1fb047923ce0d185dc8dd711344ad86ea91cb0bac2a488e4916f1e0460a48b5a71a22d445b8ed4907f20240af4467812a50c219cc29927a60a3a0afc33908d20f946938339088a119c1ff84690d06057c13b813b061d057e19c844508ce0ffc41f851702be23ae69d82168a2f4adc95c415f9a4e111419c846711ce20fc47583fd11e623e406886530b2a1a0401185170c5a057a47cc8f311ce127424d86910d1a2b643dc8d5c91e7239c19c88eb012a4e1402281510b2a23c67ea820091d7111419c95610cda23aa476c1c71d1923aea3581888fef22f405087f7029d237e46f859c91cf0f6419c88e59c8654ac234474ba25a1d2c89748e38caa007a470c1f102d2236a1d4c3a91b8d237e38e854a91b707e42e148d391a6364a46cc6db27d9235635c823491a7276c024921a91a33d3c8d8851122e10e261ef838885af1cec0c482d691971cec0c48381163a3fea095cf610256472221cc16b0add0d8e21c829d06c63b121c8c42d05c60e4416f48c98b26) (ReplayFast.packedGroup 6 0x59c068899d1cc1034600f89ef0bc2169c92a895111de11ec2f980e70a6a112c46385a5013e09641ee955701a2238c9b0828f062a144a089d2eb07264bac08980e70b760cc4220801f0b4e03d4172894d1cc10b9629a80d908d9044e97585bb066229b42f0866707ae007c2d3864f084a1f342d280e701ea13ec17285f30302186c2168f830ef248c44a5885111ba22ac37981130bd215b42b0461b803e169c21292eb14da17842dd85a501ce13ec17285f3066203d433383d71cc254744a5811311ba15b425285608bef007c2d39563129623745c180e68be31bec3e4456f803e0fda22ec4a511a10d4e1a9808a8817102c1fb443983fa0c021d3c34509ce15244ee845c82db05b400f861b07ed05b60b68519074e14520b6c8db087205b439385eb0c4215bc32783cb29e105b610481f907ee244c0b685c4864b07e419244518d3e11446a145db9f0e003c2ef45938df644822c7d1092222131c75b453f9dd6131c8d644638b56195c3278783078e53c40b085da874f188c3c0864f0aea10e4a50412781e61c8c07983a70a7e118c609896f0b1e17c4093458f956a2ae4220894d024d118e07982010ca6118c2b58c0488c7163c1d3853f01e6164c28e873d0be2242c4a9892f10121c7410087610eba0c6c37d859108c635ec82345f18afa0ca491e458f81e6049c29fc5f101e50e9e079820105ee03cc4048971156e07ec5aa41278c2e2b32079c3a70a3217dc28a81270d3a0c9429f871d01e619843508aef129622647de8dfb0ae903ce07986a0874f0c94093869d0bee14541d386610d42163c31843a791ce0fdc1d383448bef007c2fb41278402049c4f68514824f049c192853f0d4243f428c872910a615d492a89059a563ef2429c6a10402036412186610de6214c90a8a8915dd164e482853f0b260c92482c9c504011c8e2f88ac503f62d8a2c9c9730b26049a2fcc9050e45164e0c882010682164c0db86a111ce17e43308247166a1a724b9c973094a51340db897711ce17e4404858f1f6125de4b984a5289a15dc50988090d42167c4d883f692e71294a2691b892e34d4469f496d8a3e17524b0c29d063e25ea4afceaf12bb131c8824959a242253e8828163221925261fd93c49287264c8e549419f523ec40b18fc0927f3ea410b84c71f82219c7d8493d9eba3d240b18f4e92732764491493783c224d690d93e924a1248e19484fc923746148d584c71dd1246613c89188eff02c43bf4919850632e2488cedb05a63b9a471c3dd04b2555c76986e50dc628f2439c1fb11c50a7e152829f01b9158e8f2816323210de61bc818c83c712942b1419983c60662298c6e72572004c008877f0c02508c29883e304011dfe29185048bc7087436d80590e0621ac439877f0bc523862b888af870a2b72312c66b1b6d184e003849e8bdb420464b814e8a9b07f45e344198df61d7a123c8e111b105ae0b58246829339fc0a443ef95de25544128953125e193c18d80cb122207e40f8820102c202844274363a07245242f6916282bf317c95c414d82be302c0a68bcb299e18920a6c0f115be0d8c0a68c350c2630a20a6c15f029a302a1b1c15f181618945ef8549088a0d8ca208c3486c71c740788adf0652108c3e9815f18162f7c22285490c9e242c060820912a625545b28879104a48341f282c503e22fbc246836507dd057e078820f15bd053630b862481e310645e5814d17de18940788bdf063e057c4028809186a302c38e83cd06c5057e312866d08322f2c0a6868118421c7c0af8c0b0c2e123439d952e82bf10645e5871f01e22f7c0a68bef079a032c45740f188322f2c0a68bef0c4a03c44028809186a040460540f18c4a19b40a68bef08322f2c0af868101e2302a20cc4930c4a525c6058c35029a2fbc2469255041625445b28891013e022c2a6822d18422ff44d18c2903da1a920a6c14d130a302a0a6c6250832165448c8bcb067a090c06c854d2496053404490869233189420c84930cda30d438e832715061bec3f28577185110662498c351842106448c8bca8833124c61a89bd12ae22e44a9892f0e361064312833d04862f7c190931b12220f041e8824516c9246661088c71851245e2498c350c4a1c6c52c8c20922b129437d91a29227007c11e4247848e520229ac341003e14d443e800c8a6b0cdc29a833d06821a4c48985bb1216252c43f88d901cd244e19e83370682067634992eb03fa0672488c5810df61d923eec7dd1315243e0fc820090ab1de43c387811622215445447218852512a2facad7180e30243908c108b8f192c2e3451b8bea146c56f45f583f617d2486c223056f083c15b490783f607f499d4903a36a4724169918e91fb1944a5e48f58e3e249a478c6fb23c523960ff800c8c5319ac44a8a150e5d1126314844891c7083c60445f5841e302a269c97722e103ae2fa80ea89834a3492a859c890f130424340018982000210bc4d3042d01e603c82168907120c10b44818902085a2c1c583042d15de2bb82168adb15b410b458b8b16085a268c4d1042d133e2678216899b133410b44cb8996085a264c4c9042d131e2638216894f129c10b44d589aa085a324c7110c91140e2ca850288db0f8c2364389884e0e22411c64b13ed13f627e8a1e86f7507c41141bb900a06ea08dc11b06f5021e06a808691b30c7c527405980b2))) (q (ReplayFast.packedGroup 6 0x95c7b880f084af095c37f88050aee07f461742578d761af40068247900a3dc2078cd011f121a0201ec03d05a6132c766403da2ea134476c401d803a00f407883410417082c18340f1803a06fc1a0833d0a6a091c19b80f10ca619e439c8657069e4712101c20308b100462db85d50d1a141400892b881e314d4335867d0b2e0cf419b8a590e720d040868257115207fc0788302866f14d4402824686071bec8ae828923bd091e29a866b0d02091c32a833d0e72195c8f74247a8e214d2115d00506d646a2078c01d06820cf41e883cf066e03c45f38c47190232ac0e4824681e300741e8803d06820c1c078801d07960f441a0834d17ed03c622580f0835f131c26891a681e30d2c19b801d07a20f041a0833d021a1edc3c287ef076e42ac454827304be09d40c881af01e22f0c61e84250456252c42886f318b508ae1a0833d021a22a429a9481140a317462c835f045503c6086801d07a20d04454833d08460c6c38e80f1125a48543eb87bd0f82074c77e40f18e7a1d7c3df835f23d900f6181801d068214d4086834d04ae22a4212816b0cda03c401e8341067a2f0c38e831b0df61f942bb8c08869b07e400e41e38aee078a181d4f70a69095e105801c839715c408189330ec905fe77784cb236103de05d8960803b14d44d3801c816f19c4a028148804f19848d48ee7098e460a00ec01d004e14d4100809f045a0f7491194ff078648b40be817f0b2e02dc32a85250cae2a9caa2820107ba03dc48883b3039505fe04f822d078653fca2683dd245a0cf445988150ce2525447140b78af214d2013c5350402007404f822d07ba19b4013946b08f2488c42794f70d063c24292808b0b2e02da013c535100a080400e809f045a05fc3188525089619b41ee8303109e009c02d814904d6214a013c09f0a6a213c29286310682165c01e873b14d6508c286818d23ae3c047b4827504fe012487690b123320154013417f8116080207cc4d11e0102de31888e280b75024a4c8802803b016c29a8201067a02dc335817f0b2e00f49be86550e72195c1df801d05120f8c39d91fd010b07f4246401d86360cf402d83c10a6a02dc0bf859704024df431d86550cae0efc20b801d06ae1ce4335803d0142043437b8de9085e13d4a0d84b3010a03e200ec8b1129611543ed801c81f3095c3a78e591dfe42bc87580010d5e00ac36a80f884af47547718e331b9e425c86a86d100021abc07cc055105a20ac95f8109124208d407c834d04ad0efe100805b016e05fc1ab85350b2e4df432a8657067a1ce431d866b007a02841e08341001a0fbc1df874f23890efe21287db12a624bc18d876512aa209446b887912a220844a5885106820cf420c81f102c2077c0c8843310460efc19b8c8c886733946038cc50aa2154c52344198832339467387410f02322ca7c87c48833032c2b88c5a87df080402d80b70a6a05fc2cb937d0caa195c19e873923d20d5e29a859726fa195419e86830c56225433583410fea012c3f681a70c0e12c419b942b0e8e0f8c1ab870b0c2905fe29a94f702fd09a650487df28a905fe02d833d0e720a2432b8148816f016c10080b705120f8c045853529ee149431881498df6477a05bc5350b2e016c1008a85029205c405b41498402016c29a859701420a2427a833d0d1a4a449f38148816f4da429a405b8a6a080419e809f00b602dc2cb920903ca055430c81bd002201a456540b780b6080404f80b703ca213c0388564816f14d4100809f00b60cdca7b8657067a1ce442783410636238c91687a30116003420c80b710f62f5a05bc341067a02dc3a08c8b07de30f205bc341067a316c1f78ce480b714d4a7b8201013e22cc29a81e5109e0cf439c805b15b21a0c2cb881511c64cb444b8f0280b7080419b809f11660cf439c8e410a6a079442781ab0cd60d0402d8651245a00f4354817f0b5618e42198269016e10ec63888cd25720a54346824880b7080419e8739066e027c459853503ca06ac42788ed00b62054471932d11ab3bbc44bd18b042e477a02dc33d0e72080419b809f116647b429a81e5109e069c335810d0b2e22541348607122210bc13f8913000220b441592bf0212225c1ac818d2846002402d4897912e4ecc82f90c90056235244bd141112e41ea489c7391ddd2446a0d84db052923b642793570c0a238c2cb8a7d09de1bfc024936891c7205442948b38a6a53dc32bc33d0cad214e77787dda3161f2626391b08f2313448c54761894a46f2391d0971b9e00dc76346618cc245dc2658ece8cc3134448846578c62143e0fe8458870f0e1c1be450d83ca213c2178155155113c6286850f09e10efe1df899118b5141634784950a0910665778953125e1062318c341067a2392311c623039a070474a462391da3f5a310d193239a134477b461ba69a22ca2f4d41f144605422b6d00f039e45722b0c89f08da11fc289c1f901e111b681e81c9227910e61a094188827441488984d11d5d0f5e4bf92ea87270d2c3c887dc862b131c76142e58826197a068c2e507260fdc00f831501a21e2c0fe802f0872299433142e581a20e4c1fb801f05ca4baa1c9c20f01a10c56a86819d81a24bac00f819d05cb27bc1c9808a833b4bac29a801f01a2067406c89ef08da022a0cec19d01a1044e3928739106a44da068d50d003e044c2af92eb13de) (q (ReplayFast.packedGroup 6 0x4741d58279051a1afc35e868f0d1a1aaca1492b9265a0d5c4ed876d00ba40ac6d18f1710821dfc36f8601209d01760f9813f0406071c6988ea11ce601743bf86011de9080e1008595156904fe1f1813e832704641158433023a0f441d58279051a1b0437f8e9b20b600b499690231a5a071c85093b90fda4272067c119045610cc08e83d107560d2c13c86c10d7e1af437f86ab07ee007c067880d089e0f7c0c9909f04064af20c9c3f7003e00dc34282b910c6219444588c3065a122c17885b90e4e439208cc119051a3bda08cc6c1214610cc11586ff07a209e408c90e905e21af48fb8051005a0d2c1d5909105121aec3558685057210b442f886310ca06fc084888b11861d344eb832d23e60e542278d1707ce4cb41ab80f90ee64144245833703261cdc2ca8ace88670d2c1d590910d763f0c1a583ab212209e47ca843b00aa1bfc219834b0756424411586c1265a3e147bb81c7085910ee1a583ab21220a3473d443386960eac848822b051a04bc73d43d184560f4409783d106960eac848822b04f21b0435f86bb0dfe10cc7c08fab1f22015421681c7265a3dca219c6bf0d76462c1e88051075608ac13c86c10d7e1bfc841802b085a1acc0e3885f021240f49ed9191218e1b7c420442d8056312c35943d1851a1afc76443ab87a21afc1d591708833090c19643d18d7e0a341d58ec907561afc35d918b0d7e1b0411583ab07a2420c015874d0d664634209c85f0212095a1f7c831104d0f4613c90c687571bfc1d584c7045609e414686c10d760cf4867908f0d0a015442f8109189e46cc8dc83bf9a2e1fb41758845236d0eae1468ed504f20a341df83ab1d410efe42f822b051a1b0435d83bf0d0a3bba1dfc28d1d350eae115805f0212205c9cb82eb051a345c77843578dfe0d2c28380cf0b350d2e360803d051a1afc3919097045609e435d86ff1dbe0d0486991c50d66217c0848c4f238e50cc7da88410dbe472c3f68620868345ec76f84c723410c0e1a0917e8547431426390cc835f06bc8c04257902e090e1758d1684570a2401e911305120a3436086ff0d7e062434786bd0d761a3495c912b051a0a240c4932d205e419c757802b2852424413c90bd00aa44148938de50406276c12b9525029a071c6968ac700f644a44168531257e1ed403b42038b3e007c40683e507be1c9c05985de8313257c8864187898e443207cc9491b2903c675684c72215033e067818901f21aec37f847f007a1a34078871b0cda0f8c1ea86bd0d761dcc144828d007a1b0435f86ff040612bc9c182431a2e200c5c389db029a341464f8187133d080e38f871b0a0e1a343488c7918aa276c47a87b9096e1eac48d40cf8312141c07c83e304020f7c35e86bb0ee60434115871b11520a8c33c867704060f8c1ea82890d821afc35d86bd095e388406a80cf27060eac21682431e321c3468b93f11006276c5c342a38d761b0414486bd0ee60f7c38d810d1152141c1f182010ee6080c151920a8457062437f86bd0d761afc23f828d067a50a4848932d13b60efc0a641898dfe03e41ef86bd0d761dcc2838289007a1b0440685990a0e476471d911f0e361c9442384af161503e637f86bb007a0a341ab818901f2007c28383410e3608f40fe85a707ca243a0c4c6c1007a0d5c84b83030dfe11fc14686bf0d761af433589db07a20d0401385110e360d2c1f7822b008206240c681d71b410fbe2498cbe845708ac1b584c71d110f461ab86ff01f30a24146868d01f10efe7e181f320950d5e37f828d0a0e0d5c181847f0d7e1af434683bf13b64ae49969303029a07e40ef820086bf41c495c43578d761af41ab850706060d7c38d86ff08fe1afc35e83bf0cd6276c48b81f904020f940fe82ec877f1bfc2cc435f851a1aec37f833c86070d7c18140f1851a03c41a0435f8d7a1aec1abc247003d0c0e14686bb0dfe0c0ca14833c868346942638ee286070c0c1a0850704020d3638d8332869739c42638f4c8407141c10143418606043437f828d0d7650a419e871b011622a219ec7c91ddd0c0e283803d0dfe0f941ec81b706061ca42cc904286070f643e542f78a1212f468b42579f3607cc81740f9a702053a078c289245500f637f856b0d821afc35d86bd01e21f4c12b83031f12286c2a0888d017600f432782f71c822bbc4aa882508ee058473280f9071e0f7c1f192ea81f31e54393809f01f2466217bc5770e3a135a01ec6c104ae1a3437f86bb0d7e15dc0788303111a0bdc01e871d18b607f45e4403d8ad60074915803d013e346217bc25705ee0c0e1a0830304ae1bfc2bb85810d7e1aec6728819003a15ac04f833d029e00f43a994330f223bfa1a0c30304ae1bfc2c0856b0d7e1d6419e889f04010cf600e809f08250cde2a68c58860f0e2c53c43038dfe15dc2c0896b0c99095e37f85770b02162c59f86ff0b160fdc2b586bf0d763e24329867d07ed03c637f85770b161af4078825707ee4cc45a542578dfe160412b8303003e1962181c25701e21bfc2bb85810d7a4cc4680425781e21bfc2bb82f704ad03c637f85770b1603c41fb8257803e12b2078c6ff0aee16042c5856b0d7e1aec35e868d01e2095c7c48a1b119e150431b85011696495c3b980dd281618bc58b803925722d1c3c3802684af1aec35e8247168903c637f85770b0215ac35f86bb0d7a) (ReplayFast.packedGroup 6 0x1a3425d813b02821ed48918031a316426c8d88fc3298e438200fc3f7013e4bac2cc8141013e007c1838f870f29000e35f86bb0dfe01549c9885300f2000c1fb86bb0d821bfc2cc888d00aa4e4c13a805d0d7e1af401880ed019e45dc76791072112015c15c842d01df07e427340ed87ee007c8a28eb920e643c4406802b0d661d3415c844f10c6450c4458418819f007c02e86c10d7e1af437f87bd019e13dc07683670572237c2c78307101903b6833908d21161d347ee40cf80ba1b0435e868f0d1a1c743c18781098a16746b0869d25d60f2c213839309f100c603c800307ee1aec36086ff0b322234283801f00aa4e4c13a86bf0d7a1aac0f981890062046474d403185721cdc01840518f061fe2018d27b0d09000e37f8055272609d403c805d0d821afc35d86bd00621afc00186ff00aa09d403c805d0d821aec68b866d061a19fc329805080071bfc02a939304ea01e402e86c10d7e1aec35e867901de000c2cd8395126200c607680cf0fba071c3a680572365000e37f86bf0d7a07cc13a805d0d821aec35585950272388411587b500063b2474d8eef1ce60d9c2888c49060e0cda001c7b5019e1f740e98105098e423c7a788d1085a000c0184105a2e2420c02b842c81df1bfc35f8055272609d403c805d0d821aec077859500a34e4c11580511d5e3b2474d8eef08a60ae4342886311161d3419682431de101469c9822b019e1f740e9820103ca01bc49f8051085a04fa077c6bd0d761afc0f986c10b36141c11580ef038e013c028893e81df3abc7648e9b1dde114c15c8367046e202442a40ed9d5e3bbc3a68ef080ab01e402e86c10d7e1aec35e86ff0d1a3b4c00e859f01da01548489429265a079440480ef217e080c0c28b270ce903be73d821f1d410156346805d0dfe3b4c00e859f01da166c03c86c10d7e1aec35e8055020a3a840f980ef1cf50416346805d0dfe3b4c00e86c10d7e1aec35e810480ab071c02b8055219d071e0f9822b03a6045c09fd0830233131c84741178056312c94241058ca60e5476481f3027e0eac11540ed8d1a017437f8ed3003a167c2cd865300f21b0435f86bb0d7a045c9c08395030e03b47688edd1d863a747528037250a217c0848925102e041474b40ed81da4514846917900564a140e983ef10c903b6076802d098e01548a69095250a074c625411780ba1bfc36086bf0d7a045c08c818786ae3c1a08cc119038e45148468fad0056061a0e3c02d098e3ecc8a69095030f4a144308d2282333b4476e8ec31d3a3a047528037250a104c1a541178d7a017437f86bf265a01e436091931dee45948fb90a320a200b4942886114bd033e4ae910c80f3033c03c8117051609ec7ca811d2179045e08c8f95022e3a8208cc2752a49033e03c86ff021a167c2cd86530a0e017436086bf0d761af434686ab27020e54067811903e608ac19e813f126209d40c38e9b1daa3abc778821d06ce0ae43428703046e217c3be8810830f04bc0c3413fa19e131c75040eda1a2131c75240cf8d1a1bfc9c080790d7e033c865827b04ea163c0978ed0819f01e435f80cf1d92431c09782752209033e03c86bf051609ec09f90b880f31bfc02e86bf0d7a1a340e382f101da4e0403c81f30516449a03cc6bb0d7e04342cd859f0ca6033c35f810d0b3e1a349c086bb0b36194c1ca86c1045601e476483ab9d363b5401b928510be042449288171d260416175810480f31a349c0810d0b3e19dc2cd85070d821afc35d86bd0d1e01e402a812307563d24705908322e21dfc942957710be0424492933f207a46442ed87708757015434693810d82131c8478f4f250a217c432810911860efc35a91b3200e1b6c007906b207d03b637f810d0b3e071c2cd865300ba1b0435f86bd0d1e03b47e383ab05163e6a1d5ce7b1ade3e147d48fa300f201542638123250a3ec4786885f28521dfc0848601267e3f22076c2f100ba1b0435f86bb0d7a03b408b821f9de603be3558ebd1d923a6c77787bd006e3bd42f187ed1de103b635e86bb0dfe0bc407783ab038e092c02e828b062643d407c884b021a167c12387ed0e8a03b41cd912881df0eac37f810d0b3e071c02e86c10d7e1af434686ab1a2e2bdc1e8805910d64afc21980ef0516419c87a83cd046a00dc88240ef80b221ac36d824b043e043402e86c10d7e1aec35e86ff0d1a1aac7698343055a220c07792bf03e61dec3c1891f04621c0c84d4433897650a495c932d13b607945ab8e031d150f46892828b022e3bc21d5c6ff021a167c40482f0872b02d4056854486af467c26391c086973b0c7828f071da23a7402c80372ae90bc637f810d0b3e166c32993af0cfd08ae75e913d098e45220f9d18f236a131c77940ed88d603b41078cc6838f092c37f810d275e167c09f8193a8ea166a09fc6ff021a167c09f880906361aec191832b0652064c07c81fb1785064e0fd8bd6827f0174360831b051e046637f810d0b3e166c32986bf0d76033e03093452576151202ec6bd0d7601748f583d10d561bfc35d828d075601749968357045610cc777802d019e122c46288332886071c82540cf8dfe1aec1d5805d265a412c1e886bb0d820a3402e822b08663bbc0168119019e426a08cc8651062071ca2140cf805a1aac4fe405d87a208ac0c9868510be042415c834b0232033c33c86ff0866))))) (q (q (q (ReplayFast.packedGroup 6 0x87c232819f16e62bea0cfc21f08ca089457a8acf07ee067c42b8aea833f191c1fb81f9156e54c40cf8ae8844b0fdc10f8a6908c9087e5178aed07ee087c5749531156e07e45674223800637ba10fc3f7043e2bec92a895111de11ec5528af4843f185c1fb420d916a0802101c38501ea07f43d041ff8d964db20e9c4e7019617220e3d11102c644220c3c73b0e4e061a0d7d14d062a45120cac32f1231064e0e48ebc830b058c236416f894a46ba09fc7270e7607ca08cd1051b364432082c5f30c7e17843d588b681f3109c1ef8d6b04720e2c048802681e31e0457240ed9d523aac0b18eb0819f147c02485d5138d01e68e2918b05a646c202fc05f09d601de371806180061c0202fc0a309c2010a02ec01d02a1015680d854e8087462c8ef8163236100f60fd8458806f114c08e8ad68063088c38d8ae503fa22a2013c33b2911000e01e80030d7e1bfc01b939304f61aec181827501da00c4013891b0fda1d340d78ee4804f00f400186bd0d7e1bfc01b939304f6009c02e87bd00a900de01886c1007a000c84b805d0d7e1aec35e86ff0d1a010c8a8917f23ae435401b928510be042402f84bb27023b8c7db93b3027e1fb48f6405f80ba00f400186bb0086454435e91d70d82425c35f917f006e4a1442f810921aa1bfc18191a50516017c40b9113272e03c2021c0310006017401e86c10d7e1af437f8077019e345c3f682eb01f2010c0308078808743cc89d91470516010a030c10502320a2c030891b10be0e6c36f8d1082331ef488e4105a2360a2c01340f9819e345c17580310fda1b0401e8003212e017435f86bd0dfe1a3435584bb270250a495c932d0e4617940278119020a21ac4378871257e2424418823501f2455481b91570dbe1d9c1d087ac820b094412a86df22ae0e6482240cf80ee1b0401e8003212e017435f86bd0dfe1a3435580cf09764e049968723020a434c09f8fa11f72562c7ba413f80b2471a082c86b257e08d44388831229e03e61b38ee71a463eea067c03d0d7e1bfc889828b068101de01886c1007a000c84b805d0d7e1aec35e86ff0d1a1aac18d82b9051e12ec03b885f021203e408680cf020a0bac08382f4820b0c6c15c807710be042408240cf8d1a12ec68b87ed05d6033c08cd0c121b21ef486d40f98d561af435d86bf007a017400186c1212e0c6c15c807710c6222c42f81090d1a1bfc14784bb00621d3407c91c6820b1d348d3881721ad03e668b87ed05d60cb406784532181033e40b91ab228e1ef48d4407780ee08c4a45913a80631b0401e8003212e017435f86bb0d7a1bfc3468031003a033c14784bb23b2461c86e911f235a01dc42f874d0212095c8ed40f185d6345c8ea40cf807a000c35f86ff019d00c601e80030d7e1bfc0b78031019f09ec9c980ce81db03c488140cf8a7e461a018c00300ba00f437f803080f342ec151828b1d3d01de01b8077071a4a1488d82b923ad018684b8723004e4a1402ad13b228e010e2638eba80631b0484b86bf0d7a1a34355918721ba456401b823510be04240188d1705d6205c8d684bb0c4100c611291db020e01647df401f8e9a47ca001c00300f200c41fb866d0dfe064a001c0790062000c13d828b00aa00e400f8043019e2bcc0308acf01da337c57380f51f35033e35d86c100ba01e4001828b04f600c41fb804300aa19dc17c888300c203e468b80c910061e949938b0115fa265458740c987f6521a021c80907ed007e02a807900620fdc00f80030d761af438e880900720fdc13d828b048e018417683271f3603b4021405580060a2c36086bb0f6a1bfc018859b00f20fdc32986bf0d761514001801f04f60174067828b1c42166c35f83f70d7a194c283868d09761b0435580550e9a0414064907713a6114c57641059f463f1c7e287bd0fda3f22064c76d1e923d3ca638f2880ab01548334031803e000c14580790d821afc35d86ab0276050401890670f6a01567cd8f35220a14443b640318062000c14581411c42027c09d827b00ba1b0435d86bd00aa0c1c404844708c2252442681f9063901560188003051605047108089013e007c37f807900ba1b0435f86bb0d7a153c2ca87b5048e0cdc02a913d08a607fc454405588b20804288847f041a276c2ef892726be065478b40318006027c02e945125d6000c02e945105160504710813b003e1a3437f84bb04f601e436086bf0d761af435585951ee200c402a80c9020a419c79e8f9f0a220afc3b64105820a04648308f271f1e1b8428882bd006621b208cc367057208c419b8c7510be144425381091e5a21047894105a18641fc2d08fa481931ea419b85111ead01562ca8f7128a20504884805505720af478f4055866e1c6c30f88a880630d8419b919f0a223cac7888f551e761684792401f8d761af48f586ff0d7a1aec35f86c100ba01e4001828b003e4e8c37f86bd0d761afc360805d00f2000c00f824700aa1bfc35d86bf0d82000c145827b0d1a12ec064803900c203b48918cdf055a00c2076c44d053e0c3a030c0612689032637f86bd0d761afc360805d00f2000c00f80550b36194c2a280c9019f018495d40c98dfe015435e86bb0d7e1b0402e807900060a2c13d801f0b3638a46a4868d09761a447c38b1d071e33741c589f5061e26b49de8d170191015637f86bb0d7e1b04001828b04f6) (q (ReplayFast.packedGroup 6 0x35c380854f25124a8c41a8d4b1d6e4404027806f20ce530c73481172271090e38985cb0d25020e00d82790105035e06083f70a9e0312041c01b04de000c06083f704f60074041852f0eaa0ce2041c0d70036020c12d800301820fdc13d884f0a9e055406281bc833b1a942d240d78036028e13d81e48107006c13d858c803703041fb801b013e0a34041832d25d5020e00d80c10ade0fdc131808300060a34051870104421a5c37186e70f9e035c0ce8729036e412c3a6904c81af035c0cec0c107ee32cc4c6854e81af06dc06b40838036020c06083f700060a3405182428107006c13180c107ee06742a7844b00060a34051853b0442263404142638182027c1fb419d81a203041fb801d0ade110c96392f302d207e409340d781820fdc00e839d14e21c22041c3b706a2099a02ac0c10ade08f4479863c8037006c02a80d701064a341ec83df02da0a0c0bb83c106064a3406083f701e614641008575111a35e429584628107067437b828f04c6020c0bbc0c10ade05dc11e408381820fdc00e871d12c2020c3f2428f863e098e1f28a0a833b03042b783df05c9036e060856f0ff20c7c32f401b81ae01541e0801b106a00bc97586930c9e0ee41ee83e30e3a1cb414e863f05fe157a017c0c10ade1e2a00dc0c10ade1e2c02a81af01ae0f0400d8711005e16ec19886bb01820fdc975847302ce17dc7bf8cb314621692017c64f0e5a0c841dc401b878203041fb801b0506223200dc0db003600bc1dc83210b8d036e06083f7066216ec2fb85a481af015406083f7003a15bc06b80030506036c44682e31b3e02ec21481af018a1e2c975802f06a61a9407340db818215bc06d819d0f1506be060854f07ed0676060856f01b608f402a817787ca04e60fc851481b7015406083f701b6139c09c854f07ca07e434e413989ce000c1e086f7018203bc34e83dd07c613e42ce8051018a179c3d58fbd128a1f12062c44d0189036e06b871d23de03041fb801d0e3a0094211800300aa035c37b844d0a9e239c1f2845b02721bac38080db1c960c44187840f14e644646d7873d0fe61dd415382010c72188c31d80410fb605444a9856b2ad9036e001805501ae03041fb854f07ca04e400e86eb1bf615bc20480db0b6219bc3d7877708ae1cec1558c5f029e4af430340db80aa035c06083f70a9e0f9447380da827303041fb88e7143a036e39481b72095035e35d80c107ee00742b780db0bae281c9fc80d911921c0202ac0550d76035c09c80db818215bc3e780da8273035c06083f7003a0a3c02a86bb0ade0b6c2eb8a071da623249fc40db81820fdc00e856f13a21baa06bc0d701820fdc00e828f00aa1c4401286bb0ade04e416d9517047605440a380db2122153c1728177119216240ce92eb0e32079496b844b07620b3a0cec0c107ee00748b6910105e6430a0bbc0c107ee153c3808221035e1b8c96b87188273035c060856f07ee007414782290f161a4c4b383b881af03041fb801d051e01542b7832d0e721f3c0c38ed304c6232202ac0c107ee007414780c107ee0074360831d01ae03640a884150eaa015438082210dc61ff202ac0c107ee007406c805481af03041fb831d01ae007409c804d02ee23220c3c0c1130a0fda09cc0c107ee035c00e813902a2053c0bbc78901820fdc00e8176827303041fb831d01ae007409c82f1066e061c0ce8ee0866f03041fb801d084e296a178c0c107ee0074366922d02ef4f24975413981820fdc06b801d267a04e4366922d25d504e606083f701ae00740bb813912e9061e060856f10a61e2c38e869282ef08fc06083f7003a4cf40a390912232214c0c3817725d5061e060856f07ee53fc745833681af0c7436080c107ee0074308824905e20024003846701ae1d540a392bd030e042a19bc5150e3a1a720c3ce29066e03042b783f70a9e49946fa8186866f1114111431d81820fdc00e831d066e111c230842705e2213a19bc31d0dee03042b7872507ee00742a790ef226e3c0c37783f911521694730864b2a3a254c46b892f01ce030431a8571005a4ee43ae431d865a00bc06083f70a9e15bca8b80d10e320c748b5432d8182102a18ec71b0f150c5600e814e860f377c3fe43038c9e07e446d94930b890bfe21287cd05fd0be600e86e724550b1675784cb2219094606083f7003a028c02681470b4a02ec411422581820fdc00e856f22020f8c1b840eb803a025411240c1a69e287c9468251143e0d1440384fd11f2030450f892301d60d64327890b0e3a254c4aa8879104a0b1423b836506d60fa2075c20f041204343f582f901d616a217cd34f0fd60be494681fb06062774273430387c2152499e866285f307ec17c865d04790be610783450f86157a0c9c1931d250bd61e783cb0c850bc61478297008e54ea176c74b0e710ae636284a085471bec8d7429f8b6626b212bc237014a08b212ad18f236a058c8f1425183f60e9a121c22106aa1c0211bca81035a4e4c3db87b08463205424e85050ba90886001926881272b6c0498b1504422ca41fb9531121d024e56d809303fa2ca2049c093040207e456d409387ee024c5528b4081270fdc0498b212a262d1420f948112a223bc23d885708c9024e1a383c70126387c5a2409387ee2dcc0498464844b01140a8421fa516000c148419f833e28bc576419f87ee) (ReplayFast.packedGroup 6 0x1084014802b01820fdc473928d002a00742b780010b8a1a9c31e864f12161e0c4a5895112aa21444488825013e0f9414c82290912231c3348641005a07c41ba83730176031c05e83ed06922e3c46480e90df607dc0c8805303ba336477d402d81820b341fb40018052005406083f7003a0d1c1e380010c9e1c743c1861d0452027c1f28298800300a4015802d00020ffc59e402d802a03041fb801d02ee315a000c029251a184411480c10ade08f421f83c7005611141fb8015003a027c1f2801b04b6000401685eb005e44fc75f804d0286145c263914a809b0054060856f0e4a1ce48b3402f802a03042b783f70df61d5c0a1873922b900b61e38347084216e43c383eb0e76380415888a480030f1c1a3801501820fdc00e8ea721ee43c437c86fb005a0004416928301f6106c243402b805203041fb8015003a15bc0cc802b013e0f9400d8299049608a42238461082200bc14e831f12ce08f431e854b068e0f1c6ee8836805f4a34060856f09ee13e42ce84c1068e01441e38b5e805700a4060856f04ae0664946802b09ee139c260894b10a200bc0c886f309ad00be06083c307ed00ae014928d01820fdc00e801507b6027c14c86110452006c130824b1f1a10442b78967053a0c7c11e868b0bba1104333802b0e221c9401780e905fa2204442887710b20b040fb80bb018e02f40d0819b049a204c9c080ec805f097c06083f7013e00742b7804d028e19cc32d813e805703042b7823d063e0a7411482c310ea21fc46c84ac80530344015804f00521c6401780d700aa07443898719018215bc2e5878a80ab03042b788a90c7e3984073855f032e193c46385ab299a0ed42d2402f805203041fb808b0d2600bc2dd863f0abe1784482890a8053013c01480d7002a03041fb801d013e0f8c4fc402980521a4c017890b048604144a8863f0bc24f0441087ab0be100a606083f70a9e013c00a801d0782027c4fc8297018a4fbc0148693005e0f24485871d0b76039c2f0894b12a610fc33488c70346214446b85a503ee03a412889890ec1013e06083f70a9e005400e856f022620d489886fb0142050c3aa8371044a20a41f189f90f8227443cc913880570344060856f009e00ac389805505ca21f4190864f08e20da202ac0d101820fdc027802b011619bc2a7844d0ffe1e942b7878b0c9e07f43ec85c28057013c38c841d01820fdc2a7801d0ade22a42dd863f01ce157c01581970f9a193c21f878324aa0d1ca66894b12a2228c0b088991122208414d8fbd2a521784114866f05c60b7c1fd87ff10021e943d987af275a1f144ad830b09221bea027c0c107ee00542bd402b81820fdc05d80d9033900a62e281fd0c7d006e00a80c107ee007404f8ff4802b00ac0278029002a03042b7801b024e0bd40fc83030479006e00d86e900c200ac027802904f20054060856f088e05b42d58e3704b601541d781b3254207a46ec874b04021c9439c82f522b90156001802b088e00a400d86e900c2005402780c102da16ac71b80c50cde15bc9c894c300961ebc4c7936d276229d46e185df0bb251b444e862b05da1c3a027c187005500a606083f7003a00a483c8029002a03041fb801d035e0f5a015c01525d500a60688ffd0052006c12c80c10ade110c00a8169018215bc172801b0dd2018400a8795018215bc1fb81f904021a7407b835a805303042b78015027208f200ac01b0dd200540308259002a03041fb801d005210e412b801b04de098c0159067018215bc12b83f708720f6c00e825f00564a340df93ef00aa1c9439c90f91d66443c02b8117226a013c39d405581820fdc00e88c9009a1b4c4b1404f81820fdc00e928d0ade093c3928739224500ae060856f03320fdc94680db063e139c2f3859d0982252c4a888dd11de11ec262824f1cae2e0c26b40298182005412b801b07ee007413c8029106a0f0c0d48166805303041fb854f003a44aa00ac0c107ee00a4946844f003609ec374801d0ade09bc223920d000609e4380804f25460bac015814702a2005407e84e50e4a1ce442786a90e4e1cec8589135233222247b4402b80aa006c37480030e0203041fb8029003a00ac2b78447241a09e402792a3251a01ac12786ad0d521ce4561800f091e19bc3c684a880d703041fb928d003a24ec09e86ac80ab006c13c80a2809f01bc520402b81820fdca348029803609ec0df80c10ade020c001827904de099c027825b005601ec0d7805527de3a74813907f212a06f40a981551fc600a4413882d10861c641ac838f02ea00bc34985b90e3a1e644e890b280ab020c133802b00f6013c226801b000609ec0df80c10ade4fbc02a8e972082015c216806b20a901ee03d83270b761f8431f407b89ce13e40d185e680ab006c027825b04ce06f40aa805480d74a94183873480ab006c13c827b03cd00ae00d804f04ce020c13d81bf01820fdc00e81af27de444475b802f01820fdc00e801b04de419c0158827105a01ac95f8055226d01ae00d80c10ade4a944e88a4880ab1c5438e930e809f099c00d826f010609ec0df86e90dee03041fb801d25124a8c41a804f00de01ac833816706b2153c41a80c107ee00742b781131d6e444481a8f9f0a0e00ac03d8055105a20bc95f88e9045e046c3e34267803609bc13c8003010609ec0df86e901820fdc00e856f0cde))) (q (ReplayFast.packedGroup 6 0x4aa05fc6450e5602d60fe8ae48117028409f8175258a03ac58980c526e2506c0f383c103be06b4063824302261bdc26d86070e721e94144839107ca022a050c1e70782077c09081ad034e090c0898a5502ea0314063863b027e1c4421786bb0b12024439c8e270e661c0429e83e507c60a0c542869f0c0a1bac6e483fb1b5202ec35181070142081409a40a1812619140e2895311ae040c457407582ea031c08981a100ea1ce2043c049258901d605281d704a2330c3d287ed02ea031c09f83c101ee1e143d787f101422aac0438041085e2a1473686f700e90286063862b07820634962842f150a1bdc35d86fd04f21bac22886d305ba053c045ce6d00eb2c7432294650389013648380f10a35011e11480ad029d004e0238013172d011e04f806f008e00740eb804d048610bc07582c10bd1013604f806f008e075c9ed807107ca0f8c00e939325725134149868d0226069c2fe92c1017e23541589547009a09240048a570c72031c039c50f11c9013600e80bf04761a8c0118147016a0b342bf4047803a3642009c06f013e00740f283e307ca004c34c868d0dda1bc437a85b70526235402384930f3601cc0c38c970116003402680a10b2501ce1d1818d02260564305401380de4ae404f81e507c601bc00e8013000e01cc14992c1096e01d40c640a191aa02843a6826480eb044c0c39391092607fa037c09f003a13d401692c105320f8c1ee83e5054e052403788150b6e075c11881790d221a34136808b0f72239417180c90d4601d468b8083100501be04f84f5005a0074960829907ba0a9c5cb801d005a4b04149806f043618640de849b02b20b0210dc02d003a056c022814704361d22153c09f003a1c44a028a0928a6028c012800b000e2aac15381bd0226174a118c0c7003a20548428d3700921744161840101a208c431c80b50162051a176c0430eae479a172d10d22260b4c88242cf859e45ec8b884c923110b3e16791a102c6470a167c2d3099e46ba14fc14b0e71000614f8000848f091c00042cdaaee0002164c2f700010b0e7b88000858323f400042b198320002155c62500010a9e49a8000853b274c000429b926e000214bc76900010a3e1f8800084cf150c00042638c520002130c8cf0001097e224800084bb19ec000415b82b6000212cc8d30001095e41f8000848b091400042518e5e00020ddc1bb0001093e5b98000849b140c000424b8c060002121c895000108f642e8000845f51ac0004229917a0002112d4710001086640f800083f3086400041f1a6aa00020f7ca590001077625e800083a7273c00041d1953e00020d7c509000106a6708800082af055c00041a1950600020cecfaf0001066e6ae8000833331c40004197930e00020c9d0290001061e4ed800082ef532c0004175a6fa00020b6d4e5000105a6a98800082cf1adc000415395b200020a8d4b70001052ea7b800082874d94000413fa6fe000209ed353000104e63ce80008237185c00041178a3a0002089c66b00010416328800081fb201400040fb9016000207bc809000103ce2cb800081df165400040ed8b220002073c6830001038633f800081b719f400040d78cf20002068c6770001031e32a8000818b194c00040c1a20a085c75740bd8926389a051c7070a51028637b8748810719b4000407b8b6a0002035c0010cda015202bc9a700010156226822280a700044d3820080a3186c69f404f9c2e20f2026c71b180d00be2c58581012500b62798670803742fc0c9401595ca2b5492e8ad2800300040df92eb002a10a406083f7003a390c00081bf25d6005406083f7088e22fc00d817680571bb4014c0292571006e000801b05ea0c0a00dc187003500a600e80670295005600080c107ee15bc00a801b11ce11140fc823d0b8a0f2c53c830280370fe40004015802a198c0fc8000802b005418f80c107ee007400d802912c202ec46480150e3a00040df86fb0fca15dc192830080530004060856f0051006e00080c10ade006c014c1f90479006e00a800112c207e40e9401581de00060158015030e000435080c10ade006c0148441033100ae0008015030e15d435080c10ade14541fb83c1078e0cb428c869d11ce0cfc0cc4029802a03042b784470002061c079801b033200ac28c87850f6e1cf40148ffd018215bc00a81870332000428a857524aa252c43f884d07b21dba014c0c10ade000428a8015030e15d492a89511122252c3c184250f9a08041fb801d114600a41b7402b818215bc0008515002a061c2ba925512a222444a58783084a1f3410083f7003a0d1c72f9529005307bc14d82290d3a10a406c82de8037000400a80f30cde111c060856f0a2a061c2ba925512a220844488783084a08041fb88e70a3205b41a385ab01c21bec3e287a50956372200ad2eb000303041fb801d00524e2401480c107ee4a342b7802b11ce000427b92b109f216743c183c707750006014802b000203041fb88e70c86170c2b7854b1216252c4a988790f9a10fc94688df0842111400a801d013e0f9400d8b3d04b60a6412e83ff0452184417788c70b0a00b4451804d0df600ba026c0c107ee007449d402f9216254c497801501820fdc00e85170aee130c3b288c105621cf4a7a8e751ea2131c7a5402d81820fdc04f8015003a0fcc16480bb171e23249c086708003) (q (ReplayFast.packedGroup 6 0x9b410d8198806f13ac0f84001806e03dc000407ba2b6058c89e4037813e0494073400180b2027c000827b00ea022c0d382430132166c14580610dc601d40318227006e0874892855d1f3500de03083f5020d0006089809f042208dc02c84a302fa000439e851b044e05e437d8e3f018a46248ad80e11caa075410f900d0fda16f42df85630c0e16c404c81db13e200dc1ca8305061a4e543618d3d0f3d00de2bb84a301a625049ca85570ab6010c453892d0ec6114c01b811d03ea067c58f82bb05660e5c9fb4001842205f404f8099039605e400081e1043601ea113c873115d000602c84a30422044c04f81cb0a361bec8c48481090605e406280e102fa456c398809903aa0004824818d06b2493c113827d04e6426486f949d0469089e37d81790a3625643a484530a664e547ae8255025221520e5c08d013208440be80590946027c11b81db03aa098c0008d9d0b36128c08386fb23c229844a0915b03960d0c66f855d262232120edc08d013208440be809f03c2041c0d3817914c2086c1e2417d80b2128c04f83e303b605f410fc51b0df6095480685c123110876530831319bd084602c84a30226027c01f84e91446543c062817501c210c428f8211043a11d40ed8277050e1fb413387f11bc6337c37d8cb4843b084451180c502ea10c408980e1007e127c3558507244e1b34a8784e900b2027c1be87ed0a361bec8f08f5d2132477c8f186d90e06087415f877d0f0217e210dc11313e217fc0754211944607fe062829c80b3023402c8717014a026404f813509d2127c34684bb054504d609f81530b56166c099c51f03a504ae32387d480b304ac02c81350265072e86f91e105f63f0209ac135014a0a1ca3084bb06fa052c99141798a36243437d847f23110166095805902f204ca0bec14b0e7505e6089809f02f205f409a80a5011a4fec0e580c501c212ec28d87490df6462480685c123c61f7c99141cb813e0716052859a82fb029404c8113013e0f940f089f10bfa03ac2cd41798132044c0bc8633026a189c30785fb03b602949c98387052105e60ea80a5022626d209ac0a5022616ac15881d5103504ce09580a5054504ae00180a50e021b9c8b880a500061c0437382210dc601d40ea827b051a0a14145910d219e45248479007236646dc2aa891d04a5049611280c50b35016602c80a5047a003c130809f005e45ea02cc0a5047a003c130809f005e003c09f809f00b208f413081f11219048653f903e819747842a391b281871d6c3ac91de8143401c80081632019026e0b191e680b301640528237013e11fc591809b050e453c050833b07922cb2050c5070141026e04f8059014a11fc283809b0143038c57a80cb1eb1026e04f80a5046e2c8c00780a105c6026c71a40a1850208e458c83c7229d026e057800f0185016605285071446027c007858300b20a2c142809b08fe02841718e35015e030e17084290a350286052800f013e141c511858300b20a2c142828d013611fc11b80e3018608442788f3318a224e41e48c5c8137141c04d80c31e8d026e881839f023a3e9a02cc0a50a0e288c046805927f60b3a02cc0a50a0e288c0078059073e1a6a02cc0a50b06141c511809f0136425c8bd805927260b3a02cc507238e1a6c8698fb501c6016415694c4813709f43a1408f811e048427184b30dce35cc09f800f02ea039c315809b266a09bc30283e3062e08fc13f823913be3364120813305521fd41bc409b822629b409081a1047a023c6b9800f01424a2422683e3148209d4122809b13be18144f480e3054a09c46e440a18242023c27180a106360492050c00f011e048426d84e302ea031c0898125003a18ec0d084a30dee02840958093115e00c42b8943e82570adc439812303961c6c10782270be902867778ec91dbe142c05080928243023c08fc6e700c1040e2be8c08811f040c09f8175018a023c18b92da811f000c08982430c0e039c6b9800f091e022c04784ee8207044c0be82430c12075407884ef011503c635f824a81d703140f5925881bf037c049857d19c9037e2c3857116550176089805c8117044c03082212049021e2d582b080eb01841108c2a80bb04142f7400f82ea039c06380c5011603c47138061001e0f8c03a400f81ce05d406380c501e203ac09f808b010e389c03084ef045a361c39c85890226079425f800f25ba017427781e5097e069c259822d02ea0314063813f047a4a240838f7913be2dec748833b0206037c04941038dae047c3de812a81bf2c7445785712391003e0d382d5001e0b44020942305b6037c10f838b2a9a4a22078c175027e022c04380e7085e076c0ea8251264a07c4217809f02ea031407880a126b503c6217809f02ea031404988af0ae24d6a05fc0a111c2024a050c90d0ae621ca045c08b01ce04fc0ba80c51b0d022e04580a103c205d4062813f0572031c07580bf09da0b3a075ce27014a018205fc60506f902860ba80c5027e0ae4089809f01ce031c121899b07c6029414683e529da08148e4918f099e478a045c175018a031c09f81df03ce06b409080a128361b1404584f50c0a02fc073813f1b0e4fe49b18dc8817f04fc0ba92c501d60314063863b0e721b1409f8b1326e2506c073871127f202fc22f84291b5102fe09f873b09ea506c1e08dc91b1e10d418d80bf040a) (ReplayFast.packedGroup 6 0x3bc079801d0052059405586971522011200dc02b003a006c35f86c50e91006e0158013003a051c001810501de03cc2db849d0012002c003800500de01146cd8065053a006c030406f9522528c34b940124521d22032c0ef103a06cc0da402b81e601dc0158013003a051c07780f300ca0c3414992c1005901960158013003a051c07780f31a2e00b404b849c800703cc0328077000603bc05e80f300c20192001c06500de019407980ef0006126407f8119013e014c14681190282457c3a6915c8283073c0a0874d11364fcc8084141839215b49f9904a81ff019407980ef0006126400e8189051a027c87a8053013e00740e481cf205e4fcc7f4401fa256007c8f7406f802600742a39091028d01960378065003a00ac3a4406f80ca03cc077800309320074021806f12b2014c17680d781ee124c05b406581e603bc01791e701e603bc0018499003a01cc01780bd01aa00a40e3875100c90356077849327f101ce079807301aa017c46a40d58eae03cc00e802b129d01ce00e874880cb46740b191be80071a3c346808300ca01cc164880107f6000c063818e8007004c04180650d1a01cc40083fb003a03cc0778003080a362c39c80d50d1a03bc079801d270212ec1af40d581aa0bb489540d5a5b61d22039c0ef01e6007401780610e91019603280fd01a9019606b8d1701fe01cc079801d00ca035601580d480cb11340638d7d032e0ffc4a48065272600b206bc14b01e64fec06ac0731a2e03cc03b802d013e014c12b80b700861b0c12a80b186661e0428940739a2e03cc0ab825701e603bc00e837b25b62824039850f0291028e07980768057004c079802a80e703bc079801d06f6282447281488053004c07980288097174c3f1404582260414964401b802600740a380ef017a1b9437380f3010636940d7806b082a025c07e927300e6214a009c0f3002601140a08113003650a406888ea8037004c068801a8027004c06b8045028203cc025811f11d5012e06b801b808a05040798ef723ce085c8c9401380361dfc34b8141008a03cc00980610059004e3bf86970d1e03bca0b801d0282028c058804501e6295c25b8071059649a446a80c10096004c100404b8282035200dc01b009603cc030801d0dc61b9c022814103120466429874d2366072c8c640b781de00961a6889e803702dc029804b004a01140a080f3003a2354060802d00365134a0480d58e9a1fda00dc0f3008a0504016939301de0564029801d0b5617f440e80410316006c40e837f052502de02580ef01e6004a025c0f301de00bc0704025803a18e401287110c72038424981e9080e07ac022814101de03cc05b802301ca03dc111802d00e21b7402d804b0026084a05bc0d501ee007401280ef00e501169e580f301de507c00e815f128e1a3c3bf868d008a050408c80b70eae050407980ef279600740af941f128e1a3c3bf81b300a63bb471e81cd201a020c2ea415f928e1a3c3bf868d27764b04a0f92b91b36044c0a985ab059a100420682e11cfd0466890847d1d5e04142668de502324434089860102bd06ce07780f300dd05e610584a51a31022648a822680bb03dc092402f81ee00bc030814b1c4d00be0bc8d8703660174017808903ea10bca30820483eb01742cd4179836601742cd817883670174044859b059d017604480bd03ea06cc02e829e8367007491582ce81131c44960937128a6501455e81b3103a002c003821b045a00740fa80bd1f32009495c83ad011201bc6dc422d8b36086a10ed1211d5e1334886421ba6e2084608281428367514c55e884e812b337c1a1895880f701ec8a4408981ae0344504826927c9017606b80d1003a07d405e849304222af404f813b0976080402e86c705b21ccc9fc82a10e0e22b410d405d8366084404f8201017a12ec0448095092604ec0a08abd0e22007401281f501a20a4410e93ad04361e143f4805d07ce18246c392f71acd08764a489b2836707d41088abd017a12ec04f820101120254249813b02821c4400e802501ae034413b81b30ac209b49f2821b0c6616bc9d683090fcd06ce068821d036a06cc1d987e90c0d0846388801d004a02f40fa80d101460b34116806f005a37e450494530d8a4eec2e78339052620741d68210845b00749c093930ab2051a060c0c12241087e81f903d02c6412210ec0d100320574a5182cc8437256468c820b094a46bc3a891b28427080445087f68423359c1f3420591e2472c3dd91c283eb02f403041dba5b61264511849b0d1a020427a417d822604147ad40d38682034c76482d31da905e609f8d9b0acd049645a8d3e80ff01fc37186e50d2e1a3400e8109029605e4145828904fe04940ed83a5022606640be81f304460e2c10241db83ca079c0aa859b0bca06bc0688223111e101c1c58619031a25b40f98227094a1ef48a441cb898e3bc20bcc14b0dca090c00b817882fb271c274804903cd05e637186970d1a050c144828b04fe020c111888f020a07940f381250716084a092d265245a4c8a084c6e5033501fe372807f04fe428203fc6e505163bd437191b70dd2439c09284c723224f2c7b1801d0b3647c48db807f1f9214ac8f6823310be042440b82eb020d04963728125236e132c1458ef4824b1b948e540d38682132c2689170807701642518113018a068400085ab0076)))) (q (q (ReplayFast.packedGroup 6 0x30c013801d0092117c05b80e6804f012401e802703ca513400e84f5016f07fc2cd404981ee097c01e80b709ea03b4016801d019e0f6c390944b03ce079407183ff0092069415780b9066a041a067c03d016e00b4013819b170e0a740b8813c816f033c073819309b2035c07480b703360f840139293010608bc98140e987b60f84013803d03ae01c425f9291037a057415895470afd035e067802727de079c0f2815500e212fc0de8443076e0ff4a2540cf804e117c0f28071252212fc0f3815501f64fbc0de803d07a61e4c1be403d807a066a03fc07f00c100f601e80c381ee407201ec0c312fa07c4001822101da0cd419d873901c6041c04180f7022e05a41178569007a044458e91ea8187009c19a8218804f030c013804f82120182013c0c3049e009c0828043027e16ac26f84e5009e005c3b58186804f009c01bc00303e1009e1f280c3006e07940d381ad0356079c147824f004e1ce407c92e1067606346d68e90804f030c01b81e5034e079c147824f019e10a407c82c7004d033e06786270539033e14780e3049e030c0f884df002e39a40618037051e093c07b811702d211a4182803d02222c74901403d807a1922061c0c3049e033c06ac0590946044c08280430b560ba413681d51cb9033e06180a50002030e1f281e5018600b4302819a818707940f3815501860336082829c8187012407b8968816f029440e4043a782030c05b8043092e12540098181020a48bc1f181e100c61c5c10880d10a3e14b431c85d30b5a16bc6b0916f004609f47b7829b06ee041a061c3e3020a004c11292f90b9a026c0c0922d210202fca338469080609f41c4409b820a0f8c00f8043016e0604082922d03c20a14031838f0e2e173c09981428087060415885df0086021c3168797245e0f8c0f08063013601dc3808697111e06f204dd22f0302021c84082b10c5a004c04d8169017f004c05ec6fb02de089a05bc0130b360842059c01d048a004a055c0830341026e1d281a90b99022e04d91b880bf16ac045805e81470b8c051409b8136464a054c1130c124ffc30540a38f6a067a04bc087002609b44fa802c810313d4277804901e101e60718041003a011c07240738ad607c405f4065838608541c0405f885e03b402f8087008a16ac08281130c721484059806480df0d0c66f80c080cb061c217802d00064ae43c98167024901160c3878f0b5604140bd818118da060c089800301da3d6c045802d008a18e402fcd311c7a085c705404589fe140434a84b50045010e082817b13c500ce001801d07ba31a2004c0430066002426591c480130024019817f2349010e004803302fe3b8a019c1490012214c01980030442066c0924033806603448f7403380123bbc01993cb00063904030807f0022079c14187b505c6048c0cf4033a7963d7a008c0cf04d50026004847d023e2352004c6fb23be00440048e412852219c00389c70556147c09f40118df6047c8ca40098066390400480110f2245fa008c0030b3500266cd81130022056c00480072572295c34684990ba60962019c6fb1d9a3be435f86e70066020424e40338dce1afc720942910ce4e4c9c080071d4639f424f82ab0a3e149c7718e77022a24a405486891dfd00460088814805f12e425b868d0c25004e0098057000608440ed4029839e0724014402b818a050a014d007101e40fa00dc2c52225004e001801b0056000c073801b003a004c09b824d005e00a417280790eb201dc51d402980060be400d40138006006c0098547005100ae08f80d28037000c1678013003a006c8898fb5238650cc021401b800610bc009801b006604dc073824d005500ce7e084cf1f5100ae01780c2802700ac00182cf003a00cc2f68113003a000c01582cf0dda07bc0094033800600ac01984bb059d00ae030802b0006007437386e305ca1d4c8d982d3231900ae019802b000600748bd9113008a017c34b86e70dc61b948d091cb147647348e28285051a425c8a787bd298e472415687df1ba5017e0308045800600cc16784bb0006007488991c30dda010e3a891c6806703a4021402b800600ac550802b0066133c022939321bd0116074802b0a8e010e0018314806700ac9c990c68057000c16780330056431a019c03300060b3c169802b219d00ce00182cf0056434a014cfa91f620b4c7da401b803a44842679104800703bc00e801b0006151c01484e1002702f43a4400380060414009801f81060382009c01b01de004c343801d025a1d24001801301e603bc00d803f093a1fb40cc812d0d92091c34381b301ee014c05b81792361004e00d80ef01e6007c017809f00a6004c06b8042802703cc0198077002500ce079802b8dd20182009c0f30006006c00f802b01de00bc09d8013003a0c4c019828505c61ed46208c4308ba30fa019c01b02760074993402b8b56022a00fc01d0056007c07780f3017a018400e80f3005600cc00181b300a6054c08b8178806746ec8df8751222100ae015800302a6006c077805f017a035438293ad0d220b243dc8033013a1ce2019c003003604ec5ba89648057006c09d8033014600aa019c711000616e4009801d021a01cc7b391311f9a465c05482bd0a2200cc358883b019900ae388801d003d006e00980ef01e600740a3802b003601140c488eb005e0462022c0030026) (q (ReplayFast.packedGroup 6 0xcc14b844f003e1fb41658007023e00440628125009a1bec010805323c60e0c307401d8106000c00880ab052e007401c8223021e100c1fd840510d22c7402f890303e60a2c14290ad0191017e04180c50d9a04c4443852b01b500e60418033052e004405580c5007211f4032802509ea147c02f4065800600cc2278125000602ac019844f0076023a01cc0030066113c00880ab00c900760018033089e00440558039003a0196005802d0002049200ec08300660a5c0558011007200ac062847d02ee147c00e8287004a017e31c85a3007b000c227851b149a02d201cc08304460a34141828907f6101416f80c9026214cc03c4011810602ac01c803d119a50a411183fb080a0044146828305120b7c06485330a7201e2008c083015600f41118407080a0fec01c8077010a01840198297119a50a4062805f01b6026c03f879300ca0044020809708a60622032c083018a036c2ef806500f9025e0418011008208aa02fc00308ca00cc2278675036e0d8a01ec003007200cc22780ab00be119401e80be80d301a41be403d8106000c2328c97289a016c22586fb007a1eaca2e8ad480bf020c0018199087a317c0be93fb00be200c20381348073020c00180990f6e00cc055803904421de43d280c501c21fc43f68b7d082e12543658097272633f4a30829505261bec94e83c106361f1457f94d68133020c14b80ab00720884062949900164dac06d80430a3e174c04f8024807302ac01c8221013100e60559499030e00e424a8b7c8133000c019844f0132049204fc0030066113c0be808e8133020c06280e10fe20a5c055804301320354020806900ca027c00180a18092119204fc0030066113c99b86fb1e8502660018033089e00b40128135011f02fc232408d800607f456e4033806607fc046808f000608dc092408f851e0236041800308ca00cc0ff844b16560684024c0830df6088c02d816e806707fc0194037805a0094a07403380062b5c9868083000603140a580db01c2068437d8033007600dc024844d0946088c012802d026a147c02681d323c616c499740498006020c56b86fb006e11341fa8049044606448d7938128b900de00186fb16562c0408380370e823f1403b8fc08093020c22683f5044646bc6a890488067020c001814b1152031432781a11656036c58f84650cca12943d58ad7009210fc1d488f711fe485442d890b117607dc5768b11249e00ca01cc03900b9022e0be805e811303f40d84045808a021a037c0f706b9008601081de80cb04140fc40578006019c6c140538042079201bc00315ae00ce00180f50f4100762958e5a8033077c555818c8027000c051400d89f62aba001c03300a6004c00e800316b600cc0018037010605b409c851300ae00341a78019238900360328013051e082c006816a80af00dc019800302da019404181390a2602c468c80bb0e2204ac4a988d71046015c44f4065821a22a4019833310710176009801f02a1013e1d28027024d00e6089825c8047008c027800a806b004c0374029a5f61b2431c85d308dd009671e8e1d099a34c2011c0130249006624980248017002c02e82cf0006028400c806500520b3c011811d0252022c4a080ad1279008e014802d00d201ec22982cf0006009c01081a500c60c6c56b81ed127a00e401180ad015e250424282028033002c02e802d00520b3c0018065004e01a4010807b08a6272430c801902ba0ac428d808b011207b401a80dd1279022e0168003023a484c4a0408982e62c42032c1271a7d002e02e802d00520c6c1678003037e022403d80a10382087c0318d83014e24f400581291ada028401681bf0382087c0318d83011201ec14083d507b2019405185df0562052c361836c80bb0b3c0168041000601740454029859e000c01480bd074900a60168959004e049c143807b005202260e780a080532564167802d004e0a1c03d8127028a0724824818500510216041938a801b109420b800c8103081ca26407380e6448203cc4ef01a501ce75784d5222501b60528047808e164a034c1d90041011e0198027008e0e9401d8069222613ac2cd4069807600cc0394047814a179483e8033004e443425282268083075401040338006050c062809f008210bc023941b0026007411484f5162602cc6c780330e85011e00182108083000c1088069172e000c04f8013003a08a4020805700f101060238003013e004c0348b97003a08a4020814f01b22a1c5534047802600741148069172e0104001809f008e039c0a780b3051e003c128808101ca1fb40368195021501a604f801d0006004c0a78229004e01a40448175051e003c0d3808f018e1a8c39d808514d623948f540858e7602140fe845923d502260018013003a08a404f814f00ae2a1c797405981fa02e2024cb1f03462b5a010c0a50042128c02c90808043027c01380890b3600ec1d280bf013e02242cd803b004e0e9402480d10dee0a3403b8061050a08840f08099011a09ec3678dbb077a0d8c008822709a6129435c80cb0242224c8db87410e7e1e9c0104089813e098c0618027074a088404440c3804e027c13183a50186250a00fc0c5003d022604480c38aee089a024c09f003e012407340b9844201dc0d74027804e07c205bc073018a036a013c027013e0a74024c0c5038900f637d91e4804f) (ReplayFast.packedGroup 5 0x1fd41a191250e8207f45684017800600cc050808c8027000c008819f0066113c00080071c82003e38e80b4800f020c06281d102da03f4003852b0a3e012a003c0070376002a003c1bb000b0014a14806b000d0016041802d006a113402d4001803600440028033002e00040098075089e003c01a81e507ea008495c83e32605003e0018033002200140cf8017011a15dc00d8001064e004c03a844f0d9a00640078073212e00241a182bf07ea3d64a0592b88033020c00280170002004c062851f15620064029401b810600140198001002601d4304802d09ea168c01c4017800600cc22781248003000c00280130022000400b84bb00ce137402b868d0d2e02a46a487d101fa27aa00bc0030026001400b80110066113c1a18075012a23ec01f801b093d005e00180050002004c019844f089a0fd425d860d0f6e005c33a86cd11f62a2c01f8247014e523412d805d0fda0c64189828719ba232a002c00300661194002808d089a0122002c0030066113c0088005001600fc24f88fb09d20d0c00dcd170e91002e04190810016088c001844d19be0d0c0368022800b020c0088033089e001400d805b089a00bc01a401b810600cc2278011000a031427a8025005a14ac28f847d0c7200a42d182470079001604194290009004e04180110066113c009944d003a00dc002c05f000a0154003c00319be0d0c0c440058006020c06286bf138e04c4035846f000e337c1a18005281e006a02fc69900c100de0018033089e004ca26808e803b004ca26801d0ee200dc110800a806f020c03180c50e2e18e428f80da803b000c0318013289a00740058a8b007e01a4053401d80060044019819f00ee0c9c145808500da06e2009c00301060044019844f033e0c9c00e80130002018c0538d83007e005c712803700b2212201bc003006600440cf8327089e02544ac81dd050e4e541be4017800600cc008819f064e113c11087b712b219d4143807a8027000c0418033089e00440cf8327003a031400982210bfe00dc27a40138066005c2d1801300ee13d4016803988fa055c01e40138106000c0198011033e0c9c22787fb25ba03f41a1821d0312018436681310f9e004a00ec0030106031425f8071265a17f495c93fb07ea1e144018343080e019403986390a3e0302008c0830066113c06280ab0022007408f803900be12fca2680710bfa200c04280eb07f61014203863900ca01e436680810a6d01e6001842f0a42148c1738125047627c2032c003000237c202fc003015600740198297089e047c0088125009a1bec01080532952478a00cc3e3003100e60018083003a02aca0493fb00e2))) (q (ReplayFast.packedGroup 4 0xc8c000400984120002002c003010615ac05b40018002033403780030002046c07b802705ad00060008003001100060418003000a2cac00584650cca0004049814b1152192c3e684fb01be1094ab18a63118e0ad44a5847d15da2cb446e88ab020a168c158816103022c4488a80e1163e2b5c5c180891601002e0018001012600140a588a90c961f3459584fb01be558c531894b11ba003c0058b11222a2c7c3c2873d15ae01443348a8109460032007c00308fa000404984fb000a05840438b2d0b7a22ac3348ad68017000c002814b1152000404995631296237459586a50176231c5768ad71706272c580400980020832002c0050006002c22780010126052c20b80b5006226f4325895112ae23bc45c81fd00122b4c021851b009a00441d28a6d15aa10dc1e489c10b96003c5684011a48a07b47b080911ebd002600181fd0002024c0a580b5137a255c45c81010856067c568809d0006113c05a83cd06b207f40008093002a07b4004400f9396067a005c003089e02ec0008093029602d4004c901044d001640c8001810606840018033089e004400080130056001c0cf8005030e021c0228017008237040078008800b002c00240178006022a009c083018a036c00180010a56007c0098135000600cc008819f064e113c0468017089a) (q (ReplayFast.packedGroup 3 0x4c0a58c110002001c5e1800d0e3a1f9405586fa800f003c00b8013000d0016007801700260014003c14b003900160048017001e004c5eb800b16ba001407e816d052e064c0088059000e011c06040058012003c00b801317ae002c5ae8c11084a02ac00286fb1812006c3a08763125624b446e921503c64954918948100322f9c3bc819d0299003e004802703fe0802006c017001a003c5e14007852e001a001c0490005001e00381568007000c02740018206000200fc0830445007600185f480372bdc000401980060e9200bc1fb0001005609780008027083c000401180060d0a007c3290001003619580008017) (ReplayFast.packedGroup 1 0x17001e002400080131812001c002844d16ba02ac37d801f000600ec7768015000a113400f86fb065e4482000c017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38553 : (runProg 6 (evenMask 217) (s38553,get4 s38553 0) p38553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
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
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h44 h56 h60 h64 h78 h79 h80 h84 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7250 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u16 Z782 16),(R Z4247 u79 79),(R Z7841 u64 64),(R u16 Z782 16)⟩,⟨(R u93 Z1487 93),(R Z5253 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,Z6523,Z2232,Z2232⟩⟩,⟨⟨(R Z165 u20 20),Z3538,Z7522,(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),Z4553,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1726,Z5510,Z1726,Z1726⟩,⟨(R Z2485 u80 80),(R Z6747 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z347 u79 79),Z3733,(R Z7642 u64 64),(R Z347 u79 79)⟩,⟨Z1172,Z4815,Z1172,Z1172⟩,⟨(R u109 Z1906 109),(R Z5794 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6875,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z501,(R Z4019 u103 103),Z7744,Z501⟩,⟨Z1348,Z4974,Z1348,Z1348⟩,⟨(R u56 Z2042 56),Z6186,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z2958 60),Z7085,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,Z7311,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5278 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2309 45),Z6582,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3579,(R (R Z7550 u44 44) u108 108),Z185⟩,⟨(R u93 Z1076 93),Z4655,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5572,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z363,Z3769,(R (R Z7667 u44 44) u108 108),Z363⟩,⟨(R u56 Z1210 56),Z4840,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1953,Z5962,Z1953,Z1953⟩,⟨Z2754,Z6950,Z2754,Z2754⟩⟩,⟨⟨Z530,Z4070,(R (R Z7769 u44 44) u108 108),Z530⟩,⟨Z1380,(R Z5013 u103 103),Z1380,Z1380⟩,⟨(R Z2082 u120 120),Z6262,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2997,Z7120,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R Z7369 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z924 84),Z4436,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1567 29),(R Z5423 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),(R (R Z6634 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3635,Z7580,(R u14 Z261 14)⟩,⟨Z1116,Z4741,Z1116,Z1116⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6836,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3861,Z7692,Z392⟩,⟨(R u84 Z1244 84),Z4869,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u56 Z2797 56),Z6984,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z566 16),Z4115,(R Z7795 u64 64),(R u16 Z566 16)⟩,⟨Z1413,(R Z5210 u79 79),Z1413,Z1413⟩,⟨Z2156,(R Z6398 u64 64),Z2156,Z2156⟩,⟨(R u60 Z3067 60),(R (R Z7152 u44 44) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R Z7500 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z971 84),Z4519,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1653 u80 80),Z5459,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2384 45),Z6690,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z296,Z3683,(R (R Z7613 u44 44) u108 108),Z296⟩,⟨Z1143,(R Z4778 u79 79),Z1143,Z1143⟩,⟨Z1851,Z5712,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6857,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,(R Z3983 u79 79),(R (R Z7715 u44 44) u108 108),Z459⟩,⟨Z1315,(R Z4928 u79 79),Z1315,Z1315⟩,⟨Z1999,Z6114,Z1999,Z1999⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7019 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4216 u79 79),(R (R Z7819 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1451,(R Z5229 u79 79),Z1451,Z1451⟩,⟨Z2187,Z6458,Z2187,Z2187⟩,⟨Z3198,Z7212,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3300 127),(R (R Z7265 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z4318,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1493 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2237 u108 108),Z6538,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3546,Z7528,(R u84 Z173 84)⟩,⟨(R u84 Z1033 84),Z4572,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1736,Z5532,Z1736,Z1736⟩,⟨(R u49 Z2497 49),Z6756,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3739,(R Z7651 u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨Z1187,Z4819,Z1187,Z1187⟩,⟨Z1931,(R Z5830 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6887,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4030,(R (R Z7748 u44 44) u108 108),(R Z508 u78 78)⟩,⟨Z1354,Z4984,Z1354,Z1354⟩,⟨(R u56 Z2047 56),Z6202,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z7090,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,Z7320,(R u1 Z37 1)⟩,⟨Z883,Z4378,Z883,Z883⟩,⟨(R u93 Z1528 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),(R Z6598 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3594,Z7554,(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),Z4676,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1783,Z5599,Z1783,Z1783⟩,⟨(R u113 Z2521 113),Z6819,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3823,(R (R Z7671 u44 44) u108 108),(R u16 Z367 16)⟩,⟨(R u56 Z1217 56),Z4850,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1960,Z5983,Z1960,Z1960⟩,⟨Z2770,(R (R Z6964 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z546,Z4080,Z7773,Z546⟩,⟨Z1384,(R Z5021 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2096 45),Z6282,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3003 60),(R (R Z7130 u44 44) u108 108),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R (R Z7377 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z934,Z4462,Z934,Z934⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6646 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u14 Z265 14),Z3644,Z7592,(R u14 Z265 14)⟩,⟨Z1120,Z4745,Z1120,Z1120⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3868,(R (R Z7698 u44 44) u108 108),(R Z401 u80 80)⟩,⟨(R u29 Z1260 29),(R Z4878 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1981,Z6066,Z1981,Z1981⟩,⟨(R u56 Z2841 56),(R (R Z6994 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4199 u79 79),(R (R Z7800 u44 44) u108 108),(R u16 Z571 16)⟩,⟨(R u60 Z1420 60),(R (R Z5214 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2160 u44 44),Z6414,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7156 u44 44) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,Z7506,(R u65 Z125 65)⟩,⟨Z988,Z4526,Z988,Z988⟩,⟨(R Z1657 u80 80),Z5468,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2397 45),(R Z6706 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z300,Z3691,(R (R (R Z7617 u44 44) u64 64) u108 108),Z300⟩,⟨Z1147,Z4800,Z1147,Z1147⟩,⟨Z1860,Z5720,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6861,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3992,Z7724,(R u14 Z471 14)⟩,⟨Z1323,(R Z4932 u79 79),Z1323,Z1323⟩,⟨Z2003,Z6130,Z2003,Z2003⟩,⟨Z2916,Z7028,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4222 u79 79) u103 103),(R (R Z7823 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5237 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2204,Z6470,Z2204,Z2204⟩,⟨(R Z3208 u125 125),(R (R Z7231 u44 44) u108 108),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R Z7274 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4326,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1500,(R Z5266 u79 79),Z1500,Z1500⟩,⟨Z2241,Z6550,Z2241,Z2241⟩⟩,⟨⟨(R u84 Z177 84),Z3566,Z7533,(R u84 Z177 84)⟩,⟨(R u84 Z1037 84),Z4595,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,Z5540,Z1752,Z1752⟩,⟨(R u113 Z2508 113),Z6771,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3759,(R Z7659 u64 64),(R u16 Z355 16)⟩,⟨Z1196,Z4827,Z1196,Z1196⟩,⟨Z1943,Z5899,Z1943,Z1943⟩,⟨Z2734,Z6898,Z2734,Z2734⟩⟩,⟨⟨Z512,Z4043,(R (R Z7752 u44 44) u108 108),Z512⟩,⟨Z1358,Z4997,Z1358,Z1358⟩,⟨Z2067,Z6218,Z2067,Z2067⟩,⟨Z2989,Z7097,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z7339,(R u1 Z41 1)⟩,⟨(R Z905 u20 20),Z4386,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5292 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2321 109),Z6610,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,Z7558,(R u65 Z227 65)⟩,⟨Z1098,Z4703,Z1098,Z1098⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6823,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3830,(R Z7677 u64 64),(R u16 Z371 16)⟩,⟨Z1229,Z4854,Z1229,Z1229⟩,⟨Z1965,(R (R Z6002 u44 44) u108 108),Z1965,Z1965⟩,⟨Z2780,Z6973,Z2780,Z2780⟩⟩,⟨⟨Z558,(R Z4092 u103 103),(R (R Z7777 u44 44) u108 108),Z558⟩,⟨Z1402,(R Z5031 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3038 127),(R (R Z7138 u44 44) u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R (R (R Z7382 u44 44) u64 64) u108 108),(R u1 Z89 1)⟩,⟨(R Z957 u20 20),Z4493,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1620 16),Z5447,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2356 109),Z6666,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z277,Z3653,(R Z7604 u64 64),Z277⟩,⟨Z1131,(R Z4770 u79 79),Z1131,Z1131⟩,⟨Z1831,(R Z5682 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z6847 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3876,Z7707,(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z4892,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1985,Z6078,Z1985,Z1985⟩,⟨(R u56 Z2847 56),Z7003,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z579,(R Z4207 u79 79),Z7804,Z579⟩,⟨(R u60 Z1432 60),(R Z5220 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2171,Z6430,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7166 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3505,(R Z7511 u64 64),(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),Z4532,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5479,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6723,Z2435,Z2435⟩⟩,⟨⟨Z316,Z3713,Z7633,Z316⟩,⟨Z1154,Z4804,Z1154,Z1154⟩,⟨Z1867,Z5733,Z1867,Z1867⟩,⟨(R u113 Z2615 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4000,(R (R Z7734 u44 44) u108 108),(R u14 Z477 14)⟩,⟨Z1330,Z4957,Z1330,Z1330⟩,⟨(R u56 Z2033 56),Z6146,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2933 113),Z7054,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4227 u79 79),(R (R Z7828 u44 44) u108 108),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1476 29),(R Z5241 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2211 u44 44),Z6486,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3244 127),(R Z7237 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7291 u64 64),(R u65 Z28 65)⟩,⟨(R u16 Z797 16),Z4336,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1504 29),(R Z5271 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2300 45),(R Z6566 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3572,(R (R Z7546 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z1041 84),(R Z4627 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1759,(R Z5561 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6794,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3763,Z7663,Z359⟩,⟨Z1200,Z4831,Z1200,Z1200⟩,⟨Z1948,Z5935,Z1948,Z1948⟩,⟨(R u56 Z2747 56),Z6946,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z524,(R Z4056 u79 79),Z7760,Z524⟩,⟨Z1368,Z5005,Z1368,Z1368⟩,⟨(R (R Z2077 u103 103) u120 120),Z6246,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2993 u124 124),Z7110,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R (R Z7346 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z920 84),Z4403,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),(R Z5301 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6622,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z244,Z3619,Z7568,Z244⟩,⟨Z1108,Z4737,Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z5623,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6829,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3855,(R Z7686 u64 64),Z383⟩,⟨Z1235,Z4862,Z1235,Z1235⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R Z2784 u120 120),Z6977,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z562,Z4102,(R (R (R Z7781 u44 44) u64 64) u108 108),Z562⟩,⟨Z1409,Z5042,Z1409,Z1409⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨(R Z3049 u124 124),Z7148,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7490,(R u1 Z100 1)⟩,⟨(R u84 Z967 84),Z4513,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1643,Z5455,Z1643,Z1643⟩,⟨(R u109 Z2361 109),Z6675,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z289,Z3677,Z7609,Z289⟩,⟨Z1139,(R Z4774 u79 79),Z1139,Z1139⟩,⟨Z1845,Z5708,Z1845,Z1845⟩,⟨(R u49 Z2587 49),Z6851,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7711 u64 64),(R u65 Z441 65)⟩,⟨Z1307,(R Z4924 u79 79),Z1307,Z1307⟩,⟨Z1994,Z6094,Z1994,Z1994⟩,⟨(R u56 Z2856 56),(R (R Z7009 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z599,(R Z4211 u79 79),(R Z7811 u64 64),Z599⟩,⟨(R u84 Z1444 84),(R Z5225 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2183 u108 108),(R Z6446 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3181 u64 64),Z7204,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z154,Z3531,Z7516,Z154⟩,⟨(R u84 Z1024 84),Z4536,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5492,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,Z6737,Z2475,Z2475⟩⟩,⟨⟨Z322,Z3719,Z7638,Z322⟩,⟨Z1165,Z4808,Z1165,Z1165⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6869,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z489,Z4012,(R Z7740 u64 64),Z489⟩,⟨Z1341,Z4964,Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z6158,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2946,Z7066,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4234 u79 79),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5248 u79 79),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2215,Z6502,Z2215,Z2215⟩,⟨(R u127 Z3255 127),Z7243,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3263 u125 125) 127),Z7254,(R u1 Z8 1)⟩,⟨(R u16 Z783 16),(R Z4248 u79 79),(R Z7847 u64 64),(R u16 Z783 16)⟩,⟨(R u93 Z1489 93),(R Z5256 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2233,Z6526,Z2233,Z2233⟩⟩,⟨⟨(R Z166 u20 20),Z3540,(R (R Z7524 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z1030 84),Z4556,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1727,Z5516,Z1727,Z1727⟩,⟨(R (R Z2486 u80 80) u108 108),Z6752,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3735,Z7644,(R (R Z348 u79 79) u103 103)⟩,⟨Z1174,Z4816,Z1174,Z1174⟩,⟨(R u109 Z1917 109),Z5809,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z505,(R Z4020 u103 103),Z7745,Z505⟩,⟨Z1349,Z4977,Z1349,Z1349⟩,⟨Z2043,Z6190,Z2043,Z2043⟩,⟨(R u60 Z2959 60),Z7086,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,(R (R Z7313 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5279 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6586,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3589,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u84 Z186 84)⟩,⟨(R u93 Z1077 93),Z4656,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3773,(R (R Z7668 u44 44) u108 108),(R u16 Z364 16)⟩,⟨(R u56 Z1211 56),Z4842,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1954,Z5966,Z1954,Z1954⟩,⟨Z2759,(R (R Z6952 u44 44) u108 108),Z2759,Z2759⟩⟩,⟨⟨Z531,Z4074,Z7770,Z531⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨Z2083,(R (R Z6266 u44 44) u108 108),Z2083,Z2083⟩,⟨(R Z2998 u124 124),(R (R Z7121 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R (R Z7370 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z926,Z4450,Z926,Z926⟩,⟨(R u93 Z1580 93),Z5425,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6638 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3639,(R Z7587 u64 64),(R u14 Z262 14)⟩,⟨Z1117,Z4742,Z1117,Z1117⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R Z6838 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z3863,Z7693,Z395⟩,⟨(R Z1251 u120 120),Z4871,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1974,Z6054,Z1974,Z1974⟩,⟨(R u127 Z2828 127),Z6986,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z567,(R Z4194 u79 79),(R (R Z7797 u44 44) u108 108),Z567⟩,⟨Z1414,(R Z5211 u79 79),Z1414,Z1414⟩,⟨(R Z2157 u44 44),Z6402,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7153 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,Z7501,(R u65 Z116 65)⟩,⟨(R u84 Z972 84),Z4520,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1654,Z5462,Z1654,Z1654⟩,⟨(R u45 Z2386 45),Z6694,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3684,(R (R Z7614 u44 44) u108 108),(R Z297 u78 78)⟩,⟨Z1144,(R Z4779 u79 79),Z1144,Z1144⟩,⟨Z1854,Z5715,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6858,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z460 14),(R Z3984 u79 79),(R (R Z7716 u44 44) u108 108),(R u14 Z460 14)⟩,⟨Z1316,(R (R Z4929 u79 79) u103 103),Z1316,Z1316⟩,⟨Z2000,Z6118,Z2000,Z2000⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7020 u44 44) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4218 u79 79),(R (R Z7820 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1453 84),(R Z5230 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2188 u108 108),Z6462,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3205 u125 125),(R Z7214 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,Z7269,(R u65 Z21 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4320,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1494 93),(R Z5261 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2238 u108 108),(R (R Z6542 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z174,Z3547,Z7529,Z174⟩,⟨(R u84 Z1034 84),(R Z4590 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R (R Z6757 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3741,Z7652,(R (R Z352 u79 79) u103 103)⟩,⟨Z1190,Z4820,Z1190,Z1190⟩,⟨Z1936,Z5845,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z6890,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z509,Z4031,(R (R Z7749 u44 44) u108 108),Z509⟩,⟨Z1355,Z4986,Z1355,Z1355⟩,⟨(R u56 Z2049 56),(R (R Z6206 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2978,Z7091,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z7325 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z900,Z4379,Z900,Z900⟩,⟨(R u93 Z1530 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),(R (R Z6602 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3595,Z7555,(R Z218 u13 13)⟩,⟨Z1091,Z4687,Z1091,Z1091⟩,⟨Z1788,(R Z5600 u103 103),Z1788,Z1788⟩,⟨Z2522,Z6820,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z368 16),Z3826,(R (R (R Z7672 u44 44) u64 64) u108 108),(R u16 Z368 16)⟩,⟨(R u56 Z1221 56),(R Z4851 u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,⟨Z2777,Z6968,Z2777,Z2777⟩⟩,⟨⟨Z547,Z4082,Z7774,Z547⟩,⟨Z1385,Z5022,Z1385,Z1385⟩,⟨(R u109 Z2110 109),Z6286,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),Z7132,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R (R Z7378 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z936,Z4463,Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5436,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2337 45),Z6654,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3645,(R Z7596 u64 64),(R u14 Z267 14)⟩,⟨Z1121,Z4746,Z1121,Z1121⟩,⟨Z1825,Z5661,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z402,Z3873,Z7699,Z402⟩,⟨(R u93 Z1281 93),(R Z4881 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1982,Z6070,Z1982,Z1982⟩,⟨(R u56 Z2843 56),Z6995,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z573,(R Z4200 u79 79),(R (R Z7801 u44 44) u108 108),Z573⟩,⟨(R u60 Z1423 60),(R Z5215 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2161,Z6418,Z2161,Z2161⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7159,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7508,(R u65 Z126 65)⟩,⟨(R u84 Z1017 84),Z4527,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1658 u80 80),Z5474,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2409 109),(R Z6710 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z308,Z3707,Z7623,Z308⟩,⟨Z1148,Z4801,Z1148,Z1148⟩,⟨Z1863,Z5723,Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R Z6862 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3994,(R Z7726 u64 64),(R u14 Z472 14)⟩,⟨Z1327,(R Z4935 u79 79),Z1327,Z1327⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z7030 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4223 u79 79) u103 103),(R (R Z7824 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5238 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2205,Z6474,Z2205,Z2205⟩,⟨(R Z3209 u125 125),Z7232,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7275 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4328,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1501 29),(R Z5268 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z6554,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z178,Z3568,Z7534,Z178⟩,⟨(R u84 Z1038 84),Z4603,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1753,Z5546,Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z356,Z3760,(R (R Z7660 u44 44) u108 108),Z356⟩,⟨Z1197,Z4828,Z1197,Z1197⟩,⟨Z1945,Z5903,Z1945,Z1945⟩,⟨(R u56 Z2738 56),(R Z6900 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z518,Z4044,(R (R (R Z7753 u44 44) u64 64) u108 108),Z518⟩,⟨Z1359,Z5002,Z1359,Z1359⟩,⟨Z2069,Z6222,Z2069,Z2069⟩,⟨Z2990,Z7099,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z7341,(R u1 Z42 1)⟩,⟨(R Z906 u20 20),Z4388,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1552 u78 78),(R Z5293 u79 79),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2322 109),Z6611,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z7560 u64 64),(R u65 Z232 65)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨Z1800,Z5608,Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z6824,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z372,Z3831,Z7678,Z372⟩,⟨Z1230,Z4857,Z1230,Z1230⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨(R Z2781 u120 120),Z6974,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z559 u79 79),Z4094,(R (R Z7778 u44 44) u108 108),(R Z559 u79 79)⟩,⟨Z1406,(R Z5034 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3042 127),(R Z7144 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,Z7384,(R u1 Z90 1)⟩,⟨(R Z958 u20 20),Z4494,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1623 16),Z5449,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2357 109),Z6667,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z283,Z3671,(R (R Z7605 u44 44) u108 108),Z283⟩,⟨Z1134,(R Z4771 u79 79),Z1134,Z1134⟩,⟨Z1834,Z5688,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6848,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3877,Z7708,Z406⟩,⟨(R u93 Z1293 93),Z4896,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,Z6082,Z1987,Z1987⟩,⟨(R u56 Z2850 56),Z7004,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4208 u79 79),Z7805,(R u16 Z582 16)⟩,⟨Z1440,(R Z5222 u79 79),Z1440,Z1440⟩,⟨Z2179,Z6434,Z2179,Z2179⟩,⟨Z3158,Z7180,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,Z7512,(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z4533,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2450 16),(R (R Z6724 u44 44) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z319,Z3715,Z7635,Z319⟩,⟨Z1155,(R Z4805 u103 103),Z1155,Z1155⟩,⟨(R Z1868 u108 108),Z5736,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2616 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4006,Z7735,(R u14 Z478 14)⟩,⟨Z1332,(R Z4958 u103 103),Z1332,Z1332⟩,⟨Z2034,Z6150,Z2034,Z2034⟩,⟨(R u113 Z2934 113),Z7058,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4231 u79 79),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u16 Z729 16)⟩,⟨(R u29 Z1477 29),(R Z5242 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2212 u44 44),(R Z6490 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3245 127),Z7240,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3327,Z7307,(R u65 Z29 65)⟩,⟨(R u16 Z802 16),(R Z4338 u103 103),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1505 29),(R Z5272 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),Z6570,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z182,Z3574,(R (R Z7547 u44 44) u108 108),Z182⟩,⟨Z1042,(R Z4630 u103 103),Z1042,Z1042⟩,⟨Z1760,(R Z5564 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3764,Z7664,Z360⟩,⟨Z1201,Z4833,Z1201,Z1201⟩,⟨Z1949,Z5939,Z1949,Z1949⟩,⟨(R u56 Z2748 56),Z6947,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z525,Z4062,(R Z7762 u64 64),Z525⟩,⟨Z1369,Z5007,Z1369,Z1369⟩,⟨(R (R Z2079 u103 103) u120 120),Z6250,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2994 u124 124),(R (R Z7111 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7351,(R u65 Z63 65)⟩,⟨(R u84 Z921 84),Z4404,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),(R Z5305 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R Z6626 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z247,Z3620,Z7570,Z247⟩,⟨Z1110,Z4738,Z1110,Z1110⟩,⟨(R Z1814 u103 103),(R Z5627 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z386,Z3858,Z7689,Z386⟩,⟨(R u84 Z1238 84),Z4863,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1970,Z6034,Z1970,Z1970⟩,⟨(R Z2786 u120 120),Z6979,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z563 u79 79),Z4103,(R Z7786 u64 64),(R Z563 u79 79)⟩,⟨Z1410,Z5045,Z1410,Z1410⟩,⟨Z2144,Z6382,Z2144,Z2144⟩,⟨(R u60 Z3054 60),Z7149,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R (R Z7494 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z4514,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1645,(R Z5456 u103 103),Z1645,Z1645⟩,⟨(R u109 Z2363 109),Z6678,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z292,Z3679,Z7610,Z292⟩,⟨Z1140,(R Z4775 u79 79),Z1140,Z1140⟩,⟨Z1847,(R Z5709 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6853,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3974,(R (R Z7712 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1309,(R Z4925 u79 79),Z1309,Z1309⟩,⟨Z1995,(R Z6098 u64 64),Z1995,Z1995⟩,⟨(R u56 Z2859 56),Z7011,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z605,(R Z4212 u79 79),(R Z7814 u64 64),Z605⟩,⟨Z1445,(R Z5226 u79 79),Z1445,Z1445⟩,⟨(R Z2184 u108 108),Z6450,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3182 u64 64),Z7206,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3533,Z7517,(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),Z4546,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u108 108),(R (R Z6741 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z323,Z3721,Z7639,Z323⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R Z5762 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6871,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z495,Z4013,(R (R Z7741 u44 44) u108 108),Z495⟩,⟨Z1342,Z4968,Z1342,Z1342⟩,⟨Z2039,Z6170,Z2039,Z2039⟩,⟨(R u60 Z2947 60),Z7082,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4235 u79 79),Z7833,(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1484 93),(R Z5249 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,(R (R Z6506 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7245,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3293 127),Z7257,(R u1 Z18 1)⟩,⟨(R u16 Z785 16),Z4314,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1490 93),(R Z5258 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,(R Z6530 u64 64),Z2235,Z2235⟩⟩,⟨⟨(R Z167 u20 20),Z3542,Z7525,(R Z167 u20 20)⟩,⟨(R u84 Z1031 84),(R Z4560 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1734,(R Z5524 u103 103),Z1734,Z1734⟩,⟨(R (R Z2487 u80 80) u108 108),Z6754,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z349 u103 103),Z3737,(R (R Z7645 u44 44) u108 108),(R Z349 u103 103)⟩,⟨Z1184,Z4817,Z1184,Z1184⟩,⟨(R Z1920 u103 103),(R Z5821 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6880 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4024,Z7746,(R Z506 u78 78)⟩,⟨Z1350,Z4980,Z1350,Z1350⟩,⟨(R u56 Z2044 56),Z6194,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2961 60),(R (R Z7088 u44 44) u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z35,Z3337,Z7314,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4362,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5280 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2313 109),Z6590,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3591,Z7552,(R u84 Z187 84)⟩,⟨(R u93 Z1082 93),Z4667,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5593,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6817 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z365,Z3774,(R (R Z7669 u44 44) u108 108),Z365⟩,⟨Z1215,Z4844,Z1215,Z1215⟩,⟨Z1956,Z5974,Z1956,Z1956⟩,⟨Z2768,Z6956,Z2768,Z2768⟩⟩,⟨⟨Z541,Z4076,Z7771,Z541⟩,⟨Z1382,Z5016,Z1382,Z1382⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R Z7127 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z7375,(R u65 Z68 65)⟩,⟨Z927,Z4451,Z927,Z927⟩,⟨(R u93 Z1581 93),Z5426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),(R (R Z6639 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z263,Z3641,Z7589,Z263⟩,⟨Z1118,(R Z4743 u103 103),Z1118,Z1118⟩,⟨Z1821,Z5654,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6839,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3864,(R Z7696 u64 64),Z398⟩,⟨Z1254,Z4874,Z1254,Z1254⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨(R u127 Z2831 127),Z6987,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z568,(R Z4195 u79 79),(R (R Z7798 u44 44) u108 108),Z568⟩,⟨Z1416,(R Z5212 u79 79),Z1416,Z1416⟩,⟨(R Z2158 u44 44),Z6406,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7154 u44 44) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7503,(R u65 Z117 65)⟩,⟨Z979,(R Z4522 u103 103),Z979,Z979⟩,⟨(R Z1655 u80 80),Z5464,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2393 45),(R Z6698 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3686,(R (R Z7615 u44 44) u108 108),(R Z298 u78 78)⟩,⟨Z1145,(R Z4782 u79 79),Z1145,Z1145⟩,⟨Z1856,(R Z5717 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6859,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3990,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u14 Z465 14)⟩,⟨Z1321,(R Z4930 u79 79),Z1321,Z1321⟩,⟨Z2001,Z6122,Z2001,Z2001⟩,⟨(R (R u56 Z2866 56) u64 64),Z7022,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4219 u79 79),(R (R Z7821 u44 44) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1456 84),(R Z5233 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2189,(R (R Z6466 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3206 u125 125),Z7224,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3316 u120 120) u124 124),(R (R Z7272 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z790 14) 16),Z4322,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1496 93),(R Z5262 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2239 u108 108),(R (R Z6543 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3563,(R Z7530 u64 64),(R u84 Z175 84)⟩,⟨(R u84 Z1035 84),(R Z4591 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1749,(R Z5534 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6759,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z353,Z3756,(R (R Z7653 u44 44) u108 108),Z353⟩,⟨Z1193,Z4821,Z1193,Z1193⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R u113 Z2726 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4032,(R (R Z7750 u44 44) u108 108),(R Z510 u78 78)⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨(R u56 Z2050 56),Z6210,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2979,Z7093,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z7332,(R u1 Z39 1)⟩,⟨Z901,Z4382,Z901,Z901⟩,⟨(R u93 Z1531 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),(R (R Z6603 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R Z7556 u64 64),(R u65 Z221 65)⟩,⟨Z1095,Z4701,Z1095,Z1095⟩,⟨Z1789,Z5601,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6821,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z369,Z3827,Z7673,Z369⟩,⟨(R Z1222 u20 20),Z4852,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨Z2778,(R Z6970 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z548,Z4084,(R Z7775 u64 64),Z548⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3025 u63 63),(R Z7136 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z87,Z3456,(R (R Z7379 u44 44) u108 108),Z87⟩,⟨Z953,Z4470,Z953,Z953⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5438,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6658,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z270,Z3649,Z7597,Z270⟩,⟨Z1125,Z4749,Z1125,Z1125⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6843,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3874,(R Z7704 u64 64),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),Z4887,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z6071,Z1983,Z1983⟩,⟨(R u56 Z2844 56),Z7001,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4202 u79 79),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u16 Z576 16)⟩,⟨(R u60 Z1426 60),(R Z5216 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2162 u44 44),(R (R Z6422 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7162 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,Z7509,(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),Z4530,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6719,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z309,Z3708,Z7624,Z309⟩,⟨Z1149,Z4802,Z1149,Z1149⟩,⟨(R Z1865 u108 108),(R Z5727 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2613 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3996,(R Z7729 u64 64),Z475⟩,⟨Z1328,Z4955,Z1328,Z1328⟩,⟨Z2031,Z6138,Z2031,Z2031⟩,⟨(R u113 Z2927 113),(R Z7035 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4224 u79 79) u103 103),(R (R Z7825 u44 44) u108 108),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1473 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2209,Z6478,Z2209,Z2209⟩,⟨(R u127 Z3242 127),Z7233,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,Z7284,(R u65 Z26 65)⟩,⟨(R u16 Z794 16),Z4332,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1502 29),(R (R Z5269 u79 79) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),Z6558,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3569,(R Z7538 u64 64),(R u84 Z179 84)⟩,⟨(R u84 Z1039 84),Z4614,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1755,Z5554,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6774,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z357,Z3761,Z7661,Z357⟩,⟨Z1198,Z4829,Z1198,Z1198⟩,⟨Z1946,Z5907,Z1946,Z1946⟩,⟨(R u56 Z2745 56),Z6914,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z519,(R Z4054 u79 79),Z7754,Z519⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨Z2071,Z6238,Z2071,Z2071⟩,⟨Z2991,(R (R Z7100 u44 44) u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3368,(R Z7342 u64 64),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),(R Z4390 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,(R Z5296 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6614,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z7565 u64 64),(R u65 Z233 65)⟩,⟨Z1101,(R Z4734 u79 79),Z1101,Z1101⟩,⟨Z1811,Z5612,Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6826,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3835,Z7679,(R u16 Z373 16)⟩,⟨(R u84 Z1232 84),Z4859,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1967,Z6010,Z1967,Z1967⟩,⟨(R Z2782 u120 120),(R (R Z6975 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4098,(R (R Z7779 u44 44) u108 108),(R Z560 u79 79)⟩,⟨Z1407,Z5037,Z1407,Z1407⟩,⟨(R u109 Z2128 109),Z6366,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3043 127),(R (R Z7145 u44 44) u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R Z7391 u64 64),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),Z4495,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1628 u64 64),Z5452,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2358 109),(R Z6670 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z285,Z3672,Z7607,Z285⟩,⟨Z1137,(R Z4772 u79 79),Z1137,Z1137⟩,⟨Z1837,Z5693,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7709,(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),(R Z4922 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1989,Z6086,Z1989,Z1989⟩,⟨(R u56 Z2852 56),Z7006,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z593,(R Z4209 u79 79),Z7808,Z593⟩,⟨(R u84 Z1441 84),(R Z5223 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2180,Z6438,Z2180,Z2180⟩,⟨(R Z3179 u64 64),(R (R Z7181 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3527,Z7513,Z139⟩,⟨(R u84 Z1022 84),Z4534,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6725,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z320,Z3716,(R (R Z7636 u44 44) u108 108),Z320⟩,⟨Z1158,Z4806,Z1158,Z1158⟩,⟨(R Z1869 u108 108),Z5738,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,Z4007,Z7736,Z483⟩,⟨Z1333,Z4960,Z1333,Z1333⟩,⟨Z2035,Z6154,Z2035,Z2035⟩,⟨(R u113 Z2939 113),Z7060,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4232 u79 79),(R (R Z7830 u44 44) u108 108),(R u16 Z732 16)⟩,⟨(R u29 Z1479 29),(R Z5245 u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2213 u44 44),Z6494,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3246 127),(R (R Z7241 u44 44) u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,Z7308,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5275 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2303 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3575,(R (R Z7548 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u29 Z1044 29),(R Z4631 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5567,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z6805 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3765,Z7665,(R u16 Z361 16)⟩,⟨Z1203,Z4836,Z1203,Z1203⟩,⟨Z1950,Z5954,Z1950,Z1950⟩,⟨(R u56 Z2749 56),Z6948,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z528,Z4064,(R Z7765 u64 64),Z528⟩,⟨Z1370,Z5010,Z1370,Z1370⟩,⟨(R (R Z2080 u103 103) u120 120),Z6254,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2995 u124 124),Z7115,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R (R Z7355 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z922 84),Z4426,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),Z5420,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),(R (R Z6630 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3632,(R (R Z7571 u44 44) u108 108),(R u14 Z255 14)⟩,⟨Z1111,Z4739,Z1111,Z1111⟩,⟨Z1815,Z5633,Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z389,Z3859,(R (R Z7690 u44 44) u108 108),Z389⟩,⟨(R u84 Z1239 84),Z4866,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1971,Z6038,Z1971,Z1971⟩,⟨Z2787,(R Z6981 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z564 u79 79),Z4104,(R Z7790 u64 64),(R Z564 u79 79)⟩,⟨Z1411,Z5049,Z1411,Z1411⟩,⟨Z2145,Z6386,Z2145,Z2145⟩,⟨(R u60 Z3056 60),Z7150,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3471,Z7495,(R u1 Z102 1)⟩,⟨(R u84 Z969 84),Z4515,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1647,Z5457,Z1647,Z1647⟩,⟨Z2382,Z6682,Z2382,Z2382⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z7611 u64 64),(R Z294 u78 78)⟩,⟨Z1141,(R (R Z4776 u79 79) u103 103),Z1141,Z1141⟩,⟨Z1848,Z5710,Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R Z6855 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3976,(R (R Z7713 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1310,(R Z4926 u79 79),Z1310,Z1310⟩,⟨Z1996,Z6102,Z1996,Z1996⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7016 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4214 u79 79),(R Z7816 u64 64),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),(R (R Z5227 u79 79) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2185 u108 108),Z6451,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3183,(R (R Z7208 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z163,Z3534,Z7518,Z163⟩,⟨(R u84 Z1027 84),Z4547,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u108 108),Z6743,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z329,Z3722,Z7640,Z329⟩,⟨Z1169,Z4813,Z1169,Z1169⟩,⟨(R u45 Z1886 45),Z5781,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u84 Z2664 84),Z6872,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z499,Z4015,Z7742,Z499⟩,⟨Z1343,Z4969,Z1343,Z1343⟩,⟨(R u56 Z2040 56),Z6178,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u60 Z2949 60),Z7083,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4236 u79 79),Z7834,(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1485 93),(R Z5251 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2230,Z6514,Z2230,Z2230⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7248,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3294 127),(R (R Z7258 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u16 Z787 16),Z4316,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1491 93),(R Z5259 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2236 u108 108),Z6534,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z172,Z3543,Z7527,Z172⟩,⟨(R u84 Z1032 84),Z4564,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6755,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3738,Z7649,(R (R Z350 u79 79) u103 103)⟩,⟨Z1186,(R Z4818 u103 103),Z1186,Z1186⟩,⟨Z1924,(R Z5823 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R Z6882 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4028,(R Z7747 u64 64),(R Z507 u78 78)⟩,⟨Z1353,Z4981,Z1353,Z1353⟩,⟨(R u56 Z2046 56),Z6198,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2962 60),Z7089,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,(R Z7319 u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4364,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5283 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6594,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3593,Z7553,Z189⟩,⟨(R u93 Z1083 93),Z4675,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1771,Z5598,Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z6818,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z366,Z3813,(R (R Z7670 u44 44) u108 108),Z366⟩,⟨(R u56 Z1216 56),Z4849,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1957,Z5982,Z1957,Z1957⟩,⟨Z2769,(R Z6958 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z542,Z4078,Z7772,Z542⟩,⟨Z1383,Z5019,Z1383,Z1383⟩,⟨(R u45 Z2089 45),Z6278,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3002 60),Z7129,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R Z7376 u64 64),(R u65 Z69 65)⟩,⟨Z928,Z4452,Z928,Z928⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5432,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2335 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3642,(R (R Z7590 u44 44) u108 108),(R u14 Z264 14)⟩,⟨Z1119,Z4744,Z1119,Z1119⟩,⟨Z1822,(R Z5655 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6840,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3866,Z7697,(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),(R Z4876 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6062,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),Z6993,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4196 u79 79),(R (R Z7799 u44 44) u108 108),(R u16 Z570 16)⟩,⟨(R u60 Z1417 60),(R Z5213 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2159 u44 44),Z6410,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7155 u44 44) u108 108),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R (R Z7505 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z980,(R Z4523 u103 103),Z980,Z980⟩,⟨(R Z1656 u80 80),Z5466,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2395 45),Z6702,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3688,(R (R Z7616 u44 44) u108 108),(R Z299 u78 78)⟩,⟨Z1146,Z4799,Z1146,Z1146⟩,⟨Z1857,Z5718,Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z6860,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3991,Z7718,(R u14 Z466 14)⟩,⟨Z1322,(R Z4931 u79 79),Z1322,Z1322⟩,⟨Z2002,Z6126,Z2002,Z2002⟩,⟨(R u49 Z2895 49),(R Z7026 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4220 u79 79),(R (R (R Z7822 u44 44) u64 64) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1462 u124 124),(R Z5236 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2203,(R (R Z6467 u44 44) u108 108),Z2203,Z2203⟩,⟨(R Z3207 u125 125),Z7227,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R Z7273 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4324,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5263 u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2240 u108 108),Z6546,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z176,Z3564,(R (R Z7532 u44 44) u108 108),Z176⟩,⟨(R u84 Z1036 84),(R Z4592 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1751,Z5537,Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z6761,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z354,Z3758,Z7655,Z354⟩,⟨Z1195,Z4824,Z1195,Z1195⟩,⟨Z1940,Z5883,Z1940,Z1940⟩,⟨(R Z2731 u125 125),Z6896,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z511 u78 78),Z4042,(R (R Z7751 u44 44) u108 108),(R Z511 u78 78)⟩,⟨Z1357,Z4992,Z1357,Z1357⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨Z2982,(R Z7094 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R (R Z7336 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z904 u20 20),Z4384,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z6606,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7557,(R u65 Z226 65)⟩,⟨Z1096,Z4702,Z1096,Z1096⟩,⟨Z1791,Z5603,Z1791,Z1791⟩,⟨(R u49 Z2526 49),(R (R Z6822 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3829,Z7674,(R u16 Z370 16)⟩,⟨(R u84 Z1228 84),Z4853,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1964,Z5998,Z1964,Z1964⟩,⟨Z2779,Z6971,Z2779,Z2779⟩⟩,⟨⟨Z554,Z4088,(R (R Z7776 u44 44) u108 108),Z554⟩,⟨Z1400,Z5027,Z1400,Z1400⟩,⟨(R u109 Z2116 109),Z6354,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3037 127),Z7137,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R (R Z7381 u44 44) u108 108),Z88⟩,⟨Z954,Z4471,Z954,Z954⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6662,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z276,Z3651,(R (R Z7598 u44 44) u108 108),Z276⟩,⟨Z1128,(R Z4769 u79 79),Z1128,Z1128⟩,⟨Z1830,Z5675,Z1830,Z1830⟩,⟨Z2575,Z6845,Z2575,Z2575⟩⟩,⟨⟨(R Z404 u80 80),Z3875,(R (R Z7705 u44 44) u108 108),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),Z4889,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,(R (R Z6074 u44 44) u108 108),Z1984,Z1984⟩,⟨(R u56 Z2846 56),(R (R Z7002 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4203 u79 79),Z7803,(R u16 Z577 16)⟩,⟨(R u60 Z1429 60),(R Z5217 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2170,Z6426,Z2170,Z2170⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7163,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,Z7510,(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z4531,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6720,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z310,Z3710,(R Z7626 u64 64),Z310⟩,⟨Z1153,Z4803,Z1153,Z1153⟩,⟨(R Z1866 u108 108),(R Z5730 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2614 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3998,Z7733,(R u14 Z476 14)⟩,⟨Z1329,Z4956,Z1329,Z1329⟩,⟨Z2032,(R (R Z6142 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7039,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4226 u79 79),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u29 Z1474 29),(R Z5240 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2210 u44 44),Z6482,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3243 127),Z7235,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,Z7290,(R u65 Z27 65)⟩,⟨(R u16 Z795 16),Z4334,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5270 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2299 45),Z6562,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z180,Z3570,(R (R Z7539 u44 44) u108 108),Z180⟩,⟨(R u84 Z1040 84),Z4616,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1756,(R Z5560 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6778 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3762,Z7662,(R u16 Z358 16)⟩,⟨Z1199,(R Z4830 u103 103),Z1199,Z1199⟩,⟨Z1947,Z5915,Z1947,Z1947⟩,⟨(R u56 Z2746 56),(R (R Z6925 u44 44) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z522,(R Z4055 u79 79),(R Z7758 u64 64),Z522⟩,⟨Z1364,(R Z5004 u103 103),Z1364,Z1364⟩,⟨Z2074,Z6242,Z2074,Z2074⟩,⟨Z2992,Z7103,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3370,Z7345,(R u1 Z45 1)⟩,⟨Z908,(R Z4392 u103 103),Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5298 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6618,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,Z7567,(R u65 Z239 65)⟩,⟨Z1107,Z4736,Z1107,Z1107⟩,⟨(R Z1812 u103 103),Z5620,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6828 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z3854,(R Z7681 u64 64),Z380⟩,⟨(R u84 Z1233 84),(R Z4860 u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨(R Z2783 u120 120),Z6976,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),Z4100,(R (R Z7780 u44 44) u108 108),(R Z561 u79 79)⟩,⟨Z1408,Z5040,Z1408,Z1408⟩,⟨Z2133,(R (R Z6374 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u127 Z3044 127),Z7147,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z7489,(R u1 Z92 1)⟩,⟨(R Z960 u20 20),Z4496,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1639,Z5454,Z1639,Z1639⟩,⟨(R u109 Z2360 109),Z6674,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z286,Z3675,Z7608,Z286⟩,⟨Z1138,(R Z4773 u79 79),Z1138,Z1138⟩,⟨(R Z1839 u44 44),Z5700,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2586 49),Z6850,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7710,(R u65 Z440 65)⟩,⟨Z1304,(R Z4923 u79 79),Z1304,Z1304⟩,⟨Z1990,Z6090,Z1990,Z1990⟩,⟨(R u56 Z2853 56),(R Z7008 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z594,(R Z4210 u79 79),Z7809,Z594⟩,⟨Z1442,(R Z5224 u79 79),Z1442,Z1442⟩,⟨Z2182,Z6442,Z2182,Z2182⟩,⟨(R Z3180 u64 64),Z7183,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3528,(R (R Z7515 u44 44) u108 108),Z141⟩,⟨(R u84 Z1023 84),Z4535,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,Z6726,Z2469,Z2469⟩⟩,⟨⟨Z321,Z3718,Z7637,Z321⟩,⟨Z1160,Z4807,Z1160,Z1160⟩,⟨(R Z1870 u108 108),Z5741,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z488,Z4008,Z7738,Z488⟩,⟨Z1337,Z4961,Z1337,Z1337⟩,⟨(R u56 Z2036 56),Z6155,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2942 u125 125),(R (R Z7061 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4233 u79 79),(R (R (R Z7831 u44 44) u64 64) u108 108),(R Z750 u13 13)⟩,⟨(R u29 Z1481 29),(R Z5247 u79 79),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2214 u44 44),Z6498,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),Z7242,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,Z7309,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z6578,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3578,(R (R Z7549 u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u93 Z1070 93),(R Z4632 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5570,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3767,(R Z7666 u64 64),(R u16 Z362 16)⟩,⟨(R u56 Z1205 56),Z4838,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1951,Z5958,Z1951,Z1951⟩,⟨(R u56 Z2750 56),Z6949,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z529,Z4066,(R Z7767 u64 64),Z529⟩,⟨Z1374,Z5012,Z1374,Z1374⟩,⟨(R (R Z2081 u103 103) u120 120),Z6258,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2996 u124 124),(R Z7117 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R (R Z7363 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z923 84),Z4432,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1565 29),Z5422,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),(R (R Z6631 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3633,Z7576,(R u14 Z256 14)⟩,⟨Z1114,Z4740,Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z5636,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3860,Z7691,Z391⟩,⟨Z1241,(R Z4868 u103 103),Z1241,Z1241⟩,⟨Z1972,Z6046,Z1972,Z1972⟩,⟨(R u56 Z2790 56),Z6982,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z565,Z4114,(R Z7793 u64 64),Z565⟩,⟨Z1412,(R Z5209 u79 79),Z1412,Z1412⟩,⟨Z2154,Z6390,Z2154,Z2154⟩,⟨(R u60 Z3061 60),(R Z7151 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z7496,(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z4516,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R u45 Z2383 45),(R Z6686 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3682,(R (R Z7612 u44 44) u108 108),(R Z295 u78 78)⟩,⟨Z1142,(R Z4777 u79 79),Z1142,Z1142⟩,⟨Z1850,Z5711,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,(R Z3982 u79 79),(R (R Z7714 u44 44) u108 108),Z455⟩,⟨Z1311,(R Z4927 u79 79),Z1311,Z1311⟩,⟨Z1998,Z6106,Z1998,Z1998⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7017 u44 44) u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4215 u79 79),(R (R Z7818 u44 44) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),(R Z5228 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2186 u108 108),Z6454,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3195,Z7209,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3536,(R Z7521 u64 64),(R Z164 u20 20)⟩,⟨(R u84 Z1028 84),Z4548,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R (R Z2484 u80 80) u108 108),Z6746,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z332,Z3724,Z7641,Z332⟩,⟨Z1170,Z4814,Z1170,Z1170⟩,⟨(R u109 Z1905 109),(R Z5791 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2670 84),Z6874,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z500,Z4016,Z7743,Z500⟩,⟨Z1347,(R Z4971 u103 103),Z1347,Z1347⟩,⟨Z2041,Z6182,Z2041,Z2041⟩,⟨(R u60 Z2950 60),Z7084,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4246 u79 79),(R Z7836 u64 64),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1486 93),(R Z5252 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z6518,Z2231,Z2231⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7249,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38553 ok38553)
