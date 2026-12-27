import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954852741401444376) (lf 57349) (lf 57349)) (node (lf 105014031999119) (lf 8264952078723155656732) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535120437257) (lf 1062934734143586324) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153052362330144976) (lf 9445705820233207054348) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 11678318638) (lf 11611234443) (lf 11611234443)) (node (lf 5973401683) (lf 1130533259848810532) (lf 5973401683) (lf 5973401683)) (node (lf 1711438234393477180) (lf 9445480645749396258838) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 26939175854089) (lf 11275468816) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 7896161322331974303790) (lf 64324987297813) (lf 64324987297813)) (node (lf 761885) (lf 1130522267685158992) (lf 761885) (lf 761885)) (node (lf 3326247) (lf 135255768875116) (lf 3326247) (lf 3326247))) (node (node (lf 5838725143) (lf 6641611576436974796824) (lf 5838725143) (lf 5838725143)) (node (lf 2056363) (lf 10403020812) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 7969822176946659196936) (lf 16443547813) (lf 16443547813)) (lf 3309929))) (node (node (node (lf 1597587) (lf 783715955963707422) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 810740302507048990) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 663567) (lf 936833944711200790) (lf 663567) (lf 663567)) (node (lf 7852564533) (lf 972855590743572494) (lf 7852564533) (lf 7852564533))) (node (node (lf 80396297311661228071944203) (lf 589859) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 116559507521608) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1044926383417786406) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 11140464678) (lf 17248821441) (lf 17248821441))) (node (node (lf 114358941237388) (lf 7084360451406527102992) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002839869819446395028) (lf 8265105214304626065460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345490649) (lf 1062977065811017832) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 9076626837863919976486) (lf 3391803) (lf 3391803))) (node (node (lf 31337759301653) (lf 7896071238244798824472) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 8707836055084459556872) (lf 16577847527) (lf 16577847527)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 11274879011) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 783713201413275678) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 12349300792) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 127553281785876) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810447) (lf 810742495758942252) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311441764505) (lf 127553751547952) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260681) (lf 16509747248) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 5829873772398985314328) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 1098997064119550000) (lf 3293509) (lf 3293509))) (node (node (lf 101715094462601) (lf 711654507863588892) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 1130493675953225742) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 666609713886167052) (lf 7449976939) (lf 7449976939)) (lf 734172510832263184))) (node (node (node (lf 188423) (lf 963864884028997667) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 1008893184392626206) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311307530437) (lf 16510050422) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443449529) (lf 8560262109091584475156) (lf 16443449529) (lf 16443449529))) (node (node (lf 96216999387275) (lf 85771570872336) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369129474381430828) (lf 8265105209906579554348) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1827027) (lf 1107986673805738040) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 118761215164496) (lf 3490077) (lf 3490077))) (node (node (lf 117110136316053) (lf 7895918115857467949080) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845361676440) (lf 1130517864806744072) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7047258181) (lf 114358336749576) (lf 7047258181) (lf 7047258181)) (node (lf 3391835) (lf 9445795923012080205892) (lf 3391835) (lf 3391835))) (node (node (lf 1269907) (lf 94568469331996) (lf 1269907) (lf 1269907)) (node (lf 125357547602052) (lf 698140415546802196) (lf 125357547602052) (lf 125357547602052)) (node (lf 909415) (lf 6125057699778824273932) (lf 909415) (lf 909415)) (lf 734172511369134104)))) (node (node (node (node (lf 1138821) (lf 810737553593761820) (lf 1138821) (lf 1138821)) (node (lf 999903581552459926) (lf 7896071240443822080028) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333810761) (lf 1130537656821645332) (lf 57730333810761) (lf 57730333810761)) (node (lf 140753462165712) (lf 91268994875406) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 92918464454789) (lf 1008905279020367907) (lf 92918464454789) (lf 92918464454789)) (node (lf 15771984011) (lf 864790095776448564) (lf 15771984011) (lf 15771984011)) (node (lf 65426915254295) (lf 1130537657895387172) (lf 65426915254295) (lf 65426915254295)) (node (lf 210015311806574) (lf 9076626829067826954262) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 44531361882121) (lf 7084324422609508073488) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 123160135106716) (lf 1130533262801600592) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178801) (lf 140753863966836) (lf 3178801) (lf 3178801))) (node (node (lf 118208171548823) (lf 7822203197156533583896) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 747682759690207244) (lf 4362575917) (lf 4362575917)) (node (lf 7449944167) (lf 8560172030501967134728) (lf 7449944167) (lf 7449944167)) (lf 3244397))) (node (node (node (lf 1409359877) (lf 107212987498526) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 954855490583167006) (lf 99517413531813) (lf 99517413531813)) (node (lf 909327) (lf 1130531059885998102) (lf 909327) (lf 909327)) (node (lf 16443662517) (lf 82473304375316) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624270987) (lf 116561319460936) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 14362673238) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348809) (lf 1071947981182058534) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 127554489745446) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 8264952072126085890064) (lf 1543675923) (lf 1543675923)) (node (lf 3825623063) (lf 1008911876090298432) (lf 3825623063) (lf 3825623063)) (node (lf 141302345474257) (lf 1099005862830047336) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 936849882931986480) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846103) (lf 963853888912949272) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575583) (lf 1071941932861472780) (lf 12953575583) (lf 12953575583)) (node (lf 197919140266084) (lf 9445705818034183798792) (lf 197919140266084) (lf 197919140266084)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1597608) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 8264925058224903012382) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430134419) (lf 13959913552) (lf 14430134419) (lf 14430134419)) (node (lf 16577896633) (lf 6125057704176870785044) (lf 16577896633) (lf 16577896633))) (node (node (lf 6346382602072256233604) (lf 6420151563962208682000) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328842320922066958) (lf 105564659515436) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101272277) (lf 130852286480432) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 118759604551736) (lf 3178765) (lf 3178765))) (node (node (lf 83418980840614172431630340) (lf 702645109585575960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 1130480481410842632) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 7969633025762309292040) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 9445615772429915291704) (lf 3293511) (lf 3293511))) (node (node (lf 119309428007049) (lf 8264852999531353325596) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922744) (lf 1130504671069667342) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943819) (lf 9445408582657800060940) (lf 16040943819) (lf 16040943819)) (lf 810737552788455440))) (node (node (node (lf 11208302727) (lf 810743601377476654) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 8265096195010743402526) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134704738771141) (lf 747687708499165220) (lf 134704738771141) (lf 134704738771141)) (node (lf 15638143161) (lf 10066722838) (lf 15638143161) (lf 15638143161))) (node (node (lf 96217938911371) (lf 6420178585559972954128) (lf 96217938911371) (lf 96217938911371)) (node (lf 942131) (lf 7896017207143898185774) (lf 942131) (lf 942131)) (node (lf 1728715) (lf 1130517868833275972) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 135253889826896) (lf 3440927) (lf 3440927))) (node (node (lf 117110136283269) (lf 864783497632940056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 1062934733338279944) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 135249057988616) (lf 7315693605) (lf 7315693605)) (node (lf 3408225) (lf 8707908152260916215888) (lf 3408225) (lf 3408225))) (node (node (lf 10478164998020038606868) (lf 6641611578635998052380) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1468229559387750406) (lf 738675560972320788) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16040911023) (lf 8707610877302113878028) (lf 16040911023) (lf 16040911023)) (lf 774708756306296856)))) (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 963856087936204828) (lf 319523) (lf 319523)) (node (lf 876619) (lf 738675561106538518) (lf 876619) (lf 876619)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 684626317392527492) (lf 12886237248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416811) (lf 963869287578779700) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311441748119) (lf 91262686642203) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105473) (lf 101166076067876) (lf 2105473) (lf 2105473))) (node (node (lf 10035389073414974177288) (lf 8264916043329066860560) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 12080185396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 1130537660848177232) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 9002758795676143108132) (lf 3375413) (lf 3375413))) (node (node (lf 711652314142883974) (lf 810731500642664472) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074909) (lf 828747552983023628) (lf 4094074909) (lf 4094074909)) (node (lf 7986864231) (lf 9445615746041636225032) (lf 7986864231) (lf 7986864231)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1008895937332641822) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 7084324430306089467934) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416017) (lf 1130538756467507222) (lf 5436416017) (lf 5436416017)) (node (lf 1103514964915290292) (lf 9002686729286012026900) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 24740957888523) (lf 14362001443) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433647) (lf 1008923975550238806) (lf 1433647) (lf 1433647)) (node (lf 53332287332377) (lf 1153012772662198299) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 140748629475366) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 7986421783) (lf 7896161332227578953792) (lf 7986421783) (lf 7986421783)) (node (lf 1153045214564942032) (lf 1130537662727225452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473729) (lf 972885277557686320) (lf 3473729) (lf 3473729))) (node (node (lf 48932092846089) (lf 7896161310237346398232) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222010417) (lf 1107970729880502284) (lf 35738222010417) (lf 35738222010417)) (node (lf 197919140249672) (lf 9445795890026731372552) (lf 197919140249672) (lf 197919140249672)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 123158389915744) (lf 1006706695) (lf 1006706695)) (node (lf 1035920284480454790) (lf 8264952079822667284510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 64327403610195) (lf 15570526312) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577798361) (lf 9076545763175022510100) (lf 16577798361) (lf 16577798361))) (node (node (lf 774704907278172292) (lf 83572547584016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 11543314476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008925627905638552) (lf 1130511270958104632) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195157) (lf 140749837434936) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626131) (lf 756691609017630744) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 738675560167014408) (lf 12953526453) (lf 12953526453)) (node (lf 1990891) (lf 7674512142180183867400) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 8707800059272789360708) (lf 3391829) (lf 3391829))) (node (node (lf 7969822186296669536392) (lf 11275567132) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1728707) (lf 1130522263255973902) (lf 1728707) (lf 1728707)) (node (lf 7315742765) (lf 101164465455116) (lf 7315742765) (lf 7315742765)) (lf 89619861930000))) (node (node (node (lf 1122313) (lf 107214061240366) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 864785697729937452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019664322756792) (lf 118757322850326) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 783705509597364358) (lf 86871082516496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1089970077883973778) (lf 7822284274044454305838) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1663131) (lf 1130531062973005892) (lf 1663131) (lf 1663131)) (node (lf 3195173) (lf 130856380121176) (lf 3195173) (lf 3195173))) (node (node (lf 7822230218758660702340) (lf 963862689435271192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 1130537656016338952) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 7969741112153366380552) (lf 15906709733) (lf 15906709733)) (node (lf 3162467) (lf 9445795934007196483672) (lf 3162467) (lf 3162467))) (node (node (lf 990878240020267148) (lf 7822203199355556839452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899512329) (lf 828747553519894548) (lf 4899512329) (lf 4899512329)) (node (lf 16040960209) (lf 7231952416195958210572) (lf 16040960209) (lf 16040960209)) (lf 810737553325326360)))) (node (node (node (node (lf 1204363) (lf 1008895937198424092) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 7896161312436369653788) (lf 1368227) (lf 1368227)) (node (lf 663627) (lf 85222217875478) (lf 663627) (lf 663627)) (node (lf 9224480056519836713138) (lf 130851414065166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 756688309946753156) (lf 963875884313002048) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59926672416805) (lf 954868685393788992) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798002144061571222) (lf 1130511269750145062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8657838145) (lf 127554355527716) (lf 8657838145) (lf 8657838145))) (node (node (lf 114908697059465) (lf 95667175669776) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585337444088905816) (lf 1130531064315183192) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3359031) (lf 9445615761434799013924) (lf 3359031) (lf 3359031))) (node (node (lf 963857191877664902) (lf 8264952076524132401176) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499741) (lf 936833944040112140) (lf 499741) (lf 499741)) (node (lf 843815) (lf 9002947931467330224136) (lf 843815) (lf 843815)) (lf 3277173))) (node (node (node (lf 4630814725) (lf 95668787241006) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 7895981169550786134046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15101206673) (lf 16845684774) (lf 15101206673) (lf 15101206673)) (node (lf 974951) (lf 101165002326036) (lf 974951) (lf 974951))) (node (node (lf 9887652990688889487364) (lf 963886881576763476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 7822203208151649861676) (lf 61026184060967) (lf 61026184060967)) (node (lf 12691760790363645214744) (lf 114359611818032) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 14496235568) (lf 3547567) (lf 3547567))) (node (node (lf 15944596496403) (lf 116557896908816) (lf 15944596496403) (lf 15944596496403)) (node (lf 1396146674166186006) (lf 14362001480) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 827427) (lf 76974940848136) (lf 827427) (lf 827427)) (node (lf 3178821) (lf 1153029265336860720) (lf 3178821) (lf 3178821))) (node (node (lf 10330573028832560971784) (lf 6346391615862070296604) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441222253865304120) (lf 1130485979371716622) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1908965) (lf 7231763265011608305676) (lf 1908965) (lf 1908965)) (lf 3506559))) (node (node (node (lf 1543626759) (lf 878307491996762156) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 8265006123018195828766) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327403610133) (lf 15973179502) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248985305) (lf 9076626827968315326484) (lf 17248985305) (lf 17248985305))) (node (node (lf 2080514063) (lf 6420169578360718196752) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622125) (lf 117659287601196) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810643) (lf 1130533261190987832) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 130855037943876) (lf 3490073) (lf 3490073))) (node (node (lf 99516339658901) (lf 7084261376612771282968) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288604825) (lf 1130504670667014152) (lf 106115288604825) (lf 106115288604825)) (node (lf 8929278100447367282850) (lf 90169080578056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 8560262135479863541828) (lf 3490135) (lf 3490135))) (node (node (lf 253979) (lf 6420241642551826022428) (lf 253979) (lf 253979)) (node (lf 11953940565910847266820) (lf 1130533258372415502) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 130307833233580) (lf 127552744914956) (lf 130307833233580) (lf 130307833233580)) (lf 954852740864573456))) (node (node (node (lf 9740205138888510980100) (lf 864790095440904244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7181017131) (lf 1008900885806055468) (lf 7181017131) (lf 7181017131)) (node (lf 9002984002601856041108) (lf 1130522264732368932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 6125057705276382412822) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 783718703803252752) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 963865983540854830) (lf 64324987412501) (lf 64324987412501)) (node (lf 794717) (lf 1130534361507938372) (lf 794717) (lf 794717)) (node (lf 3326245) (lf 130857453863016) (lf 3326245) (lf 3326245))) (node (node (lf 2080579607) (lf 94568200896536) (lf 2080579607) (lf 2080579607)) (node (lf 1466539) (lf 698139315498287116) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 1044909887320358920) (lf 16443613413) (lf 16443613413)) (lf 3178857)) (node (node (lf 1302559) (lf 810733699665920028) (lf 1302559) (lf 1302559)) (node (lf 7047159881) (lf 936833944576983060) (lf 7047159881) (lf 7047159881)) (node (lf 17248919785) (lf 8707745985290935238668) (lf 17248919785) (lf 17248919785)) (lf 89620398800920))))) (node (node (node (node (node (lf 90119) (lf 963859940656201752) (lf 90119) (lf 90119)) (node (lf 122606218043535) (lf 864776895194464284) (lf 122606218043535) (lf 122606218043535)) (node (lf 57730333745221) (lf 1071941933398343700) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753462198504) (lf 9445795892225754628108) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 92918464454791) (lf 954862087988478004) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 954858789789138990) (lf 15772000427) (lf 15772000427)) (node (lf 65426915254355) (lf 1071946881670430756) (lf 65426915254355) (lf 65426915254355)) (node (lf 1711431637323710524) (lf 828744798566744086) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 44531361898505) (lf 954855489643642896) (lf 44531361898505) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 8265096203806836424750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101305045) (lf 1044949473161969744) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 140753327095916) (lf 3326251) (lf 3326251))) (node (node (lf 87421443301523) (lf 7084333434206809341976) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 16845471756) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 8560117987306438590472) (lf 15369543845) (lf 15369543845)) (lf 3342697))) (node (node (node (lf 7158066364012550996100) (lf 810737553727979550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 864783498035593246) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449747471) (lf 972862741730230294) (lf 7449747471) (lf 7449747471)) (node (lf 7852433461) (lf 7969876223440722624526) (lf 7852433461) (lf 7852433461))) (node (node (lf 9597722763) (lf 1335368) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 117659019165768) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 1130531060959739942) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371))) (node (node (lf 114358941237384) (lf 810727102596153360) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857884217955877012) (lf 12885491776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345490641) (lf 1130533264412213352) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 9445669805729839185958) (lf 3473723) (lf 3473723))) (node (node (lf 48929945346069) (lf 8265006119719660945432) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 8781623031379431981064) (lf 16040911015) (lf 16040911015)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 11275624520) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 95668115193886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309199059) (lf 16845832248) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 134150351650836) (lf 17249001717) (lf 17249001717))) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 98967589650476) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101272279) (lf 138004279394352) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 17180917808) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 756690509505986584) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 8265105231896812109908) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 78074452492296) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 1153040260453302320) (lf 3342661) (lf 3342661))) (node (node (lf 119307280507017) (lf 86871887822876) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151800) (lf 747682759824424974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742763) (lf 9445399575458545303564) (lf 7315742763) (lf 7315742763)) (lf 734173610343907344))) (node (node (node (lf 319495) (lf 1008900880973791267) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 116558836432926) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311307530389) (lf 16846340214) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248887001) (lf 9002983966861419020308) (lf 17248887001) (lf 17248887001))) (node (node (lf 87420906365063) (lf 7822122127965194256400) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227842879504) (lf 7084360467899201519662) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1827019) (lf 1130538758749208632) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 127557308317776) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 8264852997332330070040) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 1130522262853320712) (lf 417835) (lf 417835)) (node (lf 7047258149) (lf 118756383326216) (lf 7047258149) (lf 7047258149)) (node (lf 3473755) (lf 8560262142076933308496) (lf 3473755) (lf 3473755))) (node (node (lf 1269899) (lf 7822194192156302082076) (lf 1269899) (lf 1269899)) (node (lf 1026937276495052932) (lf 1130485979774369812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927727) (lf 8707601870102859120652) (lf 7449927727) (lf 7449927727)) (lf 734173610880778264)))) (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 1204357) (lf 1204357)) (node (lf 999903581552459918) (lf 8265006121918684200988) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933703852041) (lf 1130538756333289492) (lf 48933703852041) (lf 48933703852041)) (node (lf 140753327947984) (lf 9529851918) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 92919001325701) (lf 1008905283517022260) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 98967321378868) (lf 1417261) (lf 1417261)) (node (lf 65426781003799) (lf 1130538757407031332) (lf 65426781003799) (lf 65426781003799)) (node (lf 25636634742) (lf 8560172038198548529174) (lf 25636634742) (lf 25636634742))) (node (node (lf 44533509398541) (lf 774698305577123856) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740181) (lf 7822284277342989189172) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321431) (lf 1071971070926241872) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 140753998184566) (lf 3211569) (lf 3211569))) (node (node (lf 118207768879239) (lf 7895990173451506008088) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 1130494775330652172) (lf 4362575901) (lf 4362575901)) (node (lf 7986815079) (lf 8707745983091911983112) (lf 7986815079) (lf 7986815079)) (lf 3260781))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 963862689837924382) (lf 95119098552453) (lf 95119098552453)) (node (lf 1504262754050588686) (lf 1130533258909286422) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443547861) (lf 6051207677487115059220) (lf 16443547861) (lf 16443547861))) (node (node (lf 7453250302387237781643) (lf 117660831105096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 15033761888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287348761) (lf 1130534359494672422) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 129753513033766) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 864770298124697616) (lf 10134659219) (lf 10134659219)) (node (lf 7986421811) (lf 116561118134336) (lf 7986421811) (lf 7986421811)) (node (lf 141302345441489) (lf 1108013062084804712) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375425) (lf 972878680487821360) (lf 3375425) (lf 3375425))) (node (node (lf 31337759285257) (lf 116558433779736) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 1130534357749841932) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059760200) (lf 8707908112678497615880) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 116559508168788) (lf 13221666949) (lf 13221666949)) (node (lf 783718705347707014) (lf 810734799177547806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16309182611) (lf 16846028880) (lf 16309182611) (lf 16309182611)) (node (lf 17249001705) (lf 738671705970737172) (lf 17249001705) (lf 17249001705))) (node (node (lf 702640716170477700) (lf 6641512492847125954576) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131404458746023) (lf 7822284272944942678060) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709622493337) (lf 138004682096688) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 127555697705016) (lf 3195149) (lf 3195149))) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405158271937314840) (lf 1130481580922486792) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 8560226100085774745656) (lf 3342663) (lf 3342663))) (node (node (lf 828746454143238280) (lf 783718704608559132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 882790748645785614) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040943787) (lf 90169349013516) (lf 16040943787) (lf 16040943787)) (lf 864780748316999696))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468516) (lf 8265105202209998159902) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153056760913527000) (lf 101165136543766) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 96217938911367) (lf 6641539514444890226704) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 8264952088618760306734) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 972885282054144068) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 140751448047696) (lf 3473695) (lf 3473695))) (node (node (lf 6641530511650192507012) (lf 92369177870360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 1130533257969762312) (lf 1548459) (lf 1548459)) (node (lf 7852564549) (lf 140746616209416) (lf 7852564549) (lf 7852564549)) (node (lf 3490145) (lf 9445777915210640457808) (lf 3490145) (lf 3490145))) (node (node (lf 10478164998020038606860) (lf 7084333436405832597532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5436416069) (lf 1130493676355878932) (lf 5436416069) (lf 5436416069)) (node (lf 131407344877742) (lf 9445480640251838119948) (lf 131407344877742) (lf 131407344877742)) (lf 878296495538143256)))) (node (node (node (node (lf 1204359) (lf 954852741669879836) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 116558702215196) (lf 352291) (lf 352291)) (node (lf 614411) (lf 1130493676490096662) (lf 614411) (lf 614411)) (node (lf 16577880275) (lf 118756785979406) (lf 16577880275) (lf 16577880275))) (node (node (lf 756683911430455428) (lf 13087801408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 1008905283852566580) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610110881943) (lf 828753601303609382) (lf 122610110881943) (lf 122610110881943)) (node (lf 1056865) (lf 107763145932836) (lf 1056865) (lf 1056865))) (node (node (lf 10035389090457605750792) (lf 6641611572038928285712) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 954862082686779444) (lf 134702591025317) (lf 134702591025317)) (node (lf 70925010280529) (lf 1107999867945271376) (lf 70925010280529) (lf 70925010280529)) (node (lf 3391797) (lf 9076545771971115532324) (lf 3391797) (lf 3391797))) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499765) (lf 1130504670935449612) (lf 499765) (lf 499765)) (node (lf 909415) (lf 7969930263337716285448) (lf 909415) (lf 909415)) (lf 3178869))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 774706002158518302) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223377) (lf 11007123492) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 9076473705580984451092) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 14362894422) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189349415) (lf 6641611587432091074604) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972287513) (lf 138001057775664) (lf 48933972287513) (lf 48933972287513)) (node (lf 3416479) (lf 12348489776) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 9664266256) (lf 14161207443) (lf 14161207443)) (node (lf 3422871575) (lf 8265096213702441074752) (lf 3422871575) (lf 3422871575)) (node (lf 1153045214564909264) (lf 1099009161364930670) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506497) (lf 1044942872669356080) (lf 3506497) (lf 3506497))) (node (node (lf 10330428896601853558792) (lf 8265096191712208519192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 70922862534705) (lf 1130538755796418572) (lf 70922862534705) (lf 70922862534705)) (node (lf 1908967) (lf 9445831918823750402056) (lf 1908967) (lf 1908967)) (lf 3408255))) (node (node (node (lf 1543577607) (lf 810742501865848876) (lf 1543577607) (lf 1543577607)) (node (lf 1035923583015338118) (lf 864777994706092062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158293) (lf 16846225512) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577798329) (lf 1062930883168043028) (lf 16577798329) (lf 16577798329))) (node (node (lf 774704907479523460) (lf 7822104113566684741648) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071952929991475342) (lf 954857684640268332) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 761931) (lf 936849887965347896) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 114362363281476) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 6346391613663047041048) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973658265) (lf 1130493675550572552) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925315) (lf 9445399573259522048008) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 9002947964452679057476) (lf 3424597) (lf 3424597))) (node (node (lf 972878684850667656) (lf 954855490448949276) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1459221260487163973) (lf 1044920335231418382) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1639370194860933164) (lf 107761535320076) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 11678277678) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 94569274867756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9003002018649834406084) (lf 1130504672546062372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153056760108089528) (lf 127553416003606) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 783713206245908618) (lf 7822131135164449013776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 7896071250339426730030) (lf 1482805) (lf 1482805)) (node (lf 9224371956932425629850) (lf 1062957274601717828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227941) (lf 135254426697816) (lf 3227941) (lf 3227941))) (node (node (lf 7822230220957683957892) (lf 1008898685709058072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 1130538755527983112) (lf 1564843) (lf 1564843)) (node (lf 16443580645) (lf 828737101985349640) (lf 16443580645) (lf 16443580645)) (node (lf 3195235) (lf 9445831962804215513176) (lf 3195235) (lf 3195235))) (node (node (lf 990895282651873428) (lf 7895990175650529263644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5973352521) (lf 1130504671472320532) (lf 5973352521) (lf 5973352521)) (node (lf 17248936169) (lf 7674674273965792755724) (lf 17248936169) (lf 17248936169)) (lf 878300893584719896)))) (node (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 8265096193911231774748) (lf 1400995) (lf 1400995)) (node (lf 7449747531) (lf 828747553654112278) (lf 7449747531) (lf 7449747531)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 963877535526600768) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 963875884648546368) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108004270019068054) (lf 936839992360697894) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105569) (lf 129753378816036) (lf 2105569) (lf 2105569))) (node (node (lf 114908697043081) (lf 7822203192758487072784) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1585337444088905808) (lf 1130533263338471512) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3424567) (lf 9445705833427346587684) (lf 3424567) (lf 3424567))) (node (node (lf 963857191810515078) (lf 864774696171208728) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559221) (lf 1130517865075179532) (lf 12953559221) (lf 12953559221)) (node (lf 16040927463) (lf 9076734907762302648328) (lf 16040927463) (lf 16040927463)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 107214062026798) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 8264916051025648255006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15034097808) (lf 393243) (lf 15034097808) (lf 15034097808)) (node (lf 974935) (lf 107762072190996) (lf 974935) (lf 974935))) (node (node (lf 86321394720907) (lf 1008922871206674467) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060943) (lf 7895990184446622285868) (lf 61026184060943) (lf 61026184060943)) (node (lf 12691792317210304249880) (lf 138002668585008) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178761) (lf 15570108464) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 117657408552976) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396180759429398566) (lf 15033172040) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 942183) (lf 6789032397843495747592) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 1153035862406725680) (lf 3195205) (lf 3195205))) (node (node (lf 84122774184073) (lf 6420178592157042720796) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865304112) (lf 10403037198) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 15638241449) (lf 7969633027961332547596) (lf 15638241449) (lf 15638241449)) (lf 3539327))) (node (node (node (lf 2617368583) (lf 94568939323436) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 10603790366) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135043605) (lf 16846274670) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 7674728321559367811092) (lf 17248985273) (lf 17248985273))) (node (node (lf 3154255887) (lf 6641530507245635469328) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 123156845821996) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810635) (lf 1130534360702631992) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 134153572876356) (lf 3375389) (lf 3375389))) (node (node (lf 117108525703317) (lf 711652308840333336) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526441) (lf 882790748243132424) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 9127198728) (lf 1876069) (lf 1876069)) (node (lf 3211609) (lf 8707836088069808390212) (lf 3211609) (lf 3211609))) (node (node (lf 221195) (lf 6641602571436743295004) (lf 221195) (lf 221195)) (node (lf 1459221260487139332) (lf 1071941932995690510) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999)) (lf 963859940119330832))) (node (node (node (lf 9740205143286557491204) (lf 878307492533633076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7181033515) (lf 810743601713020974) (lf 7181033515) (lf 7181033515)) (node (lf 9003002017000365523092) (lf 1044925283906158628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8658002029) (lf 9002749780780306956310) (lf 8658002029) (lf 8658002029))) (node (node (lf 9346855575561) (lf 810740301567524880) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321693) (lf 1130537660042870852) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 135255500439656) (lf 3162407) (lf 3162407))) (node (node (lf 47830836387863) (lf 7822194189957278826520) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466523) (lf 1130484879725854732) (lf 1466523) (lf 1466523)) (node (lf 15906676933) (lf 1152996279987863560) (lf 15906676933) (lf 15906676933)) (lf 3211625)) (node (node (lf 1288046537603203086) (lf 98966515908636) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 5973286921) (lf 972862741596012564) (lf 5973286921) (lf 5973286921)) (node (lf 15906709713) (lf 9445615748240659480588) (lf 15906709713) (lf 15906709713)) (lf 107212584845336))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 1008895936929988632) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 855771350710796430) (lf 105563585773596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166948361) (lf 1130534358286712852) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723298000) (lf 82472901722126) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 92919001325703) (lf 963869287243235380) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452171) (lf 963865989043896366) (lf 11745452171) (lf 11745452171)) (node (lf 7986683991) (lf 1130534359360454692) (lf 7986683991) (lf 7986683991)) (node (lf 8658018415) (lf 1153003976569258006) (lf 8658018415) (lf 8658018415))) (node (node (lf 44533509398543) (lf 1008898685172187152) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 8265105211006091182126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101304989) (lf 1130531063778312272) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 135255903092846) (lf 3457325) (lf 3457325))) (node (node (lf 118207768879251) (lf 783709902878392344) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 738675560435449868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9003074085041038983332) (lf 7674728314962298044424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178861))) (node (node (node (lf 1089541) (lf 864780749256523806) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 92369580523550) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 909387) (lf 1130522263792844822) (lf 909387) (lf 909387)) (node (lf 13724904574675183108148) (lf 8560172033800502018062) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13624254603) (lf 1597512) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 123156577386568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106603593) (lf 1062940781927301158) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 114358941221000) (lf 98965710602256) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424645268) (lf 954868679756546112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709890961617) (lf 1071984265065775208) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506491) (lf 8781623047872106397734) (lf 3506491) (lf 3506491))) (node (node (lf 31337759301641) (lf 10201137176) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 1062934733606715404) (lf 12684992669) (lf 12684992669)) (node (lf 16577781927) (lf 9002983960264349253640) (lf 16577781927) (lf 16577781927)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 13087604808) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 7822203200455068467230) (lf 96218610196615) (lf 96218610196615)) (node (lf 14295916691) (lf 13154607172) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 135249863294996) (lf 16577896681) (lf 16577896681))) (node (node (lf 95118293082253) (lf 756688309945827344) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328842871013457958) (lf 7822230229749414133804) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 123709622509721) (lf 129752774836272) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509573) (lf 6420169582758764707864) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639449) (lf 137999715434523) (lf 3825639449) (lf 3825639449)) (node (lf 1876163) (lf 639585917098639368) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 7674728341350577111096) (lf 3162439) (lf 3162439))) (node (node (lf 101715094446217) (lf 7822131141761518780444) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 1130494775464869902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 82472767504396) (lf 16040960235) (lf 16040960235)) (lf 92368640696336))) (node (node (node (lf 9597689991) (lf 1008900885470511148) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 117658348077086) (lf 128104447385737) (lf 128104447385737)) (node (lf 117112149942421) (lf 17181139072) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248886969) (lf 9445705824631253565460) (lf 17248886969) (lf 17248886969))) (node (node (lf 96216999387271) (lf 756691608480759824) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466419) (lf 98967723868206) (lf 1466419) (lf 1466419)) (node (lf 2056415) (lf 1153059505665212472) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 130855843250256) (lf 3359007) (lf 3359007))) (node (node (lf 117108525670533) (lf 774711505085366296) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414163271698956314) (lf 1044920334828765192) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8707836094666878156880) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 7895981168451274506268) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 10403086356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909359) (lf 7231871351402665394188) (lf 909359) (lf 909359)) (lf 92369916723224)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 10469572636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 10403102742) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986913395) (lf 101164599672846) (lf 7986913395) (lf 7986913395))) (node (node (lf 92919001391241) (lf 1008913530995081268) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 12080971828) (lf 26941055131685) (lf 26941055131685)) (node (lf 7986667543) (lf 1153011673150554139) (lf 7986667543) (lf 7986667543)) (node (lf 25636634734) (lf 8560226081394077073430) (lf 25636634734) (lf 25636634734))) (node (node (lf 44533509398537) (lf 94567664025616) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 7896071253637961613364) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321375) (lf 1130534362313244752) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 6789149506826970382372) (lf 3244337) (lf 3244337))) (node (node (lf 118208171532435) (lf 8264925054926368129048) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 85221546786828) (lf 532541) (lf 532541)) (node (lf 860263) (lf 9002893888271801679880) (lf 860263) (lf 860263)) (lf 3342701))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 1008898686111711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 6124994653782087483412) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 14227767331) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 963886879764824148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106505241) (lf 1130537658029604902) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260675) (lf 130853024677926) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 3825524759) (lf 117660629778496) (lf 3825524759) (lf 3825524759)) (node (lf 1013431976714764496) (lf 1130534364192292972) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 1044936275599491120) (lf 3408193) (lf 3408193))) (node (node (lf 48929945329673) (lf 117657945423896) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935485086) (lf 1098963530625744908) (lf 105565935485086) (lf 105565935485086)) (node (lf 1621353597059760200) (lf 9445777875628221857800) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 117659019796566) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583082487970) (lf 98966650126366) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8929188018558074372242) (lf 14496784472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001689) (lf 6789149498030877360148) (lf 17249001689) (lf 17249001689))) (node (node (lf 774698310208405636) (lf 7084234350616960499728) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 7896071249239915102252) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564368537) (lf 138005084799024) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 129754720993336) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190675) (lf 7895909108658213191704) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703145) (lf 10402988040) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547)) (node (lf 3457359) (lf 9076770962947600744504) (lf 3457359) (lf 3457359))) (node (node (lf 972861642219094152) (lf 810740302372831260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 1130511268139532302) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878307490117713936))) (node (node (node (lf 11208351879) (lf 878307492130979886) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 783720904437121068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704738771093) (lf 90170355744804) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153056760913526968) (lf 107762206408726) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 6420178585566483398790) (lf 7084261372214724771856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 864786790799114286) (lf 16308936883) (lf 16308936883)) (node (lf 1728667) (lf 1130522266879852612) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 127557845188696) (lf 3490079) (lf 3490079))) (node (node (lf 7822122132367603810436) (lf 11275534360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548443) (lf 1071941932593037320) (lf 1548443) (lf 1548443)) (node (lf 7852564517) (lf 7969732104954111623176) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 9445804936808404729936) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 783712101901647900) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973286981) (lf 747682760227078164) (lf 5973286981) (lf 5973286981)) (node (lf 16040960233) (lf 828739301008605196) (lf 16040960233) (lf 16040960233)) (lf 783715955561054232)))) (node (node (node (node (lf 1335431) (lf 954870333855924252) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 15772246155) (lf 747682760361295894) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 127552879132686) (lf 16577880243) (lf 16577880243))) (node (node (lf 756688309476966532) (lf 954868685058244672) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538393350181) (lf 105564391145536) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108007568621101266) (lf 1130504672680280102) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1056833) (lf 114360215797796) (lf 1056833) (lf 1056833))) (node (node (lf 79724190736521) (lf 7084333429808762830864) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 963869282075738164) (lf 134702591025301) (lf 134702591025301)) (node (lf 12987084341976316444752) (lf 1130538760359821392) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3424565) (lf 9445480653445977653284) (lf 3424565) (lf 3424565))) (node (node (lf 963857191877664914) (lf 7822230218754297856024) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 882790748511567884) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719)) (lf 3195253))) (node (node (node (lf 2483200005) (lf 94569275613228) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750363153) (lf 16845668388) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896983) (lf 90169885884436) (lf 7986896983) (lf 7986896983))) (node (node (lf 24740957921293) (lf 15033720928) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060971) (lf 783720897994670124) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332287234073) (lf 107762541953072) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 13153894448) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 954842291477479440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986372631) (lf 8265105220901695832128) (lf 7986372631) (lf 7986372631)) (node (lf 1153045214430691536) (lf 1130537662861443182) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522881) (lf 1062957271447273520) (lf 3522881) (lf 3522881))) (node (node (lf 10330573011789929414664) (lf 8265105198911463276568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187618913452080) (lf 698139315632504846) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257833) (lf 78074720927756) (lf 15638257833) (lf 15638257833)) (lf 3441023))) (node (node (node (lf 2617319431) (lf 878300894926897196) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 105563719991326) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327403610181) (lf 15838961772) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577667257) (lf 7231952420594004721684) (lf 16577667257) (lf 16577667257))) (node (node (lf 1171471) (lf 756690508969115664) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 963864884029227052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1558296054108602394) (lf 1130522266074546232) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3408153) (lf 118760409858116) (lf 3408153) (lf 3408153))) (node (node (lf 117110136283283) (lf 6420178589958019465240) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 85221278351368) (lf 12416622761) (lf 12416622761)) (node (lf 1925283) (lf 82472499068936) (lf 1925283) (lf 1925283)) (node (lf 3539285) (lf 9076734940747651481668) (lf 3539285) (lf 3539285))) (node (node (lf 972878684850651272) (lf 963862689703706652) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1459212463588810756) (lf 1130531059349127182) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15906726061) (lf 114358605185036) (lf 15906726061) (lf 15906726061)) (lf 10939924496))) (node (node (node (lf 9739988966106397196292) (lf 13087653934) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 11544100908) (lf 1400875) (lf 1400875)) (node (lf 8117540287063797563540) (lf 882795697320525860) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153055660596461752) (lf 135249997512726) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 783713206245908614) (lf 8264852992934283558928) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638579221) (lf 8265006131814288850990) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810525) (lf 1130533261996294212) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 140751984918616) (lf 3260709) (lf 3260709))) (node (node (lf 7822230220957885309060) (lf 6420241640352802766872) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564827) (lf 698136016963354636) (lf 1564827) (lf 1564827)) (node (lf 15638241477) (lf 882780298319101960) (lf 15638241477) (lf 15638241477)) (node (lf 3260771) (lf 9445831973799331790956) (lf 3260771) (lf 3260771))) (node (node (lf 990895282651873420) (lf 8264925057125391384604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047094345) (lf 882790749048438804) (lf 7047094345) (lf 7047094345)) (node (lf 16040927441) (lf 7969876222341210996748) (lf 16040927441) (lf 16040927441)) (lf 864780748853870616)))) (node (node (node (node (lf 1597579) (lf 92369916772382) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 5436432399) (lf 882790749182656534) (lf 5436432399) (lf 5436432399)) (node (lf 7852679253) (lf 140747018862606) (lf 7852679253) (lf 7852679253))) (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 1008911880922333248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568621101206) (lf 1130517866820010022) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2105537) (lf 135250937036836) (lf 2105537) (lf 2105537))) (node (node (lf 79724123619464) (lf 7895990169053459496976) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 7896161325630509187124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585337444088873040) (lf 1130537661385048152) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3277113) (lf 1153012772662280230) (lf 3277113) (lf 3277113))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 972862741059141644) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 9445669789237164769288) (lf 16577798375) (lf 16577798375)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 98967322124340) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 6641611579735509680158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728595) (lf 1269808) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279))) (node (node (lf 95117487743115) (lf 1008922877850550356) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 8264925065921484406828) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622509781) (lf 118757658394672) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 15838576688) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509587) (lf 123154966773776) (lf 46731190509587) (lf 46731190509587)) (node (lf 1396180759429398550) (lf 117661971955796) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 13060808272824844976162) (lf 7231754255613330292744) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3227973) (lf 1044953867785797680) (lf 3227973) (lf 3227973))) (node (node (lf 101715094462613) (lf 6641539521041959993372) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441222253865271344) (lf 16845488142) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 15638241449) (lf 8707502790911056789516) (lf 15638241449) (lf 15638241449)) (lf 734170311808974864))) (node (node (node (lf 122887) (lf 11544059948) (lf 122887) (lf 122887)) (node (lf 128105521160359) (lf 954849988058873886) (lf 128105521160359) (lf 128105521160359)) (node (lf 102762974726248130400632852) (lf 16846323828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443580633) (lf 7969876226739257507860) (lf 16443580633) (lf 16443580633))) (node (node (lf 3154370575) (lf 7084252365015470014480) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622097) (lf 7896161321232462676012) (lf 35737416622097) (lf 35737416622097)) (node (lf 2056413) (lf 1098979474550980664) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 135253084520516) (lf 3391773) (lf 3391773))) (node (node (lf 99516071190661) (lf 86871619387416) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 1130511267736879112) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 101164197019656) (lf 7315726437) (lf 7315726437)) (node (lf 3277145) (lf 9445705851019532632132) (lf 3277145) (lf 3277145))) (node (node (lf 1286299) (lf 7084324429206577840156) (lf 1286299) (lf 1286299)) (node (lf 125358554259650) (lf 1130534357884059662) (lf 125358554259650) (lf 125358554259650)) (node (lf 909419) (lf 135249326424076) (lf 909419) (lf 909419)) (lf 1008895936393117712))) (node (node (node (lf 9740205143287027277830) (lf 98960878764067) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 864786797241565230) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834291348) (lf 1130531060825522212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711438234930479164) (lf 9076536757075279380502) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 26939175854093) (lf 864783497096069136) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 761941) (lf 1130538759554515012) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 140753058660456) (lf 3211559) (lf 3211559))) (node (node (lf 5838675991) (lf 7895981166252251250712) (lf 5838675991) (lf 5838675991)) (node (lf 2056371) (lf 698140415009931276) (lf 2056371) (lf 2056371)) (node (lf 15906676901) (lf 7231952413996934955016) (lf 15906676901) (lf 15906676901)) (lf 3228009)) (node (node (lf 157232243359766) (lf 7822230220953321111580) (lf 157232243359766) (lf 157232243359766)) (node (lf 7047028745) (lf 1130522263658627092) (lf 7047028745) (lf 7047028745)) (node (lf 17248919761) (lf 8560262104693537964044) (lf 17248919761) (lf 17248919761)) (lf 10939990040))))) (node (node (node (node (node (lf 1106053) (lf 92369916755996) (lf 1106053) (lf 1106053)) (node (lf 999886538786652302) (lf 7822284264148849655836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259970569) (lf 1098963531162615828) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753462198480) (lf 90169483231246) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 84122371432581) (lf 963877534721294388) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 1008901985317683246) (lf 15772016811) (lf 15772016811)) (node (lf 5973401623) (lf 1098968479434702884) (lf 5973401623) (lf 5973401623)) (node (lf 210015311806574) (lf 7969822184643240591382) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 26939175837705) (lf 6420241635954756255760) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025196665124454420) (lf 864790089333997620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832803997) (lf 1062963871671484496) (lf 14832803997) (lf 14832803997)) (node (lf 3457327) (lf 135256305746036) (lf 3457327) (lf 3457327))) (node (node (lf 87421443301511) (lf 95667712540696) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 1130493675819008012) (lf 4362575925) (lf 4362575925)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455)) (lf 3195245))) (node (node (node (lf 872488965) (lf 878307491057238046) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 11275583518) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449698319) (lf 1044920335768289302) (lf 7449698319) (lf 7449698319)) (node (lf 16443662549) (lf 8560262105793049591822) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476787339) (lf 116559171977288) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674276) (lf 14228455508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106603545) (lf 1130533259983028262) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 118758396592166) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 7822230214356251344912) (lf 1204243) (lf 1204243)) (node (lf 3825623079) (lf 963875879145504832) (lf 3825623079) (lf 3825623079)) (node (lf 141302345474265) (lf 1130534363923857512) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522875) (lf 882806686598234160) (lf 3522875) (lf 3522875))) (node (node (lf 48929945346057) (lf 954846689523990552) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 1130533258238197772) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 9076770936559321677832) (lf 1908841) (lf 1908841)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1376419) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 7895990176750040891422) (lf 127005338443943) (lf 127005338443943)) (node (lf 16309215443) (lf 16845930564) (lf 16309215443) (lf 16309215443)) (node (lf 16577896665) (lf 140747421515796) (lf 16577896665) (lf 16577896665))) (node (node (lf 95118293049477) (lf 6346364587667236257808) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328842871013457934) (lf 7896017206044386557996) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14564384921) (lf 138004547862576) (lf 14564384921) (lf 14564384921)) (node (lf 3457291) (lf 114361557975096) (lf 3457291) (lf 3457291))) (node (node (lf 46732801187861) (lf 7084252369413516525592) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 698134917183275016) (lf 4362543129) (lf 4362543129)) (node (lf 1876131) (lf 7231763262812585050120) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 8560172056890246201400) (lf 3211591) (lf 3211591))) (node (node (lf 119307280490633) (lf 7895918118056491204636) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922748) (lf 85221681004558) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726091) (lf 7231799293808627335180) (lf 15906726091) (lf 15906726091)) (lf 810727101253836816))) (node (node (node (lf 10134560903) (lf 1008913530458210348) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 123155906297886) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510599237781) (lf 17181925504) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248755897) (lf 9445831925420820168724) (lf 17248755897) (lf 17248755897))) (node (node (lf 96217938927759) (lf 6346391609265000529936) (lf 96217938927759) (lf 96217938927759)) (node (lf 434227) (lf 7822230230848925761582) (lf 434227) (lf 434227)) (node (lf 1826971) (lf 936856485035114564) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 134154378182736) (lf 3408159) (lf 3408159))) (node (node (lf 117110136348821) (lf 810740302104395800) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 7315693637) (lf 134149546344456) (lf 7315693637) (lf 7315693637)) (node (lf 3375457) (lf 9445705857616602398800) (lf 3375457) (lf 3375457))) (node (node (lf 10478020865789331144716) (lf 8264916049926136627228) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 712777) (lf 16845537300) (lf 712777) (lf 712777)) (node (lf 16040943791) (lf 7969741114352389636108) (lf 16040943791) (lf 16040943791)) (lf 107213659242520)))) (node (node (node (node (lf 1597573) (lf 107212853280796) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 954848888547246108) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 16845553686) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577896691) (lf 107761669537806) (lf 16577896691) (lf 16577896691))) (node (node (lf 6198790635083801870468) (lf 107215269199936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 954862088324022324) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419557713788950) (lf 1153011674963247140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 25636552814) (lf 11006246948) (lf 25636552814) (lf 25636552814))) (node (node (lf 10035244958226898321416) (lf 7822194185559232315408) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 103916265447589) (lf 8265006135112823734324) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038111) (lf 1098992668690514000) (lf 14967038111) (lf 14967038111)) (node (lf 3309873) (lf 8781397866791225835556) (lf 3309873) (lf 3309873))) (node (node (lf 118208171532423) (lf 7084360455804573614104) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 137998104920076) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 9076680864566774104072) (lf 7047274535) (lf 7047274535)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 1008893184392323102) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 6420241643651337650206) (lf 99517145063557) (lf 99517145063557)) (node (lf 6510223433) (lf 1130537656955863062) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 6789077440436839301140) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944059559947) (lf 14228414548) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763625100) (lf 1008922876038611028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332287332425) (lf 1130538757541249062) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 135251071254566) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 7822284257551779889168) (lf 14161191059) (lf 14161191059)) (node (lf 7986421799) (lf 123158187999296) (lf 7986421799) (lf 7986421799)) (node (lf 1153045214564942040) (lf 1099008061853302892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440961) (lf 936856480001851440) (lf 3440961) (lf 3440961))) (node (node (lf 48932092846101) (lf 123155503644696) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 1130537656284774412) (lf 1581121) (lf 1581121)) (node (lf 197919140266056) (lf 8781713103371979554824) (lf 197919140266056) (lf 197919140266056)) (lf 3359103))) (node (node (node (lf 1105927) (lf 123156577935456) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 7822230222052832739358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 16846094424) (lf 1744981) (lf 1744981)) (node (lf 17249001657) (lf 9002758786880050085908) (lf 17249001657) (lf 17249001657))) (node (node (lf 774704907479523466) (lf 684626313029550096) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855780147877691534) (lf 8265006130714777223212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272217) (lf 140746078683163) (lf 15101272217) (lf 15101272217)) (node (lf 3457297) (lf 135252279214136) (lf 3457297) (lf 3457297))) (node (node (lf 117108257235091) (lf 8264843990133075312664) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 16845438984) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892515) (lf 7231790284410349322248) (lf 1892515) (lf 1892515)) (node (lf 3293521) (lf 8560226106682844512324) (lf 3293521) (lf 3293521))) (node (node (lf 972878684850667668) (lf 92369446305820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 936833944174329870) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 9395634188) (lf 1941613) (lf 1941613)) (lf 79169669324816))) (node (node (node (lf 11208417415) (lf 95662343831587) (lf 11208417415) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 810742502201393196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121510330671253) (lf 137999715532836) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153056760913395896) (lf 114359276273686) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 711647915559436422) (lf 711647910793822224) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 105564793733166) (lf 16308920467) (lf 16308920467)) (node (lf 2056395) (lf 1044942876092203076) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 129756868477016) (lf 3178789) (lf 3178789))) (node (node (lf 7822230220957885309074) (lf 954855490180513816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056381) (lf 1130534357481406472) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 9445471630853560107016) (lf 6778560549) (lf 6778560549)) (node (lf 3539297) (lf 8707908156658962727000) (lf 3539297) (lf 3539297))) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047028805) (lf 1130494775867523092) (lf 7047028805) (lf 7047028805)) (node (lf 17248936173) (lf 972854491231944716) (lf 17248936173) (lf 17248936173)) (lf 878297595049787416)))) (node (node (node (node (lf 1597575) (lf 963877533110681628) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 128656485138570) (lf 1130494776001740822) (lf 128656485138570) (lf 128656485138570)) (node (lf 16309182643) (lf 129751902421006) (lf 16309182643) (lf 16309182643))) (node (node (lf 756688309946753158) (lf 954870336271843392) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941055082509) (lf 12886278208) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917878962176150) (lf 882796796832153638) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8657838145) (lf 118758262374436) (lf 8657838145) (lf 8657838145))) (node (node (lf 114908697059469) (lf 783705504831881232) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401323098192) (lf 1044953871208480856) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506485) (lf 9076626836764408348708) (lf 3506485) (lf 3506485))) (node (node (lf 963853893275631750) (lf 7896017195049270280216) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 1130511268005314572) (lf 499757) (lf 499757)) (node (lf 974951) (lf 8707800026287440527368) (lf 974951) (lf 974951)) (lf 3228021))) (node (node (node (lf 4630683653) (lf 107213927809068) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 7822194193255813709854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1513262256791027728) (lf 11141341222) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 974963) (lf 9932505108) (lf 974963) (lf 974963))) (node (node (lf 80999653353768227677749252) (lf 15033983072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 95669054717996) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691792317210438565960) (lf 138001863180336) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 13959299120) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 963849490866438160) (lf 1220629) (lf 1220629)) (node (lf 7986274327) (lf 14227767368) (lf 7986274327) (lf 7986274327)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1098986069003108400) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560988168) (lf 756691609286066204) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806492703664571351088) (lf 698140415144149006) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638257833) (lf 6051171644292049518604) (lf 15638257833) (lf 15638257833)) (lf 3473791))) (node (node (node (lf 73735) (lf 864785697394393132) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933972254741) (lf 16846258284) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248985321) (lf 7674674278363839266836) (lf 17248985321) (lf 17248985321))) (node (node (lf 25840603766799) (lf 6346382602065745772560) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 116559775957036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827037) (lf 1130531062167699512) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537))) (node (node (lf 86321931657349) (lf 6641539518842936737816) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622745) (lf 137997836484616) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 7969669054559328321544) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 9445669822222513602628) (lf 3424599) (lf 3424599))) (node (node (lf 237595) (lf 1008898685977493532) (lf 237595) (lf 237595)) (node (lf 1459221259681832964) (lf 1062934733740933134) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15906676909) (lf 118756651761676) (lf 15906676909) (lf 15906676909)) (lf 13087408144))) (node (node (node (lf 79791760533807327459983364) (lf 1008901984982138926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 963864889532268588) (lf 3154485291) (lf 3154485291)) (node (lf 9003002018649834406036) (lf 1130511269615927332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 140747555733526) (lf 2056435) (lf 2056435))) (node (node (lf 783713206178758790) (lf 774711504548495376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864371) (lf 11677532206) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321749) (lf 1071964473856475204) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 774702703623634968) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 1130481581190922252) (lf 2056383) (lf 2056383)) (node (lf 15638241445) (lf 972852292208689160) (lf 15638241445) (lf 15638241445)) (lf 3342691)) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436416009) (lf 1130511268542185492) (lf 5436416009) (lf 5436416009)) (node (lf 17248936145) (lf 8560172032700990390284) (lf 17248936145) (lf 17248936145)) (lf 878307490654584856)))) (node (node (node (node (lf 1335443) (lf 774708756708950046) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 783718704742776862) (lf 1351717) (lf 1351717)) (node (lf 909393) (lf 1130511268676403222) (lf 909393) (lf 909393)) (node (lf 7852679221) (lf 828740400520232974) (lf 7852679221) (lf 7852679221))) (node (node (lf 5033271307) (lf 1008913531800387648) (lf 5033271307) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 1376328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1108007568553951382) (lf 1130522264866586662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248821441) (lf 140748495257636) (lf 17248821441) (lf 17248821441))) (node (node (lf 936828446616682632) (lf 8264925050528321617936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 8265096207105371308084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025179345) (lf 1130538760896692312) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 9002839861568947552294) (lf 3359035) (lf 3359035))) (node (node (lf 13745439023113) (lf 7822284261949826400280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 1130522263121756172) (lf 12953559197) (lf 12953559197)) (node (lf 15638257831) (lf 8560262102494514708488) (lf 15638257831) (lf 15638257831)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 105564391891008) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7084333437505344225310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839167571) (lf 2056240) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049483) (lf 1008923977362178134) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 7084360466799689891884) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564384981) (lf 138003205521456) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 15972810800) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 8265096187314162008080) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396180759026647062) (lf 123159530176596) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1892581) (lf 7969624018563054534664) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 1062968266563715120) (lf 3260741) (lf 3260741))) (node (node (lf 119307280507029) (lf 7084261378811794538524) (lf 119307280507029) (lf 119307280507029)) (node (lf 141300197744825) (lf 738675560569667598) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908905) (lf 81373255860236) (lf 1908905) (lf 1908905)) (lf 878285499884830736))) (node (node (node (lf 2617434119) (lf 13087637548) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 963857187447832606) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726246480931749908) (lf 16509747227) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443580601) (lf 8560226080294565445652) (lf 16443580601) (lf 16443580601))) (node (node (lf 87420906365067) (lf 702640711539064848) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 8265096202707324796972) (lf 35737416605713) (lf 35737416605713)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 140750642741316) (lf 3440925) (lf 3440925))) (node (node (lf 117108257235077) (lf 7822131139562495524888) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416524441) (lf 936833943771676680) (lf 12416524441) (lf 12416524441)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349)) (node (lf 3359067) (lf 9445777908613570691140) (lf 3359067) (lf 3359067))) (node (node (lf 1302683) (lf 774704902646890524) (lf 1302683) (lf 1302683)) (node (lf 116561454579844) (lf 1130538755930636302) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960495) (lf 140746884644876) (lf 7449960495) (lf 7449960495)) (lf 1008913528579162128))) (node (node (node (lf 9740205143287027277828) (lf 98966985834548) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745468587) (lf 95668786495534) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 1062939682415673380) (lf 1761367) (lf 1761367)) (node (lf 1711438234930348092) (lf 7969741119849947774998) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 44531361898509) (lf 92368640999440) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 123156980039726) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 972891879123910736) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 134156257230956) (lf 3309863) (lf 3309863))) (node (node (lf 5838659603) (lf 8264916047727113371672) (lf 5838659603) (lf 5838659603)) (node (lf 1400987) (lf 1130485979237498892) (lf 1400987) (lf 1400987)) (node (lf 16443547845) (lf 7674674271766769500168) (lf 16443547845) (lf 16443547845)) (lf 3260777)) (node (node (lf 157232243359758) (lf 7896017197248293535772) (lf 157232243359758) (lf 157232243359758)) (node (lf 57729796874309) (lf 1044920335634071572) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248886993) (lf 8707836057283482812428) (lf 17248886993) (lf 17248886993)) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p32227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416403a446388c613ca3c3c7a10f0d43a602085750f4a133404a50e78536159c86750e58df60b8a871c0f705620b8a870c01901ed437e0e390dd807a025286dc57508d6430a38fc7b10e3e0d9286cc1290346115c01b8148a183084486050d7838e00f4048447d8376025223cc47909b211f286ac0e100450f8e1e683e2a1a7141c0f850d189d2138c24a470986f20b3a37dc7090df5432e1e690caa19f17042e950cd856203c2865c04707c1432602b85968ee71e843b9853c80ff0864128407d80fa000403f50c7805a0f62862c1bd201d430e1e690c28f371b74373473b8f361cea861c04b07c540662cf9018a1830adc12150bf856203da2cbc597090a0fa285ec7790b551e0e3c18700a17715742d650b98b421904249c5510bd51246249849109e542de8218778a16b0ae4121449d8ad611541ec449b8936138424e50b3898242c62208498a15f183c2bf8558a15b115c1ec50ab8afe11a43d24fa1879a3e823c1c7290f0616a2854c597091a0fa2853d08f00ae1e04852c07b0d871d9436150a38386019c04a50a18076045483c5039841e40e284fc00b000e064284ec0070325426e1338096864b08bc0b48321864a0da419050998a06142c29650978312143c24c509582b6141c23b5093871a0e5c55f4199833238e40d68ec8833306ac0d88e3e832b06640098194a1233c2474f83011c8d35666a68d6706023562382c7910e09423e2c685aca11b160c11f508b88ca13ca844c0a30191082e1b683670a1a082a7cec12b03250b1e7ce82c6a10f1ca43c14225841e00c414e8224a10b04ac0b846f98b5a083c14e80310df1420e1ad90818d3a026283fc5eb0c0941f605180f0a0f7028c0765079814603327dcc1df1f7213ca129c2190b4a094a83bc3a71fdd0f961e6850307c914d61ad80988a6714d426b8532a0eb1eec393c3650e6e1c9a839c4490a1e1252838c33d20df1ed438dc79d0e3541b615382af0502032a0fac1dd03e941ae1ad83c0a0d3143429650678146032a832c1e303ba032a221c4430c311e563bd87a10f29418e05180eea0c3086c1408022a0bf0e9c1e0505d802a1562829c02b20a51e6603183e88f1f1e3c3cc505b8432168c2ac505981ea1aea099c1330922113282bc25b0b4601a4127505580ca0482829c20f07ee0154112905180f21bc6378879b8f421af23bec77d0e1b1e6c386504f8b564136121904b81ea1de23a7c7650e9d1c263cf87088e8b1d143cf86baa09309fc1674c0999be0bec60447538f3a1d4a3d2c3cd00820f8a359c7a50d661da428c504787160ee2822c6ef20871e7c3a25041841e089281fc067012140f61358273048a024281dc56107fe0f5a81cc2fb0ac600d411350378ac2100c2d65035a06a042c07e8e10a06b36d40828dd4a06704ac0b640d38312143c10640cf819e0024069502ba05614620fec1d902f207f2818c1d901ba07fa817c38d09f240b628d902b877640a63b5876d0e6508260ef82088d6b1ad437443cb89be135c105417583ae146422c81e882df05bc00581748793085c01f85810626098411e409987960d9c1e440978132001c04b502780960f7a354c6bd0d4f001435486a6a04b172420b5023814a0332810c51b203f1a3480ec7af0ecd1b5e3ce86d6a03715d41ee50198432097412850178ac6089280ac5890b5d404e3178670a0230e341dd500f8256065a38ec78f0e3940361e68217009a008a805d0070b59402613f82a48da31e843684bdb97ba2f6c2795007a0061dea802c583009a0f823a0c7650e81400e3d086f0a0030d0c4b34fff82563ff6024831902e11be63c182250d631ac437c40ab83c602aa3aec78f0eb93fc611580228dcb3fc43724ffb8bb60b527cfc7670a351d367cf874c9ff316941284ff78432094a7fac12b03213e062828f809fe70e940f94ff18f621d9a0a9c16502a6008a0afc14f02be008a7f7c27f05a907ce28381f29fdb055c0114feb873e0f1a7f4c73d0d9b1e6c3664fe383ba3f8a39fc1490e7e1b4e3c786d28f131e6c3c44fe78f421cea7f2c6dd0ed11d667ca87688eaf1db43ac46b58d6a1d5a7f1c39f03e93f863a087650ded3f7e1ce8fc68eb71cec3d0875a9fbb1c543ce86de9fb706240e94fd98e761e843bd4fd783be078c0774f878a7a3e1c3c24fd58e2a1e743d44fd384fe0b427e8c6b70f553f3e05685cf1f8d3f363d787a29f970e741e0434f869e3e2a7e4c21b043a0e127e3c27f05553f160328093001203ba7e1cfaf07713f0639686dd8f4e1b727dfcfaf076d3ef611483a105493eee075820a9f7304cc10447138f4e1c4a7dbc3cf07a213ca7dac43f091d3ece13f83a107093ec60eb850103d13ebe7ca872c9f5b0e8c7d5c1591ef93ea606e88ee9f4f0b9c19e4fa58a0219fa7d1c16103a93e862bf83e28ee31bbc07ac79f0df503ce079801101e91cd63dd83b70d731ae439a46a58d4a1dc429e4f9d9f3a1a327cfc7910f6d3e763db87078f221c1a7cdc12b00453e660ef820a9f2f110423b4f958f4e1e927c9c72b1f231ec43724f8f8f721bb63b686ec8f5f1ec43d74f8d815a0aaa7c5c39b07813e261d082a69f0f1e7c3b84f8587763e0e3d787b10e553e061d281f49eff0e2c0eb82d9077602d439981eb0d6f1adc37041f383ba056c0f94f7d83ba07ca7bdc1d709f60e2c0f44f7983b207f27bbc3470779) (ReplayFast.packedGroup 6 0x47862b79188a3bf232406e88c2a3bb15dc8edc03f04754556028810100e9104e0d591870de201f21b2c12b037e010c8aa42958072465c7f0849c82ff083c35e86bb2006410c82083e9052a0a34199817f06ca1a9c20980a09f3701ac7cd51d98b32090a8ebd189020e41428eac6c300f904b609682f0a23701b488d4ffd88da3ff2870c06b21c2066a8e9c02b020e41448d751d180ae01ea8e7c58f22a1473603c86c30f02423a8e5c3b301322a52876d0ed0939447e2bb804d223d44ce22d9132a3933f9c8e3c02d234547162c190ca8f4301b43d051c38b1e16b28e0c39f078146fe0148405215946f6022823a84430bec11051bb8ada0c0403a91b98de2089a8cdc049233544362b7910ca36f143c7cc434b87660d2a8dac06f00fd46ce0248581063208f28d8c04707bd46be2b19188a34f160c8d351ada20601f28d5d10300f146a639683b8a27716341fe802b0ac64692881c6c32275402e2b1858920164622843d087004e014488151a7809a0f8a8d2d08700f1405636187812029468e2b083d6a34311ac813519f8ade41041459078a33b15d48654471809611c285ac25922d516562ca90b4a337098c2bb9199862208f28cbc2fd0ada089a8cac56f07ad464e03c905904854646037916aa31f01a404a518d87ea16aa81fc1c3207d462e0328115014643328c4c031052e41028c3c03705f6089a8c2c03f04ca428a803d0070b5d45d601c83ef22ea089a3bec2e30efa16ba8c1c4d7093146061d08fc6a2ff061409a517d856e29fa8bdc067038202528bcc06922d545de2bb823aa2eb400c3bd908ea2e700e42b790ad05f645c63a186b1044d45be3178478a2db402c3af516b8b3e01fa8b4c5830479459e49b88cf02f623ba8b2c2d9118d458e1b982aaa2c3160c11d515f80ce0704047515d8ac6402a8add03922b3400c3bd85a8a2af0104049515588da05c28a9c28b214145462b185aca21b00e41ec8227089e4432825c58f209543fe02a90fea29f43348a6c019032d43362cc806301ea4334121511b859a168c7fb47a1859a1e82233d11b2269118e2338462a1fb018487e514b8a321b1c3b45149850e15628a3c135004545161d483c6a28718bc2394fe98ace026c019829b01723fa41eb514186d607d289fc3a70789412e82590faa27b1de4847513b8f0216ba81bcfe70ef640da3a7c74f0b5d44e60aa8134a26f157c2d65135806640ea899c56b07b144c60be817914bd44be0be83e8a25b25ac551817b144944ae02091298aea0f82893c39f1ef944961758134a23f13341f14e07a23e381a2d8c3e107be15fc23b45af8b6214dc2d751238a1a081a890c129005e026c353511f88423a52238c4711f4139f6196832f1cf9447635786fea2373f64857504ba09642ba812c0a5204944668578561006e1dec7f383d8a1f7016c87d50f38b1e090a3a7c74f0f0142be2b085aaa14f0a3c17a86aca09f19d43078672a09b15ec1f0502f8b7a194432e86190ab11e562c5860d0b521e5431250178176008a7ddc50d1f313e9e34f80988f6314140f847a789c211da3d0c5a3049d1e7e2b0908e8da715742d440058da600120bac4fb02e91e761fe90a68f231a6481747778b1e413a3bac58f20991db62c785ae8ed701bc807476587f243ca3b1c05521811d861e690ae8ebf083c80b41e983ae07a20ffc1d903fd088e10782228443083c1104227841e089a0f5c1d703d507b60eb81ec83cf075c0f3474986863e9a0fdc1d903f5090e10882428e6f0eac7dd46e38e6e1b8a394c76d0ed51b663b686d884fb1ca413e46c58e521b12357c7650d5d1c8e3b2874881431e4405046cf8f221b3a38ac79d0e291b1e3d386c68d5b1e9c35647038f621c0a38cc7b10e311b2e3d086ca8d471e7c351453d8eee14f2390c7750a7913563b184d48e071d7c26a46c78ec213521b2c72306c91ab6390836484fb1c0c13e40a18d8e0282002c6ad00091aae35580048d471a8c00246af8d5e0012869c1dd21a541a62829068a13312f484c509b8392426a864c3fb2191423610b908ca0af086482b44438cee110a112c569044904ce1e8813281a7077c0695025879e4092813c3cd204d3f2e1d38fcaa0370f3480d4f8183ba3e0209ac1e10269186633b8618849f0864127424d8432093220bc3cf082d07be0ee81ee83e307740f841f783ba07da11fc217047d08f610b823c8473085c11c423b842e08ea125c21904950f7e1e683de8b9b19e42e642f1843a0bc2226c3d1089908de10b8236840f077c103420d83be0832102c1df04093e961cc8fa487c30f341f043dd879a0f7288bc06f1ff140660379018a00b0f3480251158306008a845c40321150abe307864085530aa41b582aea22704dc0e7475b893a1d6c25d511182d6006406447258af6432a370c6e106ca1db4392510f80d2094610c85a304a1443617981708e031ca4380510b89b21252826c211202a0ae4826504f84220ae482751098082428a845c037206e3f648455107a09616b2882c00901e13fe610c8ff88ea31e9c3a8508b8ac242b2097c12f09e511be237908aa20703ec03c510180de094a87fc029035a01ea87ec48707d142d610890b4a1f7163c86050f9814a13ca87bc5610b1216aa87ac10700f143ce2af908ea1e33f6484750878d8a421c2d550efa10e1b12876c73b00f543760e290dca1d7)) (q (ReplayFast.packedGroup 6 0x2da41b682ab03c6077c11c870f81f203ba11cc04903c6078480682b1004a077c02b877d0472348414d82e30e161c3c3c386c321ce01d45fa819d033e427c60e4d2187e22e5211cc1e303c2403403c86bd0d7e3f9c38682e305362e545bc8567237e44cc5ce8bad047219745d0477d85622ea467b829b14ea096469284070ef92fa60128ba5170a320c08382e30e161c3c3c386c321ce31d40258be91a42015c03a4d2183c2077c0ce819f03223042662c0550b2932960f181df1a5d31fe07b8bda980331641b6837f0556300414d85e5156d30060f181df01ee10a45ba4ba598024b0c5d24c01852e0a6c63f4bc397860aec15b8ca8978713c427384df09da2f0c15c8bda97af078c0ef80f696d30db41bf82ab16d233145c68bd718da0a7442f4bd786da0dfc15581e103c6085c8068bd7004632d445283ef07e233041328b5497af07840f18ca496d32da41b6837f05564b140f081e318020a6414d8b85042e40340118b9517ae2e64683c3eb11492f5e14d81e303c20a645c2900d172a2e241bf837517ae0b3c5ba82b710e92f5e031859917ae2d1c01683f119e7078c0ef80f71fae0ac407c9192994b08ec10b8545004530061b6837f0556217e0f081e310be21740114bd782323f5a5b4c36d06fe0aac96281e103c62da4011854717ae0f846794bd7994a085c63f8ba523c21bbc07a81e303be16640318bd696d30db41bf82ab258a32945d281e303be0f3467980330b32018c5b48c7f052e15bc8208d070ddd2da665280630b320f3467980330a8a078c0ef823b047e3004690826516d2041c1f880790d76341e07a8bd7a182090c85f8bd6980332941e68cf300660fbc2b08c011a0e1d041eb4d0780c616640f181df0dfe1e0487d8243231a2f5c1588d071a5f04640764c01879a33cc1f785a7194a018c0198b6904e2041c188831300f2300469786bd1fce44ca962c1e103c6086401183cd0a8a4b145d28cf300664b2c63f823b04ae09645b48d21020e101c02b858d234b15848d252cb852e217a962d2c50532217a964c5f519dd4b1e8ac875ea58b15141e692c50536217a962c1e103ba2e545c285670476095412b825917222d1c5d0802d080e015c2c685ab0ef61e047f386c307b201ec227819d035605b45bc52c385322e1211cc1e303c240345ca8589043208e4011854504760fbc21482570b562dd45a38781005a015c3618079223303e47eb423983c607848068b95004a00fc0248b4716f2101c88c85ab08b61e045d686c30b024b0c0d58b9104aa08e2961c1e303be01f48aa80f901de2dd211cc31304714b060b0835303a14afe1af85bf03a2012413952bd8d3213e47e18680a5770ce41dc92b98e361cba95bc5070152028c279836f03e94ad627d8fd4a2df05a48b752b3831a063c01152b186324a3a957c28505a94aa613b80db25514ab62878189040d4aae287818904114aa616d82c78bca0b1a953c4fb25363f9428c52a588664a8e27d929b25433f9428d529f83fe4a763728518a5171304945529b872a02d40f552999e9e0fc46ca4dad88020ffc6d64f5f9eae36442068f5ea52f02b406a81208b8f171c20b52958986492a949c50b098614b2948c15906414a3e2c0823e85af16fc33942d385ae0dcc169528d82b6434a93dc3a324f54a2e0ad8474a51314147d652879f061a2a942c69b0a5d4a0e1d382d0a503188c182527f889204d293ec3a7073e0d7434f83c4a4e718ec93947a980da092a3a9c7530f5149ee0ac81eea4f304dc9155277874e0d3a93ac06f1fe949ce0c0868f1f1e07ea7fdc0d51ff549c61a883c4a4df01bc12551ef8a0647ba936c62324893fb6046835f03a604740ea812b00d603847f6526b811a0d7c934c5bf04e5499e27e867ea4cb133c29752638bb61a323a9c75308b949862eb85d50ab1497e264924aa40f1a74903525d8726188c33f525b8eae123a91cc3a5018a07bc0a58157010202348309238a22705dc88952558186495292cc4cf2495495e114831aa4ab02f4011525388720492928c57b07c5493e7d78680a49b0cf4837d06f0d15492e34d9222a493058423b52478a0a3e047be8043017e052c011524587261d3433f52438e361ba2920c57f07c148fe2828f7ca4770e9491d523d888a04d23aac6e30ea948ee28291e6a47303140f782ab054a055c91bc57d047948d61cc85010b9e1a02919c159063d48c6114831ca45f0e74900522d8882125a915c61b063d48a606281eea44f1a7490c522586ba3e9a911c4390a6507b628081eca443142c262852ea43f058418f521d80da008a90dc08504e548661ae8098a42f1a741e352158f561ca428a521381ba07ea901c63b05ce480a8fac3ab23e948463458f8f03fd07b617383930c46051c18287170e2a1adc3d481ed0d0602b42e782aaa41f17943464fd5827e07a23a6cfd5060910ae346874d085548361bc82a6a4171a7c903520982ce3df2903c3510131481628584c30a5d480e83a868ea4030e9c1e351ff8a0a449a8fec63b0d1547ee34f91f6a3df142c8f751f9828e07b28fbc4c923e547d60738fbaa3e7140c29751f186b202628f7c4bd0a5d47b607382d4849b167c12647578eae1ee28f5c6330d1547a620b84f2a3cf03140fa46d58dba1b528f2c04b20993f8e2828fe2a3c714140fa46eb8d9e1baa3a2c05507f6166403d874507d1) (ReplayFast.packedGroup 6 0xb4407b8429179d0f5695880b116be015c29c8c3d210e2e643c383d506fe07841b681e304321a9c1528e95052e1c3412e8cd3106e1afc01183cd19ce0fc45ad46bf80ae1afc02583f119cd20de6698bf9258608e611c82208e1b3a5414b821903c2139c27681e3106e008c38690191ff2127c6108d13091a29da386ce95052e015c1b6837b19a61afc5fa865d1a1e0c74365c2fd14dd1afe14b807923ae1af42b7900319ce088496246a7987a4ac43c383d50b3e14dc1bf837504b2093c8c982d48a7307840f18b51201a4692058c0b10a6e107c5b64537987a000c3c392b10bda0f52058c3f7187a4ac43c383d50162000c09ec41f259502c6058813d06da0dfc10f82a515a104f661e92b10f0e0f540018537083e04f229bc057256202c40138c3d210e1e1c1ea800300f2107c35e86bf0d961c34643853904b214da29cd2b1187a078c0ef890121c6047a29bc5ed09e20dfc273837509be13b40f181df05a231fa058c6a70d7a30f414b92b100061e1c1ea8057083e02c409ec5ed190502c620f8fe70516009c27881e103ba139c26f84ed03c640342f68cf707ae14dc29c856b1a6610845a38bdb180633cc654825913a202c409e46a780ae30f401392b1210e01e21eac1e103ba078c0ef8ba116ca340c013908707ee015c966829718f6085c8068cef141a228445280b1004601245ff813d0d7a01dc0ce819f239904f67f386a7027a0f52966cba116ca340c843805707ee009c0f081dd03c64b3463d8217201a33bc5068ad1114a008c024823317fe2c4409f814700ee1cec1ea52cd80ae0fdc01381e303be107c03c91d71a4a1af429b86cb190e2f4c67980f7059a3282965c5ed1751416603c90590b294b262f68002a58b012c5fc52c397f206ac66950eb80aa43ac2ca52b18f0e1df462851cda13e309a5ebc2d117ad4696013802d172940561f88c4496b715bc8eb4b518056009c5c24b4780924ac23c3c003168e17c40018b470b8a1e1c1bf81e106da078c5a8857b201a0a942ec4b5196a2101c2068ce696a32d7c1ff8b5a968f1e1c1fe9015187a2d1c5b68b510b12158c8ac91aea02b1e1c0f081e3201a0ff41f78b5a979710a45e54787987a2d340f181df202a421c8d280270f0e163402b913b1d2a107c2108c83177e33cc07b82cd18d1300689d8c748f0f009c84385a703c2078c0ef900d239a339c20f842119ee2f2c3c38c0088cf163423351a5a10e07840f192c30b1a015c8068b95005a4692843c10d020e2e6280acb4d187a40540838b80a02b000c2f890872586009c02b913b00f2405464152c3970a44ee02b913aa10f000c2f881e103c640349618b95175200b484390f6a587078c0f0900d258633dc8e6c58d23994b0e0f181e1201a162462291cd804e421c8575193824a3f5a88ccb6d083e2d7a3bbc0630eed421e3c086c31a5d401e80391ae9fd3015c1f44d2f80ae01e2690c5610ac632d40268c6c99ff162c2d64cb984660a9260ec3ff08cd301e02b8bfb836201ea5f4cbc7085233225b4c429178d15262a485d88efb17ec001453d8d6214f2387c41f19711be665c8421178d08e63788074816f1df41124003987a31545b4836d06fe0aac11c80030e1e301c27684df008200f423a80b705361be456b8be9183a2fea5f4c45718991be627684df008200f423a829b17d233ac37c8ce702162b4456b890d0966021c4bc46f9a59215a42c683f90df1321e04d80fd017130761f68ad0980f000c5a6470f86da0dfc1558b6900062d3405b8041188a010401e803f05361c3c1b6837b15a20fbc5ff865d0646301a387cad10e1e2de61f78c508e1f010401f803d0cba07744f0836d09be0dec276832308f62b0c0a38ad6816f00945a38041007e00f45ca8ba5170a02dc5d0870f0cba2de45ca84df09da2e7423a845715ad1c3e5bc8b85172a0db426f837b09da2eb4191847b0e1d02de2b3875f20061dec1f7908e80072e0411c8b69004a041c0018057016e1bcc5e98bd705620b346508599048633cc37e83f1200633bc112804d18f51bce02b855d07fa473205bc057020e0a6c012809b183a321c677804d009631ec5ff820f044a1bbc37986f70d461b3436180b7027201d2643c10707e23fa260ec55d07fa16348434c0199de325c02a858f19e51df637b86c323a1000e14d823916d200941b6837f05560dec3be821f0ad2000c600805723ae0fc41fb8ce71a1e012c1918bf906022b0a600c5f50471000e2b491890de61b34083829b004a02e400191d70bea19745fac3f707f633fa3bec23905362da41b6837f055607840f1877d180230748068049045e301c0ee89e11586137c2768bf5028e2b5c32e847497eb2fd432e8ad1080a2fea603c4df03ba13b423d8ac313c22b5c3118147180d307603882690cbe321c33d85f3191d300614d836d06fe0aac53a477d84721df40f181df0f0f0b3407b477d8472041c14d80710bea0db41bf82ab023e2432387c45b06022b1211cc37f06ea300416a82b116d20db415581e303be08e438780250efa1e1c5a38041007e2e545d28b850ace0b8c820870ba0061c2a3c3c29b05c61c2c3c3900321ce08945f4cbe9009a01045a84be996b600fc63a477d97522db414d8a750112243211ccc0105622da40128239174a2fa42b490410de61c34171837f06ea446416a423986fe0dd460082d105aa))) (q (q (ReplayFast.packedGroup 6 0x15c0f081df0d7a1d1c03c807b020206742c683e908fe3f5c0c98bb5033e2eda3a0c045008e077406780f90e822dd635e8d2e8e832df4600470f98aa07740f180570e1e1d0403c86bd0d86400c3c08b7501a234848474b7598aa0a2c151875f18d91d060ee81e316e91c3e0ee81e301f21c3c01280ca8e1f03e40ee81e3019603e43a044f18fae1c3c07c84f120ca00943a0c1dd008e011465a8c6d019e0a2c3af86f70e82468a278c0f909e2139c26f84ed02022e345ed90651723001c7eb4b8d8b1a07745c69065019e00940238045051631d42b1916c971b00b487b8b898ef62df67f391a28e1f1f5c3878b7d18aa07740f1805700f21af43618fe720061e045c48b91171a1d7c14580d09723011c0228cf7232a320a5c4cc550852107c87b913b1712011c0228c00971307740f18b890196034408b82a31d292df610c8c5503c207740f18025005a00ac5c68429171201b401183cd16fa30025c6c1dd03c62df46414b8983ba078c5be8bbe96eb00945c4470f8fae0dfc1ba82d116ea3324214870f178d2e260158c6d16fb0a8c068470f83be1c3c08b80f296eb2dd43eb8c5900aa07740f1859502921bfc14586c300f200940684b758fae31540ee81e3227631a4151804501a11f5e62a8003027a001c0278b7500da1f5c5ff8b7d1712009c03c86c30f0241345eb4b7d80062dd403687d718aa2ffc5d0806b179e009c5c68b7d17622ea43bb832d0abe2e443248bac979f163c001804f000e04f462a80790d761b0c07a878121e62f3c15c904d215e32d25e7c003009e04f403c86bd000e315482691c919ed2e86001804f027a33045d08ca11a4a009c82c47d798aa17140018b7500d601b40278007027a2f3c5e987d705622fd4001804f16ea01b40358c0317422e245d8858d21e6183c07a8bad0ef244da601c003009e04f401380790d7603d40018b7500da013c62890f3186d2f4e0018b7500da005400b807118aa15642be8bff04da2a7a5e7c5a11762009c5e78ca1184e0cdc6954bcf87fa46aa5d8cb7d17120cdc5d847d796ea31542f8807103be1f5a5bacbcf18aa2f4c0138b75085210845d485f117312f4e00183fd009e04f48d547638b321d8a5e7cbd3179e31525ffc003000e2fd61fe83f1209a33ba5ebcca1195243dc64b4bcf8852108469285f11a052d7e3c786248a7314e45af4bcb8376023a5cacfd7170b04540014b81800e00ec0014b7980061be603286f896db19a418f4b65808e41925adc37f06da07740f180cb019e01141534b51823600ec0494b47a0a2410243ac31108ed216628083990d0121167c983b88faf0494079477d94fe03745124539884214e2385c72d07691c1634a86808d7f1c14398453989e2139c26f84ed179e107c5ed43c3895a05ec61142e3a35e1c2c1714149857243942ca4005800a05221bdc1a7090e1d1209ec003187a2e0407e8107177601945a640b1807215bc3eb91e0800704f4001836d06fe02c41e1803f054a17c4386837b187a0dd45c08c590d7e0b4412f88a10a711afe01f8c33052e32945dd80fd05761afa29ccc51170230cc8058c588a6f14dc1f7877c8a6f33bc1fc8cea8787000c09e85fb1702078c0f085390046000c058813d0e1a0dec61e836d06ea21142f885fd10ea096c12b83c310b214dc14b8c7b18e2323c1f783b3111d21663c3885890eb0dfc1ba82d1194a2f0c43a484583c6078429c8023000602c409e870d06f630f41bf836d06ea0a9412b8b47108a17c41688cf7194a2f2a5a3c5f106fe0dd41688d25194a10a45e9484586fe0dd42f882d1194a2f0c1f788708a73000c058813d187a0dfc1ba82190be20b446528bc310e50dee29c8c3d06fe0db41bd8217054a20d429b83ef10850dee1b6837f0162211401f82a506f630f45a38b81188a0a5c5bc8a72968f00fc619484583c60784011837b108a22865bc8c448efb0fb468b453998a20dee3be813d800620dc1bd813d0bda340a09ec13d106e168c03f80b1027a086429c837b19ce15845cc8c3d04ae3a548c490030ef6119e1f7879e86f702c409e82190a7230f45c0837b04be095c2338cef18f600cc14b856f20820fac3ebcfe107ad119e1fa8467200e31d2358d15d235d0dee45083f503c6078409e821906f6008c61e88370f422e0408581210fad0dee61e88a1027a02c410c8539106e1e845c0837f06da00fc1528b47226a1d0c35891af06f52d1e01f853714e52286001813d106e17b43d0842117a5217e1f58ad08a6f14dc5ca48379892107c62c478798ca0ecc620470d8af601041f046bf920e0224536453983c2078c1e68041004504f609e83d5989210845dd437b88422efa09ec53906da0dfc1ea82a5189202c461e8003027a1a9c964837b0d7e0fd41f58cee8d7f042c35f893301122a7a35fc1e103c61afc011437b83c2078c020802306f61afe42d829718650dee1b6837b07ea0fcc9288c7b1a2e11a423582971a522ffc191830110a51a9e1bf837517ad04f65c48b850d4e04f45d046a78b32018c0f181df07ea473c3bc80f5217e090a29cc3d51892000c1e68539172a2e245c283eb0b3200e420f8ba90bda2e84857877b1fce40ea29cc36d06fe0f5415283cd001e312461e885f1a0e14de14b8c7487ab312405881e303c2085c01f8023201a341c62240b186fe0dd40f181df256202c429b8d0b07aa) (ReplayFast.packedGroup 6 0x3f447d251c98466419a854cf99014642a28ddcc030dcd093e037824ea35705440b18022a34b414453351a39f2607fa8cac61b0c5e44d433f5193a0221cac7c89030a3230de41b5837f221946364da818112c546261bc836b0639461e0748022a2fb05340114fb984123ee40cb517582fa39aa8b8c2ed0c311e7601481ab0f39459e18e831f009208ea8b0c34712fd457630d862f0cfe3e9427e8a1aa293140450b513785d6008a89ac4fd167d44ce373913314150cce19981faa2671b74699512d848a03ac169512185be29e288cc2d121fe0b52879cf7d21e607d2886cfc922920e125dac0d91769441e16e82df157943fe036807ea1e7010c06650e983ea3df40219078a1cb3f041de5035a06a373c75b80ff1c15438e0848dcea1830bb41c250bf81ae07fa695cd2b064542be06d80d9149142b642281fca15308247cc806b01e1429616e8a868c27184c2ac508d80d2092a184c3090709421e0b381f6a0bb0b7480841538a0e054a82cc6b90771415630d8478a0a303640ff504b8dba40ee39683baa03b1eb435c83baa00f0a0c2e64c51874631427f0c1811ef13f560b084789f530d1c7594d338a024a6a697c27f1f1134ae1bc82ac9a5314fc3204d259a16180a690c5a10c81345e1d18f7c9a270e8411a8d0f84fe0a9a685c5e70bd21562683cbbf2471340e01a91ba99ef163c85d4cf383ba4ada677c38d25792fee02a8bfa980f0fec60340b7806202da675c56f22e9339e2c6918c99a709648c84cc987fe412a660c57f07b92f5e2838bd6997b11049454cb5874648ca654c3911fa9329601391d099430e849184c9b881e43fa110c0350441325e0189194991f00dc85641db80b64302050c1db014109f6109827c972b13345ca4b6987322da2641c039232931fe03191d898f713f492e4c75806e44ca636c1bd24e931561d291e698a3141c904406180c242a2626c3a91f751cde0ef873698830e7c0f9491d8afa247261ec04d22c130de13291dc986701348464c239f221ebc6114c2787524aaa611c68b1ef218cc0bb849898431434265852e9833401439282a482a73df40fa80a302a530560b281f698070e6428086dd1f2a07a493c8fa4980313f40a0839903d12ffe1c482df07692fe67c887af17eb3de45f4c3310d152f6e34b851897af059c5e9c62f08ed2f3e1d29246978f2eec2ac867705da3eca5e1c2eb17012efe062927a9777091c2f48fd28c2305641a983210636184417585590bd22e025cfc4fb0a312e765cf8b9d09e52ede1b98367054d2ed60ff86eb02252ec61d181f2800b026c0178004975b05ec7bc4ba98a322e8680e868a9733128c7da4b9589ae13845c6c62f24912e161bc836904520a9a5c0c2d105aa028c90e4b7d8742483418e4b7987420d54114920d24612da628081ea96ab08a413949378bca2be248ec045054608fa460c02b0ac61e72435c05521e520ee7f3900322191a9e034825f21d114e6033812b0376065a278d10704850f0e035819a86eb13c45a683c306ea14de0328b8486eb315429c83750e1a0f5662283ed18990dd61e18b810a720dd4001883b07a90dd61bf84e706ea13b40ef806900ce020c04082cf092e29fc89688c118310f0e29c8c5509ce13b44358003027a019c24b86a70786306465e8537090e24da1e1c53910d6000c09e837500d20dfc03282cf07861a9c27384ed00ce125c62a81df0a6e230447f808522cd230660a82b7176d14de38685368787139c2768067092e077c48b88f9123a23a404283c311911a9e435800309ce13b429c8067092e31542f686a7000601941ba806906fe0b3c09e8bc3122e0f9c48e486d8ade21b2435cb8120c91df62b7803910d51be60488093039209aa29cc4f1169a14e437c8c4908422e545dd46f980ca2eec46085390df20dd4034837f00ca0b3c033804f170207740f181df16d21df45aa8083019604f25b4cc5507de0fd46738c9b184215ec3d28725042243ec2358b990dfa44845fc4b558efa020c450cfa9122d14e65c0853918aa0dfc1ba870d10762df4001806900ca0b3c5aa88a118792d560328bba914301a44508c3722fa0adc0418916918314e4628486d80722302435d133060245c241dc11b20c91e1e01c856f20811a9e664806516d114e62d98c550bda17e42fd84f10a72000c3538b5520ca00ec88c46a78d4e2fa4353837f06ea0b4400181e106da078c88c8bc300760f1c41d82670f0e21ac4368022907707840f188391076008a5aad11900060dfc1ba811504be0b54127453998aa17b42fd85f909e2001c5bc906516aa01a4036853896ab2e3437c8b54971b0dfc1ba82d1223201945e1836d06ea020c1e386690f0e29f25bccc550bda0dd42fd84f106fe04f45a6806500d20b3c5bc8bc320aa24625bec0f920ca04f25bac01720b923061eb8fe1208120de3eb81ab214a1bda278cc5509e223042fd8836918313c42f68c54882715bc20947d78ade461a3a0c7411196050446d4741828e050c46044f189e20ff462844f189e23142387c10100f113c63eb8c5509e21c3c3a08025005a00ac0ee81e301a20a8c3928c748e8307740f1874116ea03e40654b7596ea1d0402b80790d7a400c62a81dd03c6034414582a30ebe17c474a4b75821a2dd47f38b7d234631125bec72518a91d063a080450086001c14580c316fa400c3af8c3296fb)) (q (ReplayFast.packedGroup 6 0x8240358f98a5cf0e840b180c703dd4b9604792e3007a07ba75fc7a31d431ebc8fe42c39d42382c1618ebea5c700ec04752e180ce06422dac5b50ab14b7e01d8090a5bb427c033808ea5b71a2c19b8ea2a5b347f40c08832861b0c341c252d7826e0742924c0731651491e0338196a32b00ec152472f8e5e07fa89ac00b032d40f61d483c09c430b5488782ce9bdf01a403f4d139bde35dc07d8e2097af09cc135885180d2094a397cf8f0d191c162eb8d1284f7491c13f8705013a03e413d82291f7a031c1aa85bf207909ee9238705013a4b1434a838d013a0ee4395872d0e5e3e443d78f950dae498c427885112e609fc07c91fd03fa2ac451683ab05aa44642d9863f17ae2a9492480730cce09ea5ebc27f07422f5c83991350466461a13dd19512e619c425081b9026e09ea89ac2a70b9e44d434052d5818e0a927dac4a71f694b4e0bc833ca48f491c11487050742027407c83550b7e48e413980690122031c01e8fbd06f20c6a968c38d25a1421e2839086a5a31a541dd92cf8e564b363d7920e97af11045eb5247813a4294962838d076a1cac3d78695241e2a1a40dc07315491c16966827f248e0e8404e838d0e0a1a5496782a70452206c96291a8a59f0e342e791490d021eb435c894f868e0ee2382c38d04fe0e844a789730a0208a47de82a7015a173c5b486e30f5a1c12966d24705ba2bfa965c0971ab54b2634a8ec2a48f491c95ec3551555491e34a8ec3013a1a4495e872d1f2a1b741c692c9248e3acc09b8fb1256d4b2675992c5868e25ca961c2eb02560c6a95ec3bd07760e2c95bc347129d1a261c6867e86c70d8c3445291898e06240e752798b9e349293ac62f02c20c82933c62d04620c828d2c79b20a14456117831a9f5708bc1904adf86e60ab204ec3570139206e1c6912123c2275a1e5c04708e9043e82c87ba813b1a5440d809d021e0e3407c911507963eac16f8a3b0b7e0b9406c92110c6618ec57084c720262b7c3384fab81f2043c04e881b222a0f2c34a838d07761cac3968f910f5e3e548fe85bf20a21a2c5358633098e404c3388fab14d10f2e0ac83cb011608bc0ea92910cba09ca88ac695071a03e489083bb0e561cb47c88f95222a469256fcadf1f57186c93343cb87460eac93d8fab20f20f2a919c5bf0c1148ae395915d9f2241425e1c3711785206e34a881a90673e3c7bc481b813a206c41982df15b520ce1c683bb0e5a3e548ae838d07761cb436e872b0f5e47f4419868b0c6616fc26386709037027440d4ffb8dba0b7c81d49f58b7e180a419d2791439206e89089f4813b1a5404e4611843a44da04ec10f013a056413f83a1071a2aac1148fbd248e4a44153831b018e1e8c3d685790baa08741b887af0d7218441dc8bf923fa20cc95588be90331a347fd81fe813b09fc1d0838d013a08a47de82a7015a173c2ea85d706ea452434087a30f561eb435b86b916d20ee440d881917f22f1c1d589c8813b0ac41c689d7013a47841dc87b30dce47f4558922b17ea28b2915c4c7031248763458633093548367e88b68a3c33e5436e850116d21a0405685cf230142be27a8fac93cf19e41418384821f1a5457f810f220e0e341dd872d1f2a03e44f39115215e441c1c683bb0e563e440ff92a9147544561d1927b1f56135c27a867f0c3632d4948837123c1279e0879107071a0eec39686dd0e563e444f390bf24e9279e06d9115021e441c1c683bb0e5a1b7490681371f62279a906c38d07761cb47ca915d0e561ebc8fe87310d9e1b7490689e7a552279a906c5bf0a0234cc3408ae10b9e062426381d10ce201c431981130d1210b48e8c5db0c094456087910713eb0e341dd872d0dba29e469989d6821f1a540878afe85cb1e8c3d682c197f24162087c38d05ba40443968f95021e056413dd2471555043e16e90110e5a3e5439587af021e0e84145838d222a035c4fa882f0a020b947d2868104f60b042b286890ba618dc31c8f86a22b0b74808872d0dba1cac7c8838d222a04dc7d8920ca22b0b74808872d1f2a0e343958f91243a19fc30d91d1248e1ebc07c92bd098e48ca087c10f15fd286e0c39114821f043c06a83a1071a0b74808872d1f2a286c0ac8fab09ae13d47cc867f06e248aa50dc2dd20221cb436e872b0f5e043c06a838d256e04dc7d891fd255a2872087ca1b15fe0e847d584f524f6031c05f80ad02b20e3416e90110e5a1cc47ca86cf0cfe491c087861b00e232d40e5821d05d6061c42880229437286c57f409d8a020e84145872d05ca1b747ca8b691f4a1a0404e856504f9286e1c682dd20221cb436e8f95256e04dc0b08fb1143613f48ae86810b9e2de44eb52b785ba40443968f950e561ebc1d0838d01f2491c8ae91d1063e0dc495b92bda3fa2ac295bc0d30312131c0e892b180ca024a923c3a10452491a4fac9c901ae27d2945c2350c5a0c8293ccd3315c149d651d8d33139149760c1923ca49310ec304524786360c845c2861b0b9e19f291cc5bf045209aa919c1d5039e019c04952318982110484a521d8a0248360ff89c8a4131404340427d8b8609f43c685d285cb1cb439581d718060b9438f436386c60afc19d51e79f2a1a028f0cf99008a41e27d9c1e105d63eca8eec501073247340f451d98c5a19c28c3c0eb230d4746119815d0641473e135806904e52f0e1bc8bc2a39b) (q (ReplayFast.packedGroup 6 0xa929d0c91d04e54e7e1c68680a73b011c83c474d8e9a4e3a9cdc63d088e12526bccd7707f235e29ccc63d0c7e49829cbc09d25bd4e561598338a72712fc31852d38dd21c6c969539184ee0e3c3565145873e4512969c2e7068a4b4a9c7c3930d054e3629f857d2635124e2a58492a7171b9c3898304a7130d1418250e58692439465452b985ce0ee495c833a9f634adc7d85387845a0aa22dac5bb0b694e161af93838b7e09c29afc39126be498a9c0c01b002a03b23c6c019002603c2380c7010f190cf61a2833ca6ff173c154537d99520b9c370537b8722498c7ee92808c2f185c22482f0a6f3112c30c53778c9a4dda95dc2e725750abe33982af0ce94dde32c8618a6eb11d423b862b07c14dce82c868ca5770d0c95d53718cee0bbc1c2536f8032002c06548199f221ebc40c536d8c4613f40a1924486070d14181536b874e41aa976d2ed2421029e05382aaa6973ec47d2813726954da69318fd118f54d6e287935aa0b30e6482c536786924c0465453658456022c13950598f661eec95e9058a6c7085c10c826aa6c308b4318535f828e44d2835c39d20d54d760be9070a6b712fc858535987524d5e1ce83c6a6ab13340e8535385261c7a9a7c1471b7d4a3e135928f04e1079e7ee81e6a23b018c88e8c7ea69b1a4429a534b8c364c3a888c04322214af61cc92bca51f00fc94750718c7641c48fe533f854e011499cc5770479110e3138442a64709fc7e787b30dce2062976c6330ce54af636e8f951f620bfc7d25281828e4a0287fc59f21fd4ade1808fa4a4f318ac33a5263872213fc0a381e89f9f0e6428086dd1f2a2da47e78680a3d71ebc8f552498b3a19028b4c04d22d1490e0c0833d24863de28b0c06501e144d67ee8304a26718ac2ac51218a020e649768b689f53006c00680ca9d230f441e6847297ff0114021831a9787124475c48678206356a431c09d226a033229ec00702d90d36819933284f70c7c024831c836b0b54168806d20c5027600880070199009695e9353036a0d3413d809d178600949a9853d1d660b7c597453d965e0d1c4d740258756219c4318865159e45849a5933f071a0ee42ee85e10e5616fc3d78ecb23fa1a2c57086370a1e3e6410480e9256600941178e910ebe158c29e4bc3813a4d4c13d912126a902769a9809c94774ccc01f831a836b06d41a08bc304f60d548908a3b14ce0d0454e922b17fd28ee13d8acf14760e3491583b497870d440dac27b24c64d4c0da8a3b14b23ea44b141b584f6498c9a9935722664d640da827b26b20e5c8998c5103b22f0c0bc81fd0dce1ba47c886ed0dae1cac3dc868b24924c4c59752498c663e541cb82df166616fc27e86810cfe0a4430d86ad0ce20cac2509249036d2f0e4d1934d1d664c4c5fc872a836b0e5c9a79337267205e42df869118a20d3434a81fd16661b9c37486ed09fa3e5436b87b924f219b433a863309421a3c2ed8bc3026e49240da4bc3a6460e8c0f78bc3063d44ce9ac935b256e3acc9a682df226607f295bcbf90db634cc95b8a0aa6b74d6c9a74fa985be3ea29adc1fd0d2a44ca9accacf22c225fc9a5838d21594d5e13d93532242498c9aaceb3258b4b1454e5353869a0e6c82f5263a4c6027604e8b2ea4c7498c1d1905f0699498e13d9263069e0d3413d83a724c702745678a5924c6282a9a8c4230d194d3e34a89a2a69b268c16f897ea6971a545675121a2422a729a4c17d02f229aa9a3c5db01aa0b4a9a2c6eb03f54d0e36b86e8a68301bc169533f959e45841c6933d8d2a4cee087868ca6731a5444f53378d2a227299ac21b04320b42999c31b264a08ea998c06520c54cbe12382d2a61318ec3475263a34a34ca13ac7af24c607647c887af03fe0cd406a871f04ea0b52981c81b00de0b3a93cc5bf0c3618b431492790d050cd634583351ef1430633b90c0a20f010c022832090370b5412882ce869b09ec883930326120d341aa881aa597001c078481b81f24b2c40d8972a6074c2404e83531539441e1a89308869b4c0c1a69106a22b0e8c0b19114a2c3458456753299f064c62993c33103694c661c483baa6134c64993930926514cb645a88b700454cae31d91fd094e10fc0be925a82cf18bc2838166a37b4c948de831aa6534c9c13d93190d221a748839011159d4c9e13d93190d3a441c57a809d1f522632992c31b0b020c7a98cd31904f6026488392d1264940469679010a64b026459753238746058c190804503dd4c6613d8099220e4b2457a5107a20e4c6457a416782ce4c3a990c2930d594c7e37486d703654c763dc868ea63709ac13980691fed4c6616e82db159d4c5e3d7868aa62b05747d553138d2a0eea988c06b03210d8e3d7871906c61c7a14fc277053d4c3e25f8f96a61b143c1065249a492268a985cfaf1f494c2634892a89f170ea47c546a98d5201ea8e6d1cd1a654c1e2df860aa60b0ea41a752ed8dc64bb2194c3290e3d4c0e54382db14f1473e05f91cf00454c067e083b88dab1b540dc52fd89fe4bf297fc4ff07164bf60a081e8a5f7019403482cea14b429454e52f9874208cc96a5195874208cc8ca43c587520f1297bc4e3017e02aa13dc27b240e2cba97ac3991f6145c6223863d0c5245c2419c8330d194bce758832f1da14bc6263849aa3c30e648f052ef9f2207f2976c7ad0d054bae06582a4a5d3) (ReplayFast.packedGroup 6 0x373c21c85f10bea033c6ec83fd288e04046db8ad105be0b6c6da82cd1f4e2bb26dbcddb02020ff45688db704aa1e846da4db78532446c6db544787fa24ca98ec6970d153dce34e8351227d13c62c784f09ee340c42f286ed26393d9e34b8f1b97b640a41dc4f19873a3f3a733c0d908664f2a732c72d0e6636ce36e8f950e5236a60ba8fa49af714341d482088de30a64378447d80ce00f423e4d6f8b7e192c328943b288e399c02580411e321914329804d0642011c6d485fb055235bc7328db31b6235ec17e829914dd39961fd80571ee63d0c7328e01020e340a6d4cda907f60fdc7b34da99b520fcc6ce4f199e3236a40d78d529e3306c40d58e649adf35bc1fd8f1a9ccf19443259437288e512c01d85fb007e0aa43228653007a0c8432884792876192c78c944d1ee20bec17e8e669ee32a3c53782991ee151367a183ed1e71512e328864b1eb9512603690b49ebb51246d483f11eb951261f683fb1b21511e328864b2252511677a86fb87da3b7a170c0630572165437d82e0a86f50dc7ae83eb1ecd50de1f994369e333c6478d5443907e0d0c41e544180ca024287ac02721e950fe0158078a87b015403c47998b321e62a1dc64b0ca63b42a1cc3ed1e8950de1f68f56a86b0a641115433868e25aaa18d04b1ef550be35b8f7aa85b4a1c9894f7587da35d27b8cf711ee91d6e22a875a8a7b004c29e4f719ee211547b0542b9b4236a433d8da4a85313842974f1987da3c62a13c17911d93e5e28184bd1f2d34ae1d082291a551e6e97a879b1ef15096654879b17594d76173935ca8470e3428d87670ed21dbc3d78f950d721a2c33f83b90c66186c1a08670a8430d0c1db475398f6188c3a95315872207a291cc3552471301e0158c06a4bb0d4c98a43c5873e0f120a7c14f24b9452627c91489843140c61052b587224ad29bcc2ef26f10dfe1bf83750b9e0db4155417f80c605fa8a7c06b229d467e01c919e97034cd45c0502f8b6e40ba95fc08b257d507e1d191ab0c220c8aa0ed41d164a12c44cd541d896a12bc4cf517f871645fa9b8c1e126e1407e80f8518a8372a542548a9aa833506425a84b1154150664b784af12d5505e238831aa82b0e5c33f5413872a07aaa08d40d1156128c45451e7871a479a93ac35724e9503e008800701a1503625484af117145fe98081ea9f1b05348bf4c0398062da41bc8f8ca80b11c48c453f58022001c06446e58dca146a9e7c6db0dba3e443b481ff020a146a07dc0fb279e350c0838db49a27344ca028d49020e36ea9ded3f527794f5e25a84af1355445e88b849490cf219c9eb8d43021a3842144c2890b994dde1769376a817502c55084a31545502e25784a91559501e7ac9406a8130e2c81654079b0e0fbc6cf540581fa040469f54039742146aa00c15903a94ffe00c800b01994fde10b93f6a3930e8415391c9055544e68028478a20f441c83350878746421a222c44522714ef69de88cea7fb46ac7be53fb815a4fe61c581ea9eb30ff41f88f58a7ef086c1535313871a4c4a9fac4b5095e234a9f9c4b1166d4fc68839078a7df05dc24d53ed8b9e0dd28bfc44922fd4fae16e8ab6a7d34fa44ee82dd13b14fa616f82db13d54f9e80283dd204e15fc19045738ae615dc18e53e5a1c60f7a837c57507c50cfe837833ea7c74f8c4cf84ab16614f8e25884a3134135fe27d84f7142534ee69d8d73021635fa871c3a302c6011c0f74dd59baa438a9f0c3a30c220c7c18e821723554f7e1c683b8a7bb05dc4764f63842e3d8a9edc3e1001a15629eccbff01a144e61759138a2ff0bac8bf45498a7e15229cec31127394f5e4338101020a358241cc83905b220d2664ceb91dc23a9c7768e1319923b528bec04322f93d8e10c82689b273d8c1fe8d92a7ab003406853d38af60f729e8c03d22fa02529e7c10101fa34e294ec18111d91b963728f7890cf382c4338eb691db4a747bc430f816a270a184c30f0611239e47388ec9bab4f3c6ea81071ac14f3e085810d1a71438e75b90e31ab54f0e48c82d912194eee16d8af294e34eec538539da00a0c4c23c5137a73a11d2756cfc9226e0e1253ec2bb056e3ab2476ca31147e0b6c4764a7194fa4f0c5384f2585760adc79253bba77e4eea9e6c06b00ca074280ec38d203a1a22511c8e514460b7450f48e7a79a28bc16e88e6a79b0b6416f88e8a797146c37281fea793009c08386f2a78f21140ff53c5886a2bda9e1c2db11f94f0626c8134a7774eec47c53bf85be0b7453653bd896224d24bac2dd05be25d28a6c01122994eee16c88f6a267141c62a46278c4e44ca9bfc08d024548261cc86dd1f2a2da490480ad26fd4ee62208c22a76f0b9c9c84cbd8a0e32f241bc02d106d1bc603d86f120810f0e0378ff681db03b41e1534981da4c428c6d34923194ed654983431539499e1aa9266a5ab08ac96a53b38a0e11d29d8c0c702ae07ba07dcdcf1ab603ec70552cb80124b2a9d7c1c104114eb6004800701dd03b600c801301d9184e7db861309e508fe11f804903a90bc630a82f0a3f30e448fc53ab86be074a8fcc4ff23f14ea6125908d00de072a39ac73523f93efe1c683431f7e31ea90fc62f243d4e9e0c09070a74b062c03281d2a68706cc9a181faa6470e741d39322982b141c1d280c7182942c628790b0a63f05e498f8f78a6bf0b9c9af53a38092))))) (q (q (q (ReplayFast.packedGroup 6 0x3c94019809b042244725a5c3ed172e2f3464c8cb717ee00bc04d8211056e447248ec249007e025426e84eb0f1645a45c691a68f171e2c1f683eb1a011e2e67483f319d91db6124838106de08dc11e857d05551d2e85190df02691c8e855846c8c8f1e2c3068b5e88db437c0e4831e86cb13e4a1142499a4e09245a743198bca2bca189c41f16de168c33c84210bd60b345a5424984920c4c12c8c5284930ff42d7836506260c646dc8249187e0ff42c6877920863fa423f87810d86015c2368027238a2e0a236c07b00f206740d581a5020e47145bd900f16fd0d961898319009a095465991c5209a2e4c9e48cd886330ff402b831304aa1db418c8cb319a2337c1b2822f0452119c01687810d8601e407c810702022e4c83c8bc886330ff418c802d1712119a1b2c5810cee18c422784671fb2301218cc76d19f60c640ce81b1035606946768bf7183e11b47ff43198eda33ec1fe858d00ae0c641b28fe886331d2c39186c50f0201ec65290bb00522e5c67a8bf7063224721b2c47f0eda33ec18983fd00ae191c60f8b7719fa43246768bab172e16bc3c086c300f600a45fb831906c92eae1fe910319492dde33b87838b4a1902323c48700c233b43238cfc8edb311c3b683fd238d1db62af83fd21e10c4e61c8d27169e2ddc07a87790dfa3f9c6f88de1175640143c1867706261604318844f0eda30162b08407218d1db6676840f0ed92eae8028de10cc22ddc07a87791be21e0e2c787830b512dde6f883fd1be237845bb8bab19ee1db25d5c02d17552dde6f88b77180a326c67bc0551bc237c45bb8c3f0f021b0c87a87792086165487d886b05622f345cb80a319ee0cdc60f806b0f32433423f80f9218a01e40148bf699ef33e433c8dbb19f9326e6f88b77180a30ce0168b88980b1e0c8e14bab8ac219dc18985810c62113c1ec8fd923852dde61f80551be2163c6f0859518662ddc686810d17560c4c1888d35180a157c0148bdd8b5643bca1e4bab80aa165487d8bdd220643d403e8bab123a34b467b877920861e640be8c2d00d6015448e80a31a5a403467b812b0f023014361802900f12dde6f885af1be2378402a90fb186636e42d0886b0562440c6fc833721ea1de48218799193611fc1aa8df11bc2098c6fd8de716ee37ac6474dfb984a37ac5bf4de784c6349c272837700d643848628de701f242a46ea4de780f200a46f38bfd1bd724746f54df980aa43d45ef8d151766043403c807d005206746058311123a3c0467b877920861e6423f817d186201ac8074c3380aa16546fc87810d8643d46fd8de107020dbc2f891c505560d546194c9b8f3211fc2c790fd193643246188c0b17be01ac8624dfb8b06432c5d54df98b5e37c66f0826318a537ae333860a9bd3041c0a44de7804e00a45bd4de5804e042403c4de19a4e4e0a6e4c695285936f668c83fd16c5100e2018ced07fe3402204c3f919a9100e201840919d1303e6218c0f065a30e2693cd271b9236f26e8c63f092937266e483ef188d37361fa83ef19d1372601f858307c1371e1f783f919d9370e1fc8c4e9b7b09946294d279b8e09946de80f504ae328c661904300c631fc3cc85950562370c23f90b91a4d371e2c68dbd187e371c6e48dc3208603d42ca86771b9a19042d08c5a9b9b11fc1f44dc384c2370a6e4c2571871371e12b8063187137160318c9c9b87310c1978c629b7b09943bc85af18a536ee2d085ea9b7319e433b8217079a160c2ac43d38aca11541e94db78e1a346a647cc9f197e43ec5e847838ac2157c67d47718b32076c3b88786897717d425d8439289912ee6db8439019e12ec69c44cb80c613c225dc439019e373c2fa85f10bee12ec26580651b761e0c6478e031bd237e42b08db91b89323e067878300ca36ec2ae8dbd1bd637ec2c6806309e216ac158877b0ef203c47f39043001202446478db91c01323e64790fd1b8606ec6e44dbd8aba033c3c18dbd1b9a3716067858f0b561de46e390430b1e01948668009012207046eb90fd1b89371e06780991ba20ecc5914dbd8aba033c3c18dbd1b7301942c685ab0ef243340048db89b7b019406794511bc200fc6dcc4cf01211e0e0328dbb1b721e0c1f78de48f0736f42c7855d07de1e0c6e34de3853241026e3c06518fe0ac40788009012240fc0e48dc7065a37c26dec3ef07f237d26ddd00500820f841ef9157289602442bf850304d60714a1484769b730fbc1fc8df9289637fa265c4bb0872033c6e785f1099636e46f1804107c236f42ad8de90b1a36ea6f1c3ef1ba536f62ae858d07de0fe46e98dbd1bce36ee3c190fa9b730fbc1fc8db91b7636f602084c907bd132e21c80cf0996158ca28805b1bc636f2a28cde91bc70a6456844cba8a237a46de8de300b640142b08df880b7016c26554519b6a157402e8dcd09970adc27844bb8872033c6e785f50be217dca2794511b96163406785630b561dec3bf8fe70eba2b4414c8c8300d214442658df91bfe01041ef8091089e067425d545187f201a41f784cb1bea01041f091570afe096c33a544f80d200fc12b80928997132c0208dd2899701a404884cb07be374aa25c0410122132c1ef4db78872033c6e78db70872033c2fa85f100ae512ca2789331bb637342ae84f105b62b42a27c4390bea51360678dd8a8970ff46ec54478afe3e5a6dbc439019e) (ReplayFast.packedGroup 6 0x3c121e7c8a500670f340194021879a2294010803380660f6c1e783d507d631221edc3ef07d6378462943cf827200cc1e783d107b6148c290852709e5148e1f58de117550f6e1e783d10a4614a42794139806636e41f68c491de900ce66183cd188e3b7c62283f319f23b52010c8a50a9a0f346e28de100423b4c76b83fd07f2357c76a80331a6a14743b486dd1f2a4bd47d288590c3604e40e481c31d8a39b41968ea51bde0f3401088a51b8a378476b83f91a6a14743b486dd25ea0ff46af8ed51da600cc7ca88591f4a186c09c81c91d8a070c736832d1d4a0bfc09b82571d6a4824190829b10a904e62e7802f026e02b41e68017001e024404a81191d6a383c14d805d01361b341ed86af027604e43f98d2b0fd50f6e108820f07b51b3637f86f721f646bc1edcea504ae3a4a019c021079a22946e28de11dae0fe476a83fd1abe3b4c00b800f16d2374c36e86e302361da43d690d7012214747d28e3b03921f7c17f8ec4804322946e28de1002e0fc41f683ef1dc63bb46b28de31d960084056811b16d2435c36e86e31c821da43d6851d1f4a0bfc3ef4021914a0fbc6e28de11dc60fb477683f11aca378c7658021002e003c00e8dd900661b3486b903f01223904739819d025237ac67692bd0e7e0f6a366c8a51b8a37841f78dd91dfa3b8c75d86cd0536379a366c8a507de37146f083f11aca3b8c08c8e151d76376401983ed0042005c007801d190e1b3439e83db1bd71da428e932c87b73e546768fa50ad60f6a6f3c5fd1ded378e00b800f0392024404a811b0232098412d8ebb1bb2385474c8ea9052e1dc26f0cde1001e0fc41f68de31dea35ac6b786691e163b446f390a3066239da6f3c25f25e5378e6f083ed0cc617fc7704de1879a3b7c2ff8ed29b8b22941e68db91b76198c1f583f31da936ee1e683eb07ea3b5a6dcc3cd07d63b7a69ac021002e003c00e932c99ef33dc97a4d27842608543564c6587363dca624cc651892312c67c8eea9a3319947634cc399fa330c1e685230a52311c6228fb699fb0f347694cf98a4e14847db488d87360f1a3efc7df004a223267bcfd110b133b636e8f9525ea116c7d24cdb8c3604dc8ee4c658a563194295851f0a4a319c7db4cd79d421d9a665d20d10b1115e22a845723b9330e1e68ede995702b4890482983fa20a2619c40718651bc62b486f0994b17ec1544ca3828604fc4e94a8f951e27340a08966993701a486e4c2980a630a264cd043225d2d1e02b802b168d30a601581a500f5307e7b1883e97ef116c63a82ff0e7d2f761cf920097a314342974bcd9d72358c0808e128493159c1244bab97563bb41fa8ee09797121c2428e7488b3116471d84551c85116622c84571db52f262108e1a977315a46f14bab87e60fe477143d980720f625cbc5a50ce12e4e1cc8fc310b12e36317831e9713107c6654b7f8b1e04345ee4b6f866e318a1e9cb6f07a52dee0338bca96df3f9c3bd90ba893b40dc24e424980660f5a0a4c14904922a7a5b6c06922be046440d908c96bf11fc29c476d8d2a1db25aec057005206ac03d491d9542188c54548758016001c0cb476d8d262a723a5c049233111de1b78377078111b662d842917790526236874b049245a48d3814908ee436c5a783fb189d1d2e0a48723969e0fc4623447786de13741be84eb0c5e2db423b446d88da314a2cdc3fd07de2d72236c149069f0ff45a741c787ea0ff45b041498492071c8b4803f26720524033806907921db408d8097188e0fbc1f68d1903920d3a1e4cdcd0e45071e0a481c7200a373400b86790cee085c3918577046b16cc2ac41c784920e041b781c7012e046c11a83ef188e30f438682aa846b0524032806900ce071c124809702360e0400b86790cee0dbc10b8235185230dc2bb82ab0ab21c342ce859b183e0fb42368669184908d633c8677042e08d46518bc50aee15642cd8429195508d633c8677042e08d45ea85770ab2167419b8bde846b19e433b821718a615dc2ac859b0852316a0e3c14900ce01a411a83f907de0f241a0874b065a0dbc1be8c25038e307a3a5c36f06fa327c64c81c7838e1d2a1e4c36f06fa0f240e481c719a21d2e855831e879313742758dc70812469c1e48874846b0524032806700d208d4629859d0b360d5c236c46d185a10a45dc446d88da2f141968bc888db11b464a8331195d11b6214832d19b50d3e6148ca3065a335a11ac377070205240328069059e020400b82490cf219dc10b85590aee08d4661834f14e1052601f824907020dbc04a8149079a151411d823d0e962d44155846d1b8e17ec68c83ed19e111b604a836f06fa11b432e8c5307de0f34623474b86de0df43c58dcd08da1974391ccf107d634120a4c249007e024c04a838109de0dbc1be874b1696052448e872322d105262778381049200fc049874b1696006404a836f06fa085c3c590df0392052492a91bd046d0526124803f012a13bc1c080930e962d2c3c581c921be373407c86790cee0dbc1be8217015603843b687a914764c94145855902920fac62341499a0a32ec64e8dc50b3605246864b4b96a20464055474b849200fc04a80930cf20e04277867706de13941bb84dd06fa13ac10b8023024e1d2c48e8b5102321db49e88135038228ec992881b055615649d4870d1b8e2d2c68c8cbf173a33b45e88c9f0b36)) (q (ReplayFast.packedGroup 6 0x76434b868d003a22ac40784890916311445484f7084e452a00ec01d00430084416401d8272005c45b801d0ece1a5c3b786b9071a2fe41dc401d801e007426684c7002e22dc09c869709f234aa2a6c2df263100860108dfb001d0f46219902c8043003c2a683d1002e22dc34988151a561d9c3d78021102d153644f84a1001e005c45b83d10d2613e428c87670ed21ebc7ca87eb0a9a199c32c86631b761fcc45c8c7b23fa221a3f9c017001e3eb493d8cb509ae0dc47cc811708751fae0078017116e1a4c1e891fd11551f9e27b87cd89461fba3dfc4f7174214522a9c51b079f45743b3400f801e43c400bc89f098622ca007c3cf00421efc250801d101e1efc250800f1d22154c3df400f8c361efc250801d0ff6003c27c8ebb1e4a1eb2007c7bf0942008400b87f7101a12ac258889b112e059c748887b0c360e4c27c867f0f561ca428d800f002e1f323dfc139001e1f9c3f987be8fcf1f9c3f5882985be31223f5c7eb0fe713e441447e79b721dbc35c87f3129e1f9a3f9c7690ede3e5435c8f2f09f20e3434486810772186c2e7834316f21fca6dcc4f917b5312627c8fc094fb4b343b348a589f62f6c81490469127039c1d58fee90e30e1c1a483b88fff179480f4517875647b2019c50f07b5003e00b88930ffe003c01988b70d26007474984f90942145a414cf2f17b504e600b88928067005c4498033001f003c45b80170271003e0078017201e1fec27c8e930a361d9c7c88828801f003c2878017201e22ac7b984f90fdf18ec5d4400f83be144400b800f07b6403c43888a509f2179462d901f1f6e141c2a9454d9b72374a161c0d5058515161d38fd2858729f41614017a44e440c00b43cd818a0a9200bc3cd116e1fbc74980170a9a151434e8c491fee0a2c1d7800f1e763db41708f228fdf151434e83cd116e4d6427c8c49085a146c3b38f910f5e1fbc6e98828989348bc2a248a5989222da2a9c4a1003a41222a2c69d001e154c2a285d90c060264452866900393e7e1ad9268878b1a741e248b9a3fa22e240cc8191f3d1fbe90787ee9c233b942148e10a2070f34878c693116d43763598680a18f1eac39490bb89f242ae219851a9fb31a748a24ea58bca036c2154c498d263122391c1491d2a0a6465d43cd8d3e0f3237dc3811fb10f361e6889f0a4a42ea1e6c89f0e46147c26786fb079a2292391c00f2156227a1e6c3cd0e463a947db50bb801e42ae3048669013141962648170879f0f3c45b488f83fe04141dd40338d2a00ca09cc139111d3ffe27e843f02861d4a007d06521563ffc45b86a1113e10e4292851f001e3edc1bb836f078d42ae7ff88b720ca1a842a9854d215648bc2f550aba0ca154c2a285d91ffe22dc350889f0c1619a47d35065a0ca224a459c8b307ce2292846cebd07663b32832cfff116e04e634d88a50d2a04e27ffc6931d263ffa824c8a909621fea820c69d17b940f60469384a06f0d748e050158d2e4082807c697111d4036288843a9fff176c27c902087b7039c1ed4fd982920a9a6d6cdad1ebd3a961e68ea49fab0e5414d81ea9fa305241c0836f054d3a462838e909f830e348154bad908a2eb27b9cf730ff536ee6dd83cd1da60fbc7714f73895622aa7acc4fb2811374e1e68dd31dbd379e1d28de6902b13ec27b88149b0b0ff46c246d5a5fa050436a4f4f8d32008228bc5171e5f1dbc792c6b9129d3b6e27c8ebb8d321a22752d015169911ee26b847a9d33194c30547cd88661f32749c42f1149380e0c8849a9c0318bc2668fd49bcf03147e34c4582b613346f343d187a2131c3aac50f18891176931875508b937fe3118e429bf7133444f4df982f238a222cc4591c7d37c67e6868c9bd70e6c1a8903c971b0dc45c64de7879a0f449d94de387e235926f0cfc103d1253e1c6894e9bb30ea49384dd39bc20fbc77e4dc58f4631ea40bd1fd102d34d63b48f9518f534aea08851899fb18cc98e4ced84ca08f2273c4e70a5d003e00b800f20ca000a624c021101d227e00e88a4904f18c433a47df8a16125a293c3591f4d007600e85270d3a486437dc017001e14d404a46cd875246da00ec6cd0fbe0f3400e889f095212bc25a889b112e1fdc65e880d0d26008200ec6cd18921b3467687df07f20fb437d8527002e003c1e683d1003a125c21c809301221f340c4882701de03642df8e2499db142c624c3e7113531160c4849690930e9c82446fb8fbe0fb43ef83f319f91b3636686910fbe0fcc37d88491bc23112424c7df07f21bec36683cd0bfe3b5a37dc3ed0fbd1b363ef884919da312436686fa99f33b141d98eb48d9b149c00b90dd001e45ec04987df079a197c329843908f2126c3664ced8fbe149c37d826718930fb41e683f91dad1bee62487df079a1bea661c50d0a0a14ba624c7df18920f34643c3ed1d8931261d983cd07da3ad2424c7df07da0f34a1b87df0a4e31146248849001e005c29387df079a45ec86e865f0ca6126c23c85330d99312662283cd04ce212642483b307e63cba622c3cd07f20fcc7a74849879a0fcca1c47df909216fc3ef48bf85321e1a45ec3ab2555215626b8f7c8fbf0f3476a83ef1dd91cfe1f88f308e7b0fec7ac46e387da0fe46c446cda81a22fc25288bc8a4f0f3429386af87f60fb46af4527879a148e76a83f11ac51486263909687b70eac7cc43d5883e) (ReplayFast.packedGroup 6 0x217441c8c1e90bb510c6594235801e19dc33c82348b6b003c7b185b48e5f3354668840516b116c60a4836f06fa16c207bcc5300b6319c0a4836f06fa03dc2d8c657063903de633805b18a603dc331912b001e0dbc33b872f029219e41c084dd0bf217fc2dc85bf0b660a9c2d8847d0ab215e47be801b27a903de633805b0c9603da3c5c34721591cbe331872e8e7700f4033812b032e42640b8472f85e6195c2d7803d09ba13ac325872f037604ac0b8912b08e51cbe17980f68e4705246598c6f05fa333207bc00f09ca0ddc104836f0782052433c83810cee17cc2fc85ff0b7216fc2d99119054e37bc2ac8b75003603dc70388ab113e510c64a45af829216bc6398c8905fe2faa2d8c78b158116be60482fd06022fca2bcc1490af231bc5c7829d198d13c6034825f21bd10ae2cf825f1bdd0c4e0a48c8b05f6302a166cc970e76379202dc05b116e314a02dc5b100b5083e02a943e81db024401e81f680b730fc1078c6700b6196c33383d30b5e371c020858d029213bc27284dd09d60fe463c8c9f0b521dec3bc900301ea46bc63f8c8f173a0ac4032831280c3052463c82991b6e371a02dcc3f041e016c45b8c670b1a0524272837709d6196c327866707a61254166877b0ef2400c07a904300c22dcc6578c8b1a3e43ec63f91af21fa2f7c1588bb31862046485480ec80c313ac2728495085613ac2728495059a1dec3bc9003208603d403084f1193e323c61281190382453a278c149090a165c5518799009e0d7c635889b235e2e2a215c14904da2d8c2428aa2841f30fc02d842d116e319c0a4864f09e216c45a98b73041e158c2c585af0cb6199c8478b7116c61dec3bc860d090a410c3b983e900ba1774208842a8b630ff4633864f0cce052461a8c63189e158c86490b719fd16be1fc885e89e3193c12d8c9b09e216bc04b81c918c6313c5f38c470b16422a2d7c25b00d22d44278838106ee04642d79057020a199c6e345af8bee0b52278c00f04b6326c0348219070213bc1bb837d09d601048ab8b6d1696451a265d3910e590f4e0a485630abe3222166d1c30b5a162c657405b987e0f4c1668041209a016a24ec50122fd041645c8c5b18a6402c5c1405b87a60b3402085af020a132c02d825b193602540e4849c899701042728377275e02447cc800f0082100c33c867709ca0ddc073811501be15e410483e110b62ad429f92b30bca17ac56a86410c7634da02dc5af116e0f4c45c840307020ddc02d82b105a20b3c2ed80d509e20a646918ca70ac6132a278c72f1465016e45b83d3059a22e408285af0082100c2d884f10842016a2d8c3130af22b42278cbd5178a2f642b1829900c613c400b8a32820b16bc45b82cd11720e04272837700d2019c032820d059e221c0418bbd00b60414450405b9a0a32742b1805a8b5f319c45b86671755127626e84eb0b610c4e2728377022a2172166c3d3080622dc63381490aba12741898e9518fa2d4c2068a730c0a09b421082cd17810c4e0a48723038e29cc13685af0ef6400c3af802b06262d82454c58d22a11c8e6828d2316ce04342b486f387ee2d1a2aec1490aba1c942f786f31d2a107c64246f3852e2e8c5cd8b49021a44ea2aec1490e461e1c086855d190244ec691455d801e1e1c0868579008e052414c8c7d081a1574673858d00ae1bcc3bc8781083e00a436188a908422fac03e8bc101460b34136884319323e6c60942cd8cf2168c16685ea8f0f05245a9829916d51c8e3918d088af305242bc88b3190115e614c8297174d127620186790af61762201c14907020dbc15287250df50f4e45b8c5307a6319c0a486790f0e3a5467480390bde34342c48a8f080617642bc8d11093a29b2547c1491d2a33a401c828b0ebe400c3bd8dcd21ed29b63338d008f0f0f4c6338c470bde316c3c388b9829230d23c3c58907fe158433c91510ef6400c3c3828b0bb215e41ec8c5c90bf199c5b1485d81224ebc83d43d3916e319c1e98cf10806052463b8cf505320e041b782a715a1100e333840287a722dc63381491172159c5b7858510ba217c1e98e950e4600e496343d390be05241ff8a6d19120f4c3338c7890bf05241c0836f054e31f4682829910bd2176007814907020dbc15386790cee161c2ac8a8f18fa0a6442e4a8f8b162a3c4514b6f8cb6319a547c3ff0806195468a4a6d8ace00e414c916c9173342469183ff0cb6003c69181490cf219dc2c28d311172161c2c785590432329a45cc149190200e424e86671a3522de3328c6691670a6c5c3489f96de30b444f8c2a91572e2465d48a98292321414c8d2c913f0ae414c8a6c87b300e47f3900307b2188c113489b82364b7a44bc0fd05c5221e53f8017144921ee01e806703760242416c38b09f607ac36e93cf2075205e1a48bac902b41747c990be901f003c15582a701463fc2406c37906d60c6a171c29705c51fee00780c1202d1fde7358d5d033e38e23f9c0bb02d51fae6518a8e8917122c3f58aaf09562ab23f5c4b1094e2ac2245c96f12e6128c4b84021a7c6008209cc00b213900865998b35094e268a00ec15924ad005e9078f8f2061003e0108767003a005c45b81390d2e003c245880f188a22a427b85190942227a245c139002e3d3c45b4021802e22dc09c8f4f001e04e400b88b70f5e4c743198f9100423de40bb92f103fe))) (q (q (ReplayFast.packedGroup 6 0x3c9fe45b5801e4f822d6c00f283d166e00786108b2f003c756458b801e45f22c3c00f2355161600786268af3003c50d455d801e4e622adc00f239d15660079186896f003c886446d801e46420a9c00f02a510260078b808807003c5e343d9801e2f3a1e9c00f24c10f260078d0a852b003c692426f801e4aca0afc00f02bd093e00792548497003c7f64235801e341a113c00f205d071e0079060820b003c2ac4023801e008a07bc4011905016e08c92b0809f00fc676400180b6013c0008c671872310c197864d18c5017627c90dc809f03dc2d3805b0292017413981c7020a093c2d1804f14fe179462d410581ee169c02d814900ba09cc02781c709ca0ddc125806d041a221a02ec04f038e03dc2d38069046a0174113810520fa11b211ac069009e03dc2d38227020a226c62d841f189504160828c3e80bb01a4046824a809f052402d800118ce196402780f7046a319c07b80010cb20f4c32685f70bfa01742d4877b2006052461f8c35286a315a11ac3f51895071e007800118ce196407b86790cee08d4137829520b6071c61f434f887e0ba627e8752852b03dc63380010c9a017402d836f0cb20f4c0a4837d063a16a43bd8fe7052a166c5458c5d188e188c60283d916a50a56633805b06ee0dbc0a4837d0002196418e8381052a16bc235804b07c614fc88c429581ee0d3c545426f801e0ddc11a837d0002319c32c8219070213ac03490df221e0b541379109008204d486a809284df0dbc034800121be016c2d7814906fa0c7463380f70b4e09bc2fe83c9151509be1b780f70b4e05241c082a70c0a2d442bc8ac2838f169c0a4838106de17bc2fb82a70b0a071c2ae8a72846b003c633805b01ee000412286770cf2086412385590c9a089c02e838106ee0b5411a814906fa0dbc32c831d009e003c07b86770cf208642ac85a70c0a15ec1e48b10846b169c0a482730cb20f4c1b784dd0232435c2d78f7d0bfa16a42c28d0f0ef6010480190890af2088c61a4227a236319c2fb8c4b08422ef2030c04107bd01762c585891a6d013e11a8c348003003c14a840300c209bc10c80f70b4e016c0a486790cee00042c6822705d210242d285590ec2156c2d7908f00961de482190fd1fd20fa46098b53009e0174880812b03762f048c38ff48813003c275814909ca089c10c86790cee125455186710afe416c2ac8c85048e24da174c26f052a0004275814909ca089c02d80f7080601842d3836f06fa0ba43198495162a505c33842e9801e09bc14a800109d60524272822701ee163402d840300c2086412086790cee0dbc1be8c8b0b4a15643b0855b0af60c748478c8110fa2c543bc849702ee44046878ac1067e174417486a4844f052423f848516ee322a000c00f00b603dc137840300c208640a486790cee0dbc272837d09d6158c204857f08e2156418d85870b4a16b424a877b2006000458a8227006a18ec6054001801e03dc2b1805b04de018433b86790432100c204857f0ab2161c2d6877f0eba1de4821877b200605241be836f08e20c6c318844f09d613942d284950c360a541898597090a000455184b70ebe091c27c941515f211de96687a286270c4c6714409801e03dc02d826f080608642d386790cee10242bd8b970ab1102602d80f70ac609bc03085a708123364698858d211e0bf43bd87792006410c338822700020fa423f8b76881305241be836f00b60c7407b856304de0a542018061081216bc2c6908f00961dec3bc87812006410c361822521fa310c007821905fa301c5d78c2f16e201bc09581bb00461fcc048440982920df41b7805b063a03dc03085a70ce218cc20486fb158110260308c6705321a7458393290d150a56201806101ee016c0a484ef09ca13742758c7919aa158c847877b200640e45fe84711a3a0a548cb822300622e743928d1b053232fa201c06101ee22e462382f78ac6423c3bd8fe7190509e609581bb007a20ea030c05b01ee09bc13c861b0292157c1fc8c79052a16348ac85a71b7a052463c822300c232fa13cc40907f234746e3800f029231e42b182190cf219dc2bf84710ab22ff42c3915a84df03dc2da826f07fa0fe45b1426f81ee169c02d81490b6a09bc1b784dd06fa13ac4208477063a0f4c3388a8b0c6616bc39183930d96247430f8473080629cc13c814918e60a648f28cd884f3052417e82f7168a2d4c635858f00aa470c3ba877b0d0e1dcc3dd82790e4d1b2e1e9814919be2dc46448d1d195a00ac8e190ef17f511de07b85a700b605242da826f08ee2a5402d80f70b4e05242da826f0c36310ca19834303aa2a2c09b815923ba273a23bc05b08ed16d607b8dc306ee016c1b783c1029203dc2d3826b152a16d423e8c0e8b6b0e3402d814906de13741be831b1efa2a2c4e785af0a02186c34487ad0b631ae422ac34307710a5666a82fd1a3908d662182fd18b903de6298c6701ee198c33b8c6700b616c432b81490cf20e041b784dd09d616d411a85750ae211cc1538295197e33343918b57196e11542028b12852b13ac26e847302921b2c397829518f2322463b840512391cbe27584dd08e6337c397891c852b1e1c14c8d1b19ea34c420282948f0f29cc53782fd19f6101468e46cb82922d645a987870d962dc211ac6770cf216d42d8814907020dbc1bb85f3046a4cd42fc869d054e) (ReplayFast.packedGroup 6 0x22043ec838d114e1f44264925f0f7a11341a486950772205c39587db0a164ee23ecc7d10a8e003400f855702d62d8431888030fb2202444181410d2a1a6c72347d98fb2050c09f88128fb3390c3118b868f831f243e087d9027e37fa5b0c8a70fa2497c3e487bd0fe61f02226c00d003e1f445b084c902e2130c2828f7d06de155c00f844d03ba155400d882b0a1a47a25b0d24b0f861a6c66148a78a8e00343e88b6109920f8c00f81710aae18c407c801501221a6c10b87f908b601cc3f887f50d2a424222dc2171abe35346ac8d6708b6220a3fcc00d003e05c42a385570c621fe443f88a71743050c6ff4b6181f2003400a80910d5f15542a785470aae184429188430432085c2df826c8a471abc291484d84120eac078483f8852383a385c70b08b1200e3e8880310011f465d387d1042e20f441f8baf100e1a6c4268ba11d3e3b4417d8b60909b133c34d85011dea4da44258c2123de20744268b45090a1a2a5d7c83f174e1f4434d84cf0a0a03e400a801b17a2207407780d91c3920fe5d38695244a20fa5d6c343171d2e9e1af836297430d7c1ae883e8fa31f4492c92250f9513fe1af84fe8fa349643e84b9ba59e0eda3e8c69517361f0c28684cf1742151c00680150d3647dc3e8809307c63d725d0cb9b0f86143426785470aae0d7c34d85bf23ee209a5cec35f17452e6e5ce92590f922e845cd4ba3811a3d8a5cecb9d24b22e861a187c8973b133c5ce92591d92151c00687d107c2321a5cec38d24b21cb47ca872b1f221f247f087db173a1f0428292050d22196c63d92310fb12e767ca86dd24c61f6428191ef0d224d2a5cdc393172f1a541dc4b8fa41246a25c5c63b24852e263ed87c10a0250925c3c7f310252e0e89a92f4867b18ec19e4b81812209b25bbc69516e731ec7d7887096c30bf48ee4ad5a5de1b6a401c7f10fc21fd43f1c62316c11c2e0a081431011190e32183f107ee396a321cd4f07d635422d7cbcb1de6123473843638b7e4d8a198c6ad0e150c4e1c893668603125424b863302ee493215ec313003e00340b6816b16ee42043fa82bd1f9216bc34a8ce50cae4d8c3f242bda1021fd43f0839103ae0b9c189801f001a05b40b583310fc60eac3f6830102ee08041b1872b0e321c7c19c82bd0566387a1b1c69107710c063f68691042e0c043f2836328762f5a1b1c39103ae0b9c10b86431cb20d8c78b87a3256d190e31d8337100638bc0a3935b10010c0610c82171c9a3c340a3830110023c7c32186591e4242c431d88028fc71a443fa87e1072208643f183b9108a1cac3d792da866342043fa83130d2a3b42189c01f001a05b40b58b77002a0cc40c88197110a0ea47e48ad517060d142d78b810fca0cbc5b9831297071fc440481af0282220c25f8c4e95ab007c006816b17cd2216442834506861fd2442c7f1068e21e2198c01f001a05b40b58b770432086c10e888515aa0e1419887f1068e21e41d48df910450cc600f800d02d6086410b83450fca0cc47168e2b065e0bf47198b731c610cc61a287e50432085c19683311c92394417e8b731c9d2b565f7832d17c522160b68b770436087410b888517060cb45c3834506860bec3fa8c1315a92e1e5bb816d110a2e0c197832d0a9e155c3f88809068e06bc0a0887911060ea47388fc9097e19046184b838432086c10e8b810fe20d1c0d08879182e2b525c0c2190436087410b834506860bec3fa8c6b15ab0ea41c2488582da086410b8885065a0cc40d087f105fe0bec3f28f1116e63c4a442c16d0432085c56a8e7905f61fc44118809035e050473f88830992221427d888a95ab085c56a834505fe0bec3f28e7b16e639f256ac16d0fe2208c40481af0282220c2808e71110b1fc425f84c9110a222c3498ad496ef003400a801f03be07740b6816b03222ddc5c087f1104605e46064b81803e00540ef81910432085c5c08c9318e2306c5f88337060233845b98cdc9703086410b8b8105f630441968c6897032fb41968be096ef007c00681dd02d61f94403883d027e0d145f8416d801a007c10e8217063a0c6c317816c96eb003400d80cc96e719149b14b718352358a5b7cb6d1d360a5c75e4b6d853a0a6c7474b6b801a00540488f6296cf220431188ae96c71f8405a87e8867b0b9c19e4b6186864d7a5abc2d5266a15625a9c011000e032a422c8451ef12d46700900524e92d2e12b8dee943700440038a1a969347ec31846c789fa1b1a5a3c3ab1f752d161c587b30f721eec36e86ed0d7207ac0ff80fd07752c5621a851c95ab05ec25588ec951f0eac073820494ff04ac7be4a6d87561e9a50dc50d0af2038c103493788ee31ea0a9cf9925d2054a48ec019002616d245cc4ab173d22de20c841f0d8e1ecc34348b389f62f6a455d247001640fa450c38d249e0eea44fc38b016a3feca09489b89ee1a4c359c6b318f5221e34b8ba890fb0d5c0e7485f87163784823485d8a1a1cda420c5e5204120ee16e92d0902b1a5440a48399f223de23f9c3870a021a549b347a78a1a3eec00782088f0f141490244ff811a075222ec4ff028e11723bac0a30086003a3b0cf990e1f0d9c0fa45d98b8a1762028c0510e1d1d4e7748e1b020635a2397c4f70a31001697a800516d11c8e34d92328df747dc26487a68d97045c83c4627814a105a007c00f1f35184600793da8ba3)) (q (ReplayFast.packedGroup 6 0xe94408838b03ae173c10c821710b22e4c3d187ab06821adc27392f511020bd417d871f05660ad478a85ef1e1d03be2e783751f92086461c8c67057217bc411401b803620d410c821b042e03bc0b6854510b60e744248fd1054a17bc43f416d842e086c1e683e51016209410c821724121ecc37387e081df20d410c821b002a085c077854510b60e744248fd1054a418c30885ef228903be448801b906a03bc0b6801b06822dac423401b843a07940b6800d0436085c00d82e306ce4baa171c21d03ca05b4158821904360b4410b8fa9055217b42f785f11dfa3a7c6ef8eeb02160b8a10ec54f0a8e086410d8557043a20440ee83a527ee19f416884b70bde319a33ec3ab10560e3433e431da3ce1cb20b6c21b042e0f344088807042e086c1e683af110a0d041d0816c81df20d410c821701de0f9418e880706822e8c40e8813104241643f048078716085c5c7431d842e086c1e6880681df03bc18e480587162eb218ec217100e086410d8fa905520a942e7836705a217b418e834117250c769b1884681df0e341d293f70b9e0c7433e834105ca03ba33ec21910090c7618e821904360ee439587af0d1a176c16883ab10550c762e78341063a1ecc7ca80ee863b0d0410c821b0d1a176c16883ab108503be0068015003e087410b801b0cfa4e7c30d84f9063a03bc99643cd874a0f3241ac83501921f2442b487f84323ac410b8e9f01f2045c08a8eeb1ad621fc77e85ed1e0615a4829487f8056158c1fe8b7e90ef0d54077486985ce4e9a432ce190572382215ec2bd019103fe1c58f59077603fc8d1485b874e0af2429c697205904ce2308132909f17c4169484b8d2647f2421c363103920f62548b9e8f97186c3e548238436087462c8c5b0709208690486e6902720f441a84e78742204a26fc4df09cd207e19186610635204e10e8217063a336c18d48098d2a1e2a403cba7100d20161dc872b1f221ebc3f04803868620061c68fc30cfd1ff62e7939e8ff3173c9fb47f19d421caa3e4cba708991f065b787f11bb51136226835506c5113622687c0899713e42aa444d8ff20324226888b100a0d2443287c90f860b9c1f287d910ee0ee461d84ca8ff31f2444087fd09f2086410b83490b7e4d8c1368cef0ff2216c25a8f668ff3173c2a38219001a085c3f8811b022a0f84451860b096a199c66447f196da372c14c8dce8fdb0b9c9b647e9a6160ee23f2c38b26024bfa3f0c1ff268e1a323ecc86505b221da3e8c42d023d1f2e09b8f9687cb086410d83ab07c91f261c3838910a51f0e445880510620e1c85647c18432003400a82170f7b16fc5c0472789621cba385c4f920391556399872921550a767258dc1053a394a064d2070191148e1ad8362866f179406e927281931c2c34e855501921a4c19b9219074e0ea400a801f03221fb422dc1791ced0cde2aa86930e161a7427c80c90752005400f845b0d161a34291921903220e4c10c82e70e4e3c7419b8e848e4f076410c821705720ad478a8e810e4e05e43d687e905321a02291c70b0d3a155427c92190fe221fc25a942688b71c2c34e87b90dda148c3dc86ed0f660764173939108b51c2e34e855509f203241d383a90432085c40f882310420e5c34982e704ee1c2c3d186810bca1a343d99391191a0a64667470b8f5e1c7c3468ccf057232c2357c2e72722190e3d9920e8aab03bc34e8535109d148e90c81fd0fe1116e0fe92190fd111662ed8606819303241b792168193032434e921701320e7c1cd835b243220d400f800d02d6085c403883d0fca04fc71b82991c690f9607382ce81930dd47e484590192003400a9227012903261cf839b06b60864006821b042e006c9b1809907ca195c2fc80c9022a3af47668e9b1d563bfc1678e1705fa0adc43444598432085c423835b04d10f9604c85f9042e376c76680991d362dbc32b885305fa3bfa15ec21b043a0e749fb93ed070903be22687d1001a007c07782bd0a0a449c92f8170857b113434f85350fa2003400f816b07ca0af43f243e58a8e003428184c923f613841f08474857b007c006816b0a8e155c318884b107a328c6ff40ef8a4611343e88547001a005400f8557057a0e7c0b580ef099218c404887f907c6116c1f280730f810f96006801b0192007c0b587f10f7a1f845b1934f100103be00f87d1001a113415e839f02d61a7c2a3855701de14345a491fb0a5e0f9422c87f10fc220040a387d888b31c2c4418813027e1f62077c0150fa2113434f8523001a006c15e839f019202641ad808f08b2190c07780fa88b3113434f809906b6007c3e8800d02d6151c2ab850b240a47bc5a483e5109620f43f28ca308b10af622685230fa2151c0068015003e155c04886af0992130c318817107c61fe40cb845b16ea35ec7f1864300e60af43f84523889a1f442a3800d002a007c10b839d0aaa141491d8f7d02e2132404883e11f3e148c4214555889a1f44006801f02d6155430842bd857a0d6c3f246438fa21f243de8b890f8518461ce800d0436085c00d92ea8aab113434f87d10aaa153c2a3800d002a155c29a924b0872184404a84c90ff2212c41e87e50286190a226c7d1114e11343e5925f0fb71fd443c8547001a007c2ab863102e22e8444a444d8fa2151c006801f0aae2204226863102e21f643fe8143115d1f665b38e42889b) (q (ReplayFast.packedGroup 6 0x119424a417f824e029c12d83fd1ad1049e3588eaf024e35a401484711e0e012c107817f08d649447808667042319ec785417f8052012c779817f1cea31b48da806f0a7e43141f1850f08ca3742107c19d118105fe20781a712d5049e0148577014f1ac475740a18b061d2a014c0291d8100d63bd8588805300a48028e9c8053028470d80291df6391401a80a702fe3c042bd81270ef6400c8d7875f1bba0a2c02386cb0bb20f5477441279ad2049c77d417f9ad23bec01a8bb920061dec093c3fd1151029e77d812720061dec0534127a35e1d7c8a98ddc8143401474e8e45006a02847808bb920061dec0148efb014f158c2c685a88143401474e80b11d5e00a477d8e45006a028415d8f050b460ac42bd83e1000e3fda050c8971bba16342b187251e0245645dc40298052386c05080751dd102860148bc880fb1e243cb40758bea01362148f0480533914026806b00ca01b473a8d691d5e00a41bd820f1de50136722807d1d3a42d475780a100c63bcc8d384691e0e3b04026826504c635a4767802905fe1bbc8ce8ddd020e01d4360871d0cc60d2c785404d80fa3a7402680a11de63b0485a8eaf00c645dc14580a71e0a0f54774919d00b637746f48d68814f3b0402685f3223e19a478580951d9e02646b486ef076625a2050cec100fa3a741108d6918c242d47578e45035a00a402a84a118be318c1bd874507f639d423f848100f61aec07a8cc51e0a05fc02a807b0d7603d463f82b121c2080c10085ed0566084402680d5085a1064053826303aa065c8a78127024a1aa40569025014215c427a84d4814f03d463f82b122ee4ce41d08239219a42a405342398742049406f82a10b2d0886250804d04ca025402792b1234e0d5c4398f050be618bc337407d9c8a1ac47578ec100fa3ba48ce8ddd04723bcc1108d6904be010402d4221852e00d408381ad00ae340c03a8f070d7a400c110865f1d9d08e614b80350d4e35a4083805722d6097476786ef047101f63588eaf1d8215d403e8ef30d4e35a4086916b04ba3b3c377829908d20f7214cce451ad23c1c02b8d0280fb39143588eaf00fa3b0414c8d6904be455a14cc4a100e2043420581ad11fe233c12e81d480fb0a647798ec100fa35a412f85698f420f5203ec0f9085a00d4038840b035a049403e87250d7a3c048018bb8853303e42168ec10d4e35a409287251e0215a414c86f283b7076c76746ef836206ac77990db1c891ac60588ec0883f0a6478042678be23ba2121cddd0e4a3c02107c32d0cd23b3a0edc6691de505fe2fa8ee8816305fc05881db1ad200ac1fb83f107f63ba476e8ef3233a436c6ee8e45020e19a46b48ecf035617d48758f0483b702c40bf859900c6083c76e803907d60fb47748ef30ee2426c76781db0dfa400c8cb82258cba3c1a0edc24303b60cb41588e1b1cea0194882903e841f44ac0bf40b182fe018c1078d6901623ba41338edd0e1a46747808ddd044a1ac4377426782fe083c6b480b11dd21dc4431877d1d9e099c0e08096841f083c37c8ee8841f00ac0bf841f021a3c1410786bd200621fa37cc02b02fe1be43778883977221ae2fd8f008df3018c358c0f50b2a17d4782417f80c63bec2b186f90d6235a40158b7f05ea05fc77446b19df61be42cc80b11dd21ac443546f99df6166410f824107fa0fd41f783f91ad23ba476e8ef30ee221ac02086f9235e01943778e1b01ea076a435cefb043e09046ee817f07fa0fbc1fc8d691dba3bcc3b8803b0df22d4c04e91b10a0e0e942358f7c82ff37742b1859900c6317c4418d690056221407a876310d6386c1588117014603c40358e75193205fc03d48858ac642f2441c563227a108607a918b21f6386a058c5990842386c0588efb0ac6339c358877923163772058c4211c3601940588ddd0076462c08a86ef233e3b7439291571e02099c2b48bb905323b3c01a82231c8a0bf4440c4711e0d02c6058912b1db921fe5dc85ed1e011dc62cc811b0232377470d82970062076c3b886fd1dba400c895875f1df521ce20f84291dd2046470d477d90e639143be91731e0e1974779487384f21d1c5af879890c7218c133909b1de6219624d8bcb1545218e73a885b865a3b3a41bd0fd1ce90b3616688371bba1dd47224857835a069c72287751ce9210e2dc9278906b19bc6b786748e1f081c10284d70e1d20ae016840521d9208e01f918e904304dca1787aa903b0d0c42f481787161cac3968f910dba3de40d181e890273e543444557870e155a405c387102d201e1cd8dd88fab015487a46d3868a4d722c4c5890da519f601e8b7a8c23002c48e457784b6326a10ec3730439013e2bb804e8ba30e649a5455b818e156a2b8d2e91f71100e38284028aaf0d0c95c454f87223ec22a3d14d10c5139e1d185d0896f1a5480e446d870e4aea184c57127190bee1cc928085eb00c48eb42e398a24f92161c14906110ad61ab921e843b0e04236416da4ea30f470040ef8d42451200dc835003605b41ce93f70436085c152821d018a21cc10c80ef07524e0415a85ef0586219215aceb1056e387210ec21b042e0e7415280ad27ee173c10e416d906a086c10b816d27ee3e241d288911102204410b880482db006c41a889102da0d9c10d8217054a02b42e782b510e60b743ea42b58436085c1e6821d999620420b6c87301de) (ReplayFast.packedGroup 6 0x28640880a11122211c1c58217014e0eec39692090f91029e00d828b0f910286423805b00f721dc1b1407985be006a03bcf5f1b5a3dac2038d9c80eb13e445a405b8d264cda02bc4f9242a31ea02ac2e70d59014e2198eea80a313e434c88a0809b110425e8498807308b46874037871a1e2a018c6090b8a182a015c69b2409009e09480590d45003e0138efb001e3b741f7802a805b2154104402b805635a40078edd004e3bec619800f1dba009c3cf8efa805700b40158eaf00d200c486f8e451d82009c77d800f1dba119c3bd8fe718ea3c1c33086591d9e472c785403180563abc12b8e9d004e3bec00782f71db900b60138efb0b1a00ac757800f1dba3bcc016825704b63a74767917308ce39143bd877904f2410c41b402d9de6009c77d858d001e3b74432847d21163912015c02b1e02009c77d800f1dba158476087771e0a099c0138efb0b1e003c76e856119ce1de460e84211bb900ae0078edd004e3bec2c785610b561dec7f382491bba1de42108ec08053070c455402780523abc09380271de619a40168d69004e3bcc8c28e7500623914094800f1dba00dc0158ecf03422fdc1124031805a35a40138ef3230a39d4014817f1d5d009e0148eaf005a35a42cc804f05e600ac0078edd004e019c73a90fd0e8e1b4486c817f1c89009e0168d69009e30dc01f802b004e003c76e8093012a08d49138e0106ae3b0476789cf152a2a841d98456805700ac013c02d1ad200a40138eae805700b46b4802b1d3a00fc0078edd07d63ba42fa805b009900b60168ecf001e3b740148eaf0062014472281ad00aa20ac01c4051805a3b3c0148eaf2336049a018c1db005b00a47578055001e3b74016802b1d3a014401886fd0dfe3f9c3618bfb00f63bcc0ce81ab034a391473a812b1ffa3c1c2b583d680a3003c1f88edc806300a47578055001e3b7401680310e721d0c82186c500f601e40ce81a501f2014473a879908fe453a028ce1b02023b02018c0291d5e00c478085ed1e0a33147604031801e3b74016856707ad00ae0538029801e3b74014825f1ad20fc40158e45001e3b7401482591d3a15bc12f8d69005a09747678ec10432015c17a8ddd00a21af48018bb900623c0477485ed07a901460078edd005a014461480f48063003c76e802904b23a74760825f1ad200b4441402b801e3b74014825f1ad2097476782591d3a1f5c37b86c307e22d72014c02b22f235a40078edd0052391401b8ec121fe386c01887430d8a4552018c03110d645e46b480291c8a003c76e8567237e3bcc32e8f0707e231d2018d1791ad2003c76e80291c8a3ba4200805300623b3c2098e9d28923ba48bc80531ad2003c0588edc80a73ba46b4810d1d8100c68bc8d69203239d4029800f1dba100401580291c8a00dc03b86bd1fce31d401c402ba2f235a40148e450356067c76790191ce900a62cf80291bde35a2014c0291dd2003c76e8071005a10040158e7500a600c474e919b216a46cc767806d1e0e06943a9856b00ee1af47f383d6806300ac73a80291dd201d40188ece80eb003c76e840118521af47f3800f01ee3b72015c06f216a3a7480c8ecf001e3b740148ee90802086402b82cd0056386a026c04d1c3500a60148ef30cba3c1c2fd8f010cc60842014c1031ad2003c76e802907e217ec7808219179640640378ecf216a01d40d88e9d1c3602dc0504103805213c4779847d179500e632f8f068063003c76e84010072406473a86650cd23c2c32f8ef30a263c1c0d3875a80573ba408180d5001e3b742008071006100a60078edd22f235a4014802b1dd21d4c058c4010063048c47f402b805201d470d4029a2f235a40078edd00da1e8485a8ec11e0a3a742b48ee90bf63c041f880570b2622fc82283e8801f003c6b480311df600a42158eae80533b0401480311df6003c6b4802b08fa39d40588e9d02ff466c42d402b80623bec0078d69004f0994093400f805200c477d802b1d3a466c7678c61009605fc73a8cd31d5e04ac86d8ef30362085c63182211c3601ac3ba800f1bba02a4013874508fe066c101846f234d08860158e9d00623bec014817f1cea334c75790db1de60fec8cd8ecf03623b043b1810123aa1bfa0bfc02900623bec86d8ef300563a748cd8ecf036201c40bb81d309362f2c1968eaf04b225c2015c02900623bec86d8ef307f6015c015817f1cea069c03d86bd0d76400c82190fd0b263c1443f8ec082ff1ac4757802900623bec86d8ef320323b3c0bf8880841f012c894417f8ada00ac60382fd237103d673a87751c3502863ba8ddc806300a42388f070abe02840188d6901ea3a74015919720061dec1fe908e81eb00a423880a10682169c8d3846b0ce100c607a8029009601a40188e9d0b06469c12b823d02c20252018c17f1de6028401484711e0e157c107802908e23c1c17e9197044600c46ee8725083e3b02107d0030ef61d920bfd1a1005103d6757802901ea11ac8d381278d623a7207ac0a10682169c01484710ce1028601484711e0e157c76781271d3a085c8d380a1089e11ac13082551de63b046b48eaf081e470c3bc877f0f0203d43ae86c321f61f5470d8ddd0eea215c5e584b8824f3b3c01486b11d5e4684093825b1ad200ac760817f00523bcc1078e7500a6069c8e986f10485083e0958c6d037a01bc0cb850f204e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc49d46a785be0a52323c4dd0431176614b893b0bb226844a6869909f2227c4be8647131642ec3b4876f1f9e1ae41d09047257a265a323c38d09f20b7442984351351176614b893b0bb21a4c37786470da21a4c35390bb256a1b043b446478d260a2c37986f909f243941cc84b718924c4ca18805109621cac0d785650f5e4cec867864726391be627c82dd150a1fcc574822924121ecc3968769263a411c5ed87270c660d042508b010def16fc80946f38d2613e414c8af28d4f13e436e87690d4e1462377c6930da228222ecc6930bb24a943498acd0da33cbc85d45d989f228244f282df052a10d45084297852e1a742ec80988d973f3c3b490ba852f1b2c22d893b0da21bbc34992a521760a5c4be46d18d96116c7ec86d08de334cc56c46d1927610cc3498c6509f2146c3b486dd142a4a8c95a8f19158d1b2e22d893b0d961b444c546ef9fb22532365c6cb127637ac1d4906b1fb21bbc21a8aa28ddf1a4c27c851b0ed21b7436889f3256a2ba2368c69306591b2e34e9145127637ac2198693127613e428d87690dba1b2c69992b5158d1b2e34984f912760a644f946c58d3a223235dc783251d0cb6219832c88b7116c35d89b514d62cd4361c38d10111b068f08b0c8d7b3cbc28d407da19e01f431246bb92762994358c6930aa710cc27c85528d530b7c21982948d4f12d459346138d32132c82e45f3905a03fc2d6c0fd02164f2a2b5c2df2775116e49d845b0ad616b48208a1c8b5b29ac4da8025164204fc8c6879a8ad724ec5828a6b004a2c841c985ad217d116e309893b0be6116c2b59041129915ae34984f9264625f469993cf0ad51a8e34e922e8c2724ec2f9869d245e2f744b089c714721a4c95384b514bd17ce2f986131316196e34980168c2717cc22dc6930d3a065422d45f38d3a02641ad8a2a8b5b29ac0ec89b5032a46341a282e70b5a3a0c2ecc35b156117161d58b470412060c08245bb8d3647da2d6c6e70dd21ab438d93948b5716fc18086728b4f04fc0bc879a8b334b4c0fe459586ae4a2a2c9c505049d163e11492088b1717941a3933a826304c42c5458d8712483c16c8f84803f13e402e801f203d162e03781968b130a3c195871e8b0f03d416a45858bca40522c1c2d923250cd60ec83348af318cc30d86708aef140436d87a31faa21622b8c38707761cac3d7868d1f2207fc21187908adf1a845ee456b8d3a3b0a210cf910f5e108219acf910f5e0cd438f4569845249aa2b3c69d26b1158e046811e8ac318fc31e805a8abb060442244d382ca134c00683be8ab7143c05b820c863b0c74438455999ae146a298c4f9071a1a64447851a829f07cc946836906ce030405d814e8a4705647c6927b0436062c04081cc8037006c9568157029611c2289c76709e310bc28d44e78bca4cea26ac4210a35134e28784410a0e07741038f990ec202dc1bb90f889730e94914401b83124aac956801b06e20d9c0718f7d2782086a244c69d1fd512160c484c702b221f2240c449031a0544892414f829e11c40bf820488fb1c3c238c0e301be008a237c2df24564c62234c3ab020a0812233c38d1e35115e34b83b8889b140c127c69b049d1086346842303fd107e282928488331a7c91144139f2a1b7497a87cb1f490136285804c881712243454403800213ca1f4c34122250f9634a887087b31ae48234227874a3e0405f8f7d018e089a1ebc6951de90f5634d83c887a714141d28f81001a3df21e6c63b001d0f2628685050a610efe287922c86f708b42dd827286c71d6476d434b820a0832198c27707120cc2196c29909a63a92180c22917ad0bf68b8862f01ee2de217bd20f05ba1eec35c8f7685eb31ec3d587290e4d0b3610d914101550af60a5821a8577157c3ce42a185260a4482581ea853310cc42042979e321da214ac38910a509e6024933884df0e940fa426785ce49b2132c0e705a5098e31d8886849f133c5e8424b9d12121474342498492092c4a48147134d092e09f8143141d09264fc899102822c4a121c5950e02439a08ac11525c508f612b8822801b00343ba4239801a286a113c00d14d9089600687a682a700340a94221801a203a10dc00d0ff5086600684e6842f00342d64211801a184a101c00d0b15076e0068586838700342c2417f801a15e20afc00d0ab9049e006855a820b00342ac4103801a100a07bc00d07a503d600683c88193003414a40b7801a09ba058c00d02bd0286006824e80f700341254079801a0f6203ac00d044d016e006810480470034011401f8b9e474200dc1ef03e20d9c26b8208802b10e4091400d908e006c00f8075001a148c10d8217079a14445ce836306820d5402d87c90fea21e417386d326da226444a850f088212fc180400d908e08640068015042e2e9c3de4075803e211c00d852300ea01ec44e80a100b601e43ee40a18436085c1e683e5014101ee03d884680eb211c00d807b00e9029e2fd82a680eb148c44e8ba700b6086c10b844d074a0a9c03a85cf114102863ec889c803f211c00d8219042e0d8c2df826d00e200541af801f0322148c43b805b06aa0d0405380a10fb621e43fa86d30a0e4c7c0bc8899026e39dc32d930e8143113405087c2814f2094418844d014333bc1d287f88037211c10c8217014203241ce828b27ee4d3400d8c3f1d860af41df85f904d5) (ReplayFast.packedGroup 6 0x17942179014861b052418647dba5320fbc6c247d9817e1f621a5c3ab06951f6606380b68faf136c05546c584fe1b123d6c019089247a2115c0c704560aa23d0c38d08ad1b161d292d48b6302fc0c2453198f61e8c3d587ad1f221ca435c853088ab0e1c22a4185831606122aac0bf0b6101262a9804885332cac63d8b088093155436280490f4231444ae8a4d09f20a623d0c95d0f42298c1c687d5896210223e4c76f0d721da47ca939f1db64c4c82e85cf0c36288c5bc8a3c8bbf1e841c383491e3612c453145558d8a012452a4409868e3c6a14cc55510e10126204877d074a0a6406392e703de012431083a5051640242ef429985321022310c9930c422c5a14cc77d09f21e9c14c8555129e0cb44c4429989f21e9c14c86219e5e1c9a2efc38709f21e7c4568afb13560d0c401831d2676188430f85de85330a644c3440988121f249738b088f97024481f8065040d1f263d387c389f20a6457747bd86e64ba40e347a78a1e0eac7cc8209031a0412204c4f90efa1e9c3b48f95074a0e4c34085cf0812031c0f7804905511e9ea0e8518881310cc1c9850f0a361da47ca8c7b0d02173c81082990bb62bc41d5827f1f8e08240c684088f4313dc53146c58d8a131c52a8a270b7e10cc1b2470f8c46298a362c797074a07cc01680a30e1e1b141968a7a8d8b13e43628a830f3f0d0c3118800830b0614011479d830a052c0e74797a5ce1e5a3ccc1c707091e5e0ac8f8d24f602fc011818b0f07131c43e47818c4604dc173834324891df61d28507097e09bc269c4d31ef91de605f80ab09b609ba3b8c3450fd91d760c492f08e1f2a5c051c4c70bc64ab40c4850f06be4a449d2814b0046028c13784d9092d00761d2801c84430624263835f03a6022c95693a5039e4aac1b9836701e2006405182211f7a057c85881728bb3004c0038170826304c416745b1818e008a2b5c4fb14290bde3b783870b61035e38780d712760bdc2ec92250ad61d74267869b0b7e0d7c35d904f0cea19cc31680c90a9219023aeca7705be2a6a35dc5bf06be413c33a86bb0ce515ae2b5875c8bb30bdc06b92250bb20bdc06b893b165a133c34d87710ef21df4554869b099e16fc1af86730c6629943bfc5010d2a2d14345477d938e275434a80d90b7e0d7c976477980f22aa43bbc245010a4e123b8c50d07562d1c10480e902fe2aa43afc5bf06be4d92380c5cf16f9176649d870f01ae0bdc3af87010bb22cb2380c69b099e3084380475f95360b74542470186be16fc33985ab0cea413c9b08bd68b5b13e49e785ad16d10bde38082f68eb716fc1b242f785ee24ec596838d0eb629ac0128b2120a23e443958343172d1d6e49d8b2d09f21a643ad8aa885831d9c160876e8d83173c172939e85ef1c3c06b893b05ee1b043af877105be279457088610a021a4c21990bb20421d9c3b485e10bba1ebc7ca931d1db64e7c306874b8aca1d2a3b8cb35159a282434992a48ebf0eac596875f143a2ac40128695164241649b4868d1686176c7e9912d1fde090407480b108da20140bb825704aa4d523afc6930ee21d7a3bad0bb07b31da43b792bd07b11dc63b184f921561da43b786b916321d9695e90468ec70e84365475f89f20e344ea90bb0ed21dbc7ca86b91db64e7c22b861b0b9e0d0c5bc89fe8d8315ac360875d95760b7456646c18d820b744f98b05150a140434c90ab0ed21dbc90486b90452411c95e8ae885ef1c3c49d82f705be2cb217bc0d705ee00b449d8b2d15c229dc27c86930eb710cc85587691f2a4e7c2e790210bb616fc21d8604805b0eac13f83a50bc600b4234810502fe4bdc7cc402d8306052c01642f78e1e24ec17b82dd15f91d661c881ea81ff03fc416474396a6418a387c74301ae48943a18b2d0d2a1c3a3a9d22b26251d0e5a087430e8e24ea2f1c3a52761177e2f185df0e973e1c86747478d320e34265c4cb07750f161ae83c48e8b3f3463d474381ae1ce69138b2c8e430e7c3904737873a1c861ae905e8e3b1b746014701a44e035a379c5bf270a440433946c18de62cd22eac0d901b6291a17bc6c11669040e1a0867281af26b406b869502060bdc06b82970e021752387c69b1d851c0649d8701142a140444f8ad88e030eac28687370412065c2a3812b0f611bfe2b286fd8c4a1e3c390410381ae1a5406b81030bab0e343c58a6482070bdc06b82970d2a077c1d582270d362854280827f06262c6455483a10e0a040c86085bf0baa0322113c505044d1bc67c385d28d8b4b3c82e42f781ae24ec57e869505ed176657e881514c9035e4d685d9165a0a5c49d8a150a02035c63286fd163229948d28ca881af24ec2808afd0dfa299406b81ff0dce1b746548c0125ea1bc458c8b3d026e0e74362835117191bf6350893b07521bf49ab86fe8dfb1a8428683a9100e4d5c8fb80cf02de1bf46df46ff816a2b6237ec13f02822c7237cc4fd0c464e3a377c17902821e6a2ecc29712761764596856f01e6299406c81950dd705e470246d183fe1bac0884647a362409c3d845d9852e03bc5964297852e2d0222dc50119510a5e14b845b1276176427c86d113420e3434c8613131610cc85d876f0d72191c353897c8c8f191c4cb834308ad1b4637786990da224ea377c2971659191e13f83a50756077c38290c125f203d416a8b5701d603a43238fb28d83)) (q (ReplayFast.packedGroup 6 0xd2a2a7c7b31b661ee223cc019125a00643e14363803224b217ec7271fca3002051c0d901b628fa00cc019014600bc8b8870501ea4034110c6090c0e16cc07b4019805e153c407854f044200bc27c801906ae0bf40af85f9202619c430d838d1db61eac394851905ca204217ec02f06ae028c382917101ea09fc02484f9074246043cb82a723922d4c169807f216a18fc3028671085a186c1b1851a80330884051802f04fe153c024801902be17e43fc90130c5e11041d08c19273a11e48a182a502aa1fd45a9819081970e843b240198e0a45c407a827f074246043cb82a723922d4c11982d3019601fc00c863f1c050886024802f014609fc2a783a10a1e0eac3d38f99046646548e482a50bf2011c42989328147028c2a7880f005d028e051854f005e088477a8b511029088601780a306ae153c110864b06021f72110c02f0146153c288843b00921f741ab8f8d074208a42df82210ebe486c836867101e6071c01185cf1756434430d80ab1956237a051c54f005e1bdc31f82fd01451bde2a7802f01462404365c3550ded028e02486cb0a9e13e428893bd0a321da436e80f30876384c77091df0eb623c460080a28d9700bc2a786cb0ec618fc77a93bd05fb0bf448047638d96153c017864b0c9e0c0448046cb805e153c287858f277a1f741798355045216fc9f385f39d2e3bb46758ed48b1f110424a40538a2210ec029454f8a9e00bc024858f0be60e8436584f916a242ac3b786b91cce253c4a045f38a9e00bc024858f05e613e43b185f30f91163e2a784bf005e0e84024850f0b1e09fc1d587a71f3247243b2cc1922dd163e27c8763071610cc855902d0b1e1da23b1c4f9097e42ac3b786b908661d922a7c8610a9e1d8c01747c98f9242aa430c54f09f642ac3b4876f0d720e2c01783bb0b1f0b742c748578c362de22c7c58f1501153e0248d7f21561da47ca8e67005e153c344939f0c36173c5bc89b68a9f00bc8b880491afe42ac3b48f950a9e09fc1d5870501ea0b543fe91c88a9f35fc855876f0d720cb44318765129e131c4a240ff85ee42aa017c0490a2203fc27c802f1256248446e842f0a361da436e9263256a24bc46684c10dba498c4979315026e3e541c8854f0cfe186c23c843b200a3a52017c0ff005e1f1e21789328eb710bc46f46c9885e248a017c04901fe00bc27c851b0ece3e447bc876f0d721da436e845502ee236c1c58f7b077204dc36483410342073c465402f809203fc3ad802f05ff13e417f46c9897e131c3a0402f83ae13e4475851b0ed21b749fc8f7b026e02b427c851b0ed23e544918689273e186c2b285cf10ae00bc25f80b988f2027e80282a8805f00bc3e3892309f20a2c49384530c3a452c208809f017221cc36485e10d49215e28784a1095e12d449388cb031242cc6b783648eb713e446d82ff85ee146a07fc43301fe012417f875b0f4313e47338a548ba3135c2e8475b897e13e4733851b0ede1ae43b4875b208e4af4526475b86ca16fc4db45df89f613dc50340ff8866012417f80ff201a3bac3338ec7098e05bc71e84a10a3a1d9c7c885df1cde06842a9895c81ff012428882ff087603fa1d8d2bd08ad03fe77088571d6e3b8427c88610f423b1c1d880ff095e1d6c7338a2890af21ac310c4af16550bfe21982ff097e1884220850f092a144421d8b231ade2eaa310c62105fd0efe0c483be8c43110425f850f092a057c288843b09f23bac32586210c090bfe219851108760bfa42ad1a7055118862ed901485ff01243108857098e05bc42a8e3d0cb2199c7738ec705fe2c2c4fb8141131d215e310887700921884955885690ef0eac3e14857a83a215a310c04910ee131c0b788551c7a19643338ee71d8e0bfc310487790ee012443c885490ef012443b8879831213e428d87670f5e487243bc16f10ae38f412484af096a26541a18d1906c918c62a5853f0c7e18c4335486390c2218a439c4f90d1a407c25788e320b2249a42ac16f1dd62154723476586ca41742d6c5bf139514c63738f910e561d9207fc0ff0a624da47328a4b0b5a0eea298c9f90a62270207fca0f14ba16b407f486b964a280c432d369160d218e82e93c48f430d043d0486189f21ccc394851b086a28341cc8e65166d177e0bb8f7914aa25742ef8a4c90b73b8c1f783fd1da601046b0485782de38fc7708855886a0922429c85307de378a429ced707fa357a3a0c74111c6234c09f892683ef0e942aa81c702ae07da423c34311f520de06e929e90630e947be48238b92201605484168ff703dc3cbc2291f11028e00b891a80931e5c02484f9100a028c3fd8c150fda12fc2838441071a208c418878b11a120c647784b51185208e1c68bdb110e3c6c3b4863306823e54344861b08e644a433847fb89f21fec40a8822905b1d9c3b78bf90d72115a411c38d17b6208c78d40a38efa012427c8797100a20b401680a30fb920b61c693bd17b63c6c3b786b9104920ae2aa82aa904b253c1a188ca90472fe43b34815927212bc499481191de12bc479479782ce012440287970ff313e49de87f8901f13e425084c70ff32f6c3b786b90ed23e541c68689273e0ee430d85cf16f21fe2402c049125913563d187ab1f221ebc39484d48ff723cc3cf88ea8ff30d1c46247ed8fda32f23fac4d923051fb692092308fbb23e447e88ff09f2) (ReplayFast.packedGroup 6 0x12843d78729263a18cc168888b1b7106a613a81af10fa09d418081af102a13e400c8ac90352146c81094030ed2176c3198f95282a186c20b82990902132c07480eb020a076c54b83551f55132e3038a96882f143c25f858e835f09d418081af04ea05e427c88270dc906be0198a54835306bc34b81af03521f1c470801913c20b7c20b84ca8f8f06bc34b81a9035e1f1c00c88b3096a223a0d7c275035200644968ac90d264a9450241a98d260c0413a81a909f206bc1c68857068e3c6c25a8a0c90af0eac07383130f8e2f6c28d84a1096a10b45888347267645fc2ed80ad255e047c2ad804122de21fa3e3c76f0d72215a0d7c4f9140a0bf459581af104e146a0d7c4bf0882039c1d5930d0a1e1d9c3b487af0dba1a343458ca90bb618cc58482650d96445a0d4c4f9102a0e343e381af096a06a452d41af97b62ea431981ae902b13e413a8a55284e12d459141af8ed21dbc36e86b91ef6411c0d788148f8f1e2c4e1441787120e2c4f0427584ea105c366c42f134909d613a9041060109d618082750066105c21987c684eb1a4c180841718ca0e9c2178a5b085e28341cc82750db61b3220bc69306020e9c34e8feb0602319427c84171296264c0eb83910a361da436e8f950eb24c5405688591f4a173c17c8fdf264225e220bcc650d3a13e444e80330032146c3b486dd1f2a224481085db09f214441cb8416913b146c3b387691f221b740fe89c319522932448c89113c1181e1aa8606913710ec00f422f845e09ca303c3ab05aa4abc1bc91150ab5105e34085cf0876181a143c823050e105a41cc5e9265d0b467c893ef1ef10a1e14382d088b303840728022862f4cec2e7845883530e2c44d831707721b6c0d4883891373dec1c58317035e0ee244cc5f705a5225e09081230076034244ac4af00ad1b860eb929b072a1b82180c693060122466548ac2911f283449992a515a1221619688f08d9b4ad4588430186021b3434e853515011b3644283010d3a223c36691451d8614d434687af0aee2742447c4f9002e17944ae901f111712d452d4885860222144c38ab709f21a749ac8a43284e12d457b48858602221434e93590a6a29d2442c4f9002e296c441c5e5085e4082440c43d0e051ea64aa84b514811b3634e86cd1d8614d43d482b91d6121fe25a93f2902b0d2497f81e9034223b45318a4d102a289a43ec433125911e60e38478902f1a5ca01470b8d321c2a18bc4fb102d014e1c88052861b0c5c18648798a0a499200ec353003921de251872e894f129c7ff48738d2e2292435c01901ad0456032811486cb1a641b247e987161fa23dfc4a30f7d1cee0dd873a90c70e6473241278546049a19ec17d067920ce1d58b568df7140c37d405d8d2601723f5c69918910ce60ce87ea860320cc34c8339106610bc4d28af70602005c52d430195ee143c907858d0f721eec56887290d721c9c4388b3716222a7c22084bf06aa16fc180470186aa08a4380486189f2119a42dc43311a1007e1c6801e90af0d1c82348338672209e2178b22857f07640fe817905ce0d1437386e910661ab438d82be8d7b04fc3cd458584ae0aa219cc3390d320ce42c284f90d7a261a2c2c4f90b09205625f86ca9023173c42b480f87421c723ebc3410e391f2616c9318867313e419c8aee8a9f050458543398bca1a4c81040b78a1e120419c80c1017611c405b82068673143c240854f08fa02dc2388414857f0afc19c454f8746058c0f744159f320dcc3eb87608513105414440a78726424a00cc019014e153c91745ab86ea16ac1bf40a78032203c2a780a70a6a1a4c3e4480f8a9e4d6400c47f98ed21c767ca871c8fbb179447c47c991f2005c472471da46a1c723ccc2f10f311f0e8028c19054d1bde96590668c630d6413845f984fe0e7483b88490bde095415345ab8b9e2d6a24ac379026a071a1e1d1a728090d8e22083c306c60242180c301092902ae14080aa8787010401e847486c7019c916422d845a09b2053c0190a9e48bc05384c7097e12842a786f7003202641a8835b012e16ac349816f0bf21fac0398d52814f00642a7809900320d741ad83510a9e0e7428880970c6216e42d9865307860f1c1b180f306e64ce4053886687870e740ef850f07520f0c24a463186ba0d6c04b83510f8618c4220843b0c7e374424d850f2692219a3e1c43b0eb51e9e99f82aa8b0319cc2c086748f4306946a6454f8d3a00620ccc1991a9a35740d78d6289db13b42a747798dce3e4436e8f950ece36a23b2c22923123ef2129c25309351d8e5a992de8eb7182401885ea8def006434e809900321a7490c835b1fb248bc07980970a2210ec4334617a09e209a2fcca8b11362a822d5c96712de506444d45818b0215822bec2ab0afa0a922a7c4eb0c2e0e1223cc0230aaa02aa223c2810ef10f0e223861713ce016a1b1d09f0935032e331864b0b3e0f0c24d40198d260062029c2e7027e4e22024c3550b5500661b1801900a500be1cc854e803300bc2fc84790032012406587a11259032e25f827f0a1e0eac7cc87a7019647222fcc479005e00642fc892f0092237427c83a11f9e1da428c8621895e24aa2fcc019086600bc23c80490a22000421d8b230c4214743b385f91dc2199c52a8bf91d8d17e621d870522e203d413f83ab1f660b545ab91c90bf2216a1a5c50f0312))) (q (q (ReplayFast.packedGroup 6 0x1ebc03e435982b249ec68b80c7017e135c0bf820722c2072a03ec5651b921a3431a807c852f184c34c84f920220b642f29021085e242a0c6c38d0d3213e420440cb819606344648297071a1a643b3876f0f5e1ae442583bb10d625d214bc8c90d3242ea0c6c38d0d3213e41a3894f19de200439587330aca1ebc3948f6726764c7439384b50b22170430686250f2621bc35240cb86b206341a08631102a1c2c3f5861b0942032c14b481585ba4592318c69909f221ac8fe863b0f661eec6e48f950d720b7440a88c4852f1a64463896520ba16fc39586710f5e33f2065c341071a1a6428887c905b209dc39587af10964c7414b8633065e0cac338866f0e3e032c648418d871a1a6428883b90e561ebc425818d052d0d6634c894f0e561ebc1ac45bd896a2c521acc699241d08fe1ac863104d216f4331823e9153034408e48a79aba3b2c762840723591dce280818f17264d4c8bf446787521a741e3836b08cd17862ee85e10ee5228e00580070335222e71f8e29034e35322fccd9507f2364a2d0c5f90eae4c2224ac5a100b50cce003816a855b4f4c156428185520aac1198373050205fc104820509c2038c3e3849485934ab47c68470840705fc26c84d70412081c1b880e308e2080c09a40dd84ee179406e86ad06660b221e5c38f04ee222a058d40f01a202c41e540e181c24aba44ed287208d226616c8a8691230b9c549488f811a073235ac6b503fd222e2f2920290fb09fc43e447d818a11c423e818708f107c60ab81f091030b9c1a193a690ff05340e542d1a3d60b4243eca8f0756039c0c1818708ce02843fdc08d02391f1e0a6815d004508560bb92d68427084c10a871e8f0f1a843c347a78a0a00aa163c27705b20b1a397c5b301ee1e9a081c103135e3e9c1ad896c862f14348fd4103935e1f1c397899d062e16ac34d810312ba089c4a5850112da0eac13f8bbb10fa0d0c4c983a121821fea081c31711a225b434d86950b7e036482892d924223e444d686330e56130c08193de862f47d491d895d1296140418b487d8d2a0e341dc933b0e5a176c7ca87fd13e91f560ec888118450c5e34a923b08721f5418b8341128640041d0871d0f66215e3738bf4862f1a541c6869b062e0ee4422933b0e5606042ed894d0442130c31e82d0895712ac7f0472f935e26744c3872f10762342424c5b90bae182a22ec62308b920968fe80d68fab1a5434d93070e46173c2ed87d4902b0e34340867f0772173c30d8b7910490c5e34a838d062e2e4a3eacdf1273d1d961148fbd0eca336c40647c7935e2674397869b12f2234416f92c88f230dac14290f28e7b18ec06b472fa52a26b41f389a48dfb0b9c5c546e58746345c0a8821b03e911b605b846c8dc74164907433185b20d0c1738330821f043c34546cd8bca483c99d87d70f650ab68d382ac8d83501c39e86e28253251c4cf8147131d01561c98054800b04a4002460786824f7a0a9c3a502a5132e2aa8f80896305dc026439b87261ab4577827715910bf62178b10832713e49cf409da7fe02740c94141828227ec0a18a12828304fc0a08b16835f13e40d742bfa3fa05f425841af8d2606bc17e81a9057e132c1c68c510faa2cf215fc4cb03522c641c683490c0e3c6a0d7c2fd057e06a40d7920716590afe0d481af165a2c641c990410d3a2bf48a282bf14c90bf627c839b0d320e6c0d482fd0996285217ec38d081222c43f982fd068e253c400933b17261cac2b285c10f5e4c7431b86390df90e6e27c8693035e0e6a308c28500450e6e1cd81a9165a1a4c0d48a150c2232a46f58b188c231b743b485190c0f12d459c439b8d260e6c27c81ae873706a450a8b2d0d2606a4532869d0b4e2c641cd8351111a0dc48dd81fc882b05f406b427b874609ec30885b5043611c40fa84d7082917e60be863b1f6911b61d280c508d912ae37687b926111026255840884ab095491b446da5ce31540f784d702a211c4236458f86f20dac18f45778c76205a265c4ab04c512c631d925a88db081c29c811c882f0e7c82f920101ce0f6c54784d7224e14e420b90c488cf039c9818a8e882f01bc44c81228603430407a42a1951e039c1d593591f9621247f785f900de17a403f426589561ffa0d7c4ab0fdd06a613a81a9133a1a5c0c6c275035226740d781a904ea26741c68301031a26ac019895d105a1cbc9eb89a4831b06a40c6897904ea267427c838d060209944a5803302ce25744c981d905ca15c422a82e7273e1cac148871e84cb06a413a899d09f212fc220818d12f20c040c787af263a1a3431985db03b6257428790b104ca05dc120911708da1b2c4c941db831e0e341728335054221620c7c72b0aee4c620c6c1a904ea267427c838d060206344d5818f129600cc6f386c112b9063e180827f03524da44c9896d22e248e43cb824701ed06360d48275133a0c040c6894b02ce379c4c985cf068633ba0c6c1a904ea267425f8441060209fc0ed895d0756143c0738517261a0b3c2ed818d031e445c9b980a11f7a264a0edc1a904ea267427c838d105a1b3428d41af803223444bc82df10b61e420d4c69303b606a41c681af09f20d1c23341af835e06a41a3838d07721cac3d7931d0c66105a0d7c1af0351119e1dc8f1b0e6612c439490ab1271076e0d48301006606be27c838d068e0ee4233872b0e66) (ReplayFast.packedGroup 6 0x9c23bcc27f0e011d5e0d7885b03521d2e06b874789f21562393d033151d1c763168629043a03d428b47078cba0c82380c3ab26060812117c089045d0bb6132916706f20bb469082d48ae70de41b5857322cd06860d087a086030eac0ef827f0e0a0e8418088928c23184440d46f186f246f2047c069011d1a661ca84fb03d104c61bc813084cb150c6944263a40e098c34c852325b2099400f82630a4600dc378895f0c5e1c04254895a8e030e3427c8db920561da416c8f9512a2254c380939e8de30e3427c887709461da48158f9505b24e7c34489511022254a131c693006e099400f89590a46098c254899a84cb148c01b869309f20992376cf8d02b249ec05d80c10436061404081ca8cb712fc7094523a40e148a2b5c5bf0ce9148e00f80370a462cb406b8a65116216540ce865b0ad628543768ad90ad22aa2376c69907161f240c7872d10c63e4436e86f11ef1196e2ca8bbf15b21a642c14595835e26b2291c037003e148c34c80170352148c1ab8595138616349078a35101e1eca2cac1a90e162212291c65b14a90cd61cc833486b30e643bc40dd83b2483c3d987b70f721c1c37680dc84c713e441b4215946e12bc51941758f461eac7c886b71ef2085497a416183161f1a03ec4f903b500de572801d806e489c01b869300fa2bbc00e826302ea0d5c0b083a10e3a1ecc373872d04673de45f493de82c32efc4f8816124ea38042ca823307c1098e96c886a82eb098c5df838d09f205d441689ed095e2f6a0bac3a106ae00bc43193df0e3a215a00ec01f006e1a4c03e8aef003a291493a8229143d00763498357003a2efc4dd8175095e290200ec38d0d260d5c474886b09461d1c0ba805d144626ec2e78b850039098e291886a82eb0e843fc8db880fb00dc5a88263006e2bbc03e817506b24b6458043598a460d640c6452389f21c9a0bac4f9098e148c0ba8ab903b627c20bac38d0e96276441682e510c6411c76d8bf90db605d23a5c4f9031a12bc0ed89ec80fb00dc1318aef03b213e43ab807d0e96035a3abcab90eae246a03ecaef0f2601f44834793831a12bc48b875785be1d1a0c6c38d03191d2e2518877087e407c94f8767084e1c0a19ac4f900ba14643b38769066a1b741498b6884c7007c01b8a3f145e1d2c1318a45065749d42668e01187a0a3e365903d011a44049604263803e13e401b828f148e128c131428f871a131c29189bb03ae00bc431818f263a411c98c832b051d1d2e51f88e911ce1d1a393c4a325390a3e38f8291051e332a385c4c70a451bc600281fe80b30e8427c8519114a1f5c3b4400580b200140f444b58f8e0752129c4fb09ee27c201bc253240e00dc34c86f0806f00dc4c3440b9f221ebc2058f78831b20b46dc4037803e00dc0c68a3f13761ea41a388a4831b063401bc03709f2509c25a8aec831b28fc0c6894f148e1ccc39481670e4e2912337c4331229007e00f866f0e161d2c9138ae28e9737ac577470b8cde1c2c6f582528e1719bc00f86f1835e260a337c6f1244e19bc00f8b088de31a4c37883a90cde1a748418feb03522a444e6920f0f721ca445c89668de319bc00f81af131d1b3605a8ac28d9350547d289da8d534b2ca20469788661b22337c01f0cde1a5c98286930d9a1aa45a8863b165613ec0eb843f116e1efa366c40916591aa61018a048d4b335c28a4697803e1a4c6f5832d12590afe21f82be8cdf007c0d78deb133918c627d85190ed23e5480f81d70732017433f8d270e9511de27d87ee85031594378401f8502007c57242c58f5e212a129c1af1301007e34c84770502007c12982c508fa27ea162d20f0f6e1c1c2f28ac305b209dc16282410c6111f625c8c550bc6052c26d847c84a70a0423b84fb04a6179458c901f09522c42129c01f0502062495680e3098e094c318d03d151911de14081af13250a06140801f08ee18c410189ef0d322bf45a880cb15f518c60d7898688ef10240d442b587420ad21acc4af15f10a7e1c482d9053d0a0634c8359003e18c427c83a106ae1ffc250866f0502173c23b81928cdf02f4061817f039e074c04087c68c6b1124238463186b2007c318846d035e252a318c38b06b20e8436643598d320d62309c3571c0249d42668fa3011a30f2204c4c705910d6600f83590812080e7d6927b018202ec101440986b216344f0920f005e2d4456b42c9859205741648189010e07321acc1af0b1a25e214bc63b23fa1d5c5cc410b89f61a5c44f40cb805e47f200fc0cb003e0a5c1ac8ab310d61a64065851100a229ec2df810b13d20e940f98ae70946226a085c91310d61a6427c91fd0c761ecc40b86dd02164fe2028c69900a10d6600f80cb052e13e43548912852f1a6414b835706b20e84435861308122362309c29706ae0d64435835709f2184c4f6863b086a205a309c3a10e3a1ecc4254409a3fa1c743d94297923201f406b874705be13e431d8817086a2ad203ec4c70e8e4efc2df843306c9007e065829710d601f4204869909f221ac00f87cd124d007e43588fb0b7e1a642668365085a007c254892288131a6416e828b00a313e41c6902b0946014203ec613052e1a4c27c886b0f9a032c1ab8359074221ac03e88e30e3a1da441e893480fb49d4114890080a30e341dd901d00a201f439542b586ae133431782b50cde19d4176924880fb)) (q (ReplayFast.packedGroup 6 0x5642a6872b1f223de40bb878282eb03440ac84c722e216fc93380f502ea1b9c7c88f950ece146c21687fd0c0905d6068835702b20e8c7bc817503fd0576068802f244e42bc0ae819b0c4224ba0cdc0d1005e42bc733417581aa05dc0ba81d082bb034491381bf1259009e27c815d01ae4a74733802682bb29d401784f922e203442638159244e05742df926701ea066c06a93cb03fe10b437386051f2a1ff20cdc0d1005e0564933835709f20e8c41c8175043a07442c3817706e23de465a86e70c36204a0bad2671072087407a858705a60dc45a5831a82bb399c484414589f620b404dc4210a3500be02284f902ea026c51b89b9005e1a343458591042a26e4017868d0732146402e87690b823e540ae861d0c61026e0ba84f901a2026c4f1927713ba0e344168bdb095e277a04dc17515ae05d404d802f06b2218c119409b81a249dc565802f06b21a2c7bc863302ee3f849788acc804f243c257890a800b0e640ec8519253e23b43b486dd1f2a349c0f481eb000a19fc34081450136159422980270d8e1e1420885d282eb01140cd89c302ea13e410b8db9072a1da43b786dd1f2a1ae4a09868105360eea10bc0d124ee066c0228a54833705d427c80d103b214643b387691f223e5410b83970d0249dc0cd85190ece3e445d48f79253a18cc0bb92f11411085e0ba8334833740ac43082171ef105d60ba804514c612bc52d417598ca05d427c83970336281c1068a0e833705d42578a0c82eb066c27c817503b63194595417581a20d5c1ca81d90942128c257802f06b2218c13d82bb031e3de498c83b9047605d404682d115450aee6328b270d163de431993ee84f7218c1ac8c6501a20d5c1ca81d91256063c7bc9319077205dc11d8821039d08ee1ca8859042f0a4419441bf879e14620cdc553037e066c02292a5138a12bc4e041bf808a08540cdc045033626e46328829137d066e63292a70732011427c8a3117b6221c80f805d0ed217042c88f950c621834344415d9f4a50544dc414d861e28d2075c8a326660dc417580ea80d701ac9a040eb9146066c99993cd00de1c22022c0d103be0eac0228a8f030e047c1ab861301d605340ea87c7050a0c34935414d81a22a3c1ab811f0b6e039c3fd80f9033a06fc8d892670b7e1c7445382171ad6391c77e82bb1e1103ae0688045023e0d5c547818703060eac07380eb03aa057430840eb81a2011408f8357151e0eac07381bf26060dac075411f951e061c0c180e70756021c046861081d74c0c378811c80ef03a407584b4808b0eac17980d100ee49ec0ac8fad09ae3e6483c90a1008a438c1ab93f103aa196432e8edf1d3e33ac77e4077875603441ab8077023e05340e781830476022c0bf8105050a095e93382cf0b0e095c31483208477034403b814d023e0eac95580d706ae05b427c823b04f63bd4251831e829b05340ae844284f70bcc06883ab2556035c0b6811f00ee186c316865723b609ec192814d088706ec234432585e603441d592ab01ae0d5c03b811f02da186c32b862d23b609ec31480f5039e20340c1883284f701042f984a904f5047e06883ab2556047c06b407781a20eac1ab81df064a01dc0ea81d302ba05fc142830d24d101de19280d106ae01dc92e8443037e11147848ed11ad6391c2df82bb1df911160df9267042d110e43f8468842f49741ab83ab030606fc082858f08863e6203bc0d1042e0d5c03b432581a20eac95580d706ae13e43d081d503a605340ae8187020a184213dc4a304f501de317861b09f2144425086590cba146421d93e70ed201dc19244438b0e13849bb423b864200fc11d917704ca19c2192cf951f4a3b6c501431f92060bb666b90aa84f724d450791cd15a5085e93b80d18d2606bc068821725b2257210bc1a91359083641684f0832f4c9c0dc416983524b642ca4155a5f60252068c69305e6098c13d80d1060206a40ef83a104fe18bc1d5815501d203ac0cb82c3054a05a460a821682d3419c0b48875008e0824270847a832f03ac0748197182a16d20cbc3a104fe441c65c819682ab05541aa877882ab06a43178154832f0e8413f83ab03be055407480eb020a165c22281492585055613f83ab040a1c040988ca081a303441aa827b09f20bcc13183ab0eae039c62887930e4e1564216828518a2039c44b40d1835e13e40d482f304c60344073851701ad034613d879303520bcc131862f07560bb419280d1041a138426b811f0d9611cc13283e0823f13e43d040d185e6098c17688390b7e09ec31783250eae314427c81a907564534098831f01a20b3c16a806f0bb6179c0cb81550642499c12b805b023e110c21686330f710bb613d875718a21e4c27c82f304c618bc1d5872706d615cc176451790b6156218fc62f06d60c7c29c876b04e1122e27d894a84f70bcc13187570352144413d85170bb617a438e848b06aa1f3431986870f7e1e4a3e6c5bf09a219c23dfc1af10ee26aa3dcc51b0d0f1d9c3d786868e4f206c7108559281e1f4213dc2f304c61d5c07381a907560de41b5848b06aa16fc41c871d063e1c9c102827b0a720914138472785e6098c3ab848b06aa039c41c871d06f20dac18f85bf045e1c9a245c1a909f21e4c3f7851109151ede3278e9885db13e40d482f304c60eac17686710f4312843f74793835216522dbc2470b6e) (q (ReplayFast.packedGroup 6 0x60c4ed89e31b8a3e443d781ff13c613dc0c393510a35061e00e8d3513b5060e27c81870a36060c0cd41c38e5611520cdc42f141d060e3cf8182830f0bdc0c1c01d13fa061c7c88182830f13dc00e87670a3212bc4fc418389ee076400e81ff0306146428d8423083a1a343d98f950d8e1144364418387120b020b9c1730036298c9b4801b003a29320b9c01b1385053e9318abe825f1a645958147161102c6818803680af05cc0f0812e8037006c05880570196035a085c2e7068641c2075c4cd02b6141c84a84750c56432a058c1cb016103861c78295214e115a058d22700ae24b43a38057003a08fc34b40578036032c0708057029e285456c801f01621ce2070c057003e47f43d980e105ce007c00d814f01d6075c913839a81d7489c50240e180ae08fc00f40cb89820efa058c4fb03ae0d0c119833122fe07ac0568afd0a36039c08f87d080af006c1d583db151e039c075811f09c2135c0c38183099a048c08e80b10012038430885e90bce17dc2fa835f038619d200dc10b0196006c02b83c5033610cc11d84f90d4d066e57892a91595006e0858433003622f43a5410b803624e402bc01b0216015c06b80cb255a4aac1b390e909b2007c290863301ff1d14345405781fe10cc2518057003d042e00d88bd01ae128c27b80ff117a035c21986a481ff03fc75f8c7a81ff0074492401b81fe0a3c07f80cb01d6007c085893701d6006c9138af2821703fc00e91fd0f663e54913829881ff032c07f8ad700362cf4075801f02160b640bac38704ad042e8fe863b05ce0d0c3da871b15060cec120903c81ff032c07f80eb003e24dc55b40ff819603ac00f80ff02ea03ac00d8afc81ff03ac00f817501d6007c2518057085e2bda075c3db151e039c26b84e3030e060c10d82cd03e2008a065c1d1184e07a406580eb042a13ec00e810b01fe2b12075c1d1184e03ac0f480cb003a243c493892f072a075c173819a83a307a406581d109f64a948558cd715b908569528aca83a3085406580eb03a10856075821501ad08ee1968ab8842b07a4065801d042a042c11f8ac4842b032c075801d047e249a0f4c0cb01d6278c47181e9184e281c2a6872b0e661ebc394931d0c66062447184330a3a128424d41e98196286407588e30397335c85d40cb81d6072c0f49369019600746138921254a2afa065c01d042a032c9528ac6842b032c49d41e98396075c27b80eb03d2007c93186db0dba1ebc3b4887701ae4c745ed851b0d1a18cc2509097087a106c38141e9839603ac3f380d726d2062427b801d042a227c21988170c66131c83981e914dd085627b801d042a12bc49141eb8716075c3b387690ede1ebc36e86b9263a07ac823858926310856263818910e6221c423863320e607a695f834a839708540f4801f09ee03ac11d8297184e072c359423b89ee237446c85e5184e072c80f421583d2007c1c383af09ee03ac10a93e907a1085646b858d11b107a607588bd01ae13dc45e80eb03961fba0cdc3430ee503ae0f482150476489c0eb801f03360a6c0758af08537007c1a18233a5560dc40c492ad09f6217c4528137094249fc11981cc8337007c0eb829b15e2066c565429b83ae08fc56e8331160108fe8fe8f8308a908ee0f4821513e2278c2c69227140d08560f4801d117a047c54780e702ee085427d8b170246047421680ad0a363f943ac421593fa2864173863b20e20cfc1a18241140e274c11f91f083d307a410a9369003d08ce0438470842b489c0f48215003d085e69a887683d313dc08f80e703d2085c119823b0246498c21692a0842f07a445e80e7023e007410b84f705362c640a3881c853713dc43b87690dba4fec08e41e9917a039c08f81e914290a5e4ee92a913d50a3e9138b2a84f70b6412bc3430e6908ee613801d163108ce1198147037d08ce00f8a8f02ee0a5a10bc0cb0466007410b81d715921abc5774233917a2cb210bc01f117a2c3210ac9e1042a1cac3d7868d0bca27ba10ac38f13de281416c942083d335fc2518123085a1a920e8d227125d072e25180d6837f128c1a740eb81d6190a0cdc3cb166105d616c8fbe82b3128c02b40eba76e2b2a028c58f04ad011610e85cc804f06bc4ae401d89f20114075805102b20bcc06880270a46007c00e819b094205d425181be833714643b786b90f922952022c2f3004e007c0ac80eb00a20344291801d0336335c28c8877095206fc93a9087043e02b40228a52837f12a452e419b85e6009c00f815901d6239c0288523003a03440cd84a10952128c0df816d0d9618cc6e48a52837f295c4798f7f1389066e28c876f0d721f2423b89be80a301440ac82f3004e148c00f801d01a2066c1958a36833729f443b405185e6009c0ac801f01d628c447380510a4505d6147816c82b30bcc01392d90a4503ae91380d0808b1f2435f829e805f1d9c3d791fd1659009e0688b51008a034401783a302b2009c1ab84f902ea1c2c0cd8519094250040e7808d01d5066e3b387af23fa29920bac045004e05d40cd81bf09f242ac47841bf8ede1ae42a688f0833701140138a3482eb011401380d1244e2952013c0d1005e05641d1802724f63eb405d80c109ea0d5c0ba808d0102166c51d417583aa072c25093dc804f009c0aed2d901ad009e27c802702ba00bc0ba8900804f00bc013815d01a2) (ReplayFast.packedGroup 6 0x7a6349801d10d6335c349815d039642ec47441cb8d260cb40ae869309f2220c477418d8d2606320e1c69325b10576349801902b906fe01b8693042e27c20acc69302b104be09788f2835f10cc478418d9fe6007200cc6930352006400e41738d26009a068c0d1119505a606c86d0829f2f5c98d86730cda152c29f9392825f036c52240eb80621602071c5cf0df102e6094809b0a9d029e2518086813704fc0a18a06810f10fc22e405981d64a3202bd08308cd00be2f2818c804f00140b48005004e0164043805907521224002807d005e015c2b3805981c60014068807d1326026c547817700b1026e002807d133a026c002807d005e06a44c389ad12f20b64053409b817244cc04d40b98172038e002802681730014068807d0172264c097800500fa26740d4807d135a053c0b980e303ae07ac4bc841b031e41641ec868b0e06120c6dc4173835201f411f894c825f001403e88930bb62674071c07d031a252a05cc00500fa00bc00280b881c3262c11f8982817301f44a589870dc62672058c7670f5e483c3b786b90ed20e4c4c183b11289029e0ba899c8137001403e802f0352026c4c589371361026e002807d005e029c05880d500b205dc103820509ae0d9c4c38f7d026e0e4c0df809b133d02c6002807d130e26741638978814f001403e84b9026e06fc4d5409b84f625ea043c005054206a420b8a8f01ce21d48a688a900ce420c04a4059800a01f40d489ad0216267202bc07d000a252c4c381d7000a1e4c03e83cb12f100be070801f12ad00169138057003a09fc002802f035e13ec413851b0ed23f3c1b381ca80af001401781af09f6209c28d87670ed23e4436e80572062029a02bc1af09f60014413851b0ed23e5436e801d099a0e647d2868125ea2da430d85cf026e02b405c4005810e015c017801d035e001421680e3013615a4382805922e203d4110880f0dce3de40bb92f102be192c3024059a816016204dc005035e0bf49b4838b09f605ca002c1af09f6146c3b786b9208e0d043b486dd1ef604dc3b38f911ef205dc097819d039e128427d83d90009021e0178087035e13ec28d87671f220f640584057805e026c0d78b5100ae0d0c17e405787160ee402b872c81c706bc1c584fb06824f1c94b917e813713340d784fb0a361d9c3b4876f1f221b7435c8f791ef60fa48234087885e026a017c01d005e21f452a802f035e007443e84fb0386146c3b48fcf07420f6452640578dba3dec09b8f95003a13349048fa5200a4152017c057003a0bcc0178569144d015e0f88a55035e015c046808701c6131c10a40e3904e13ec071941b0a29015e000801d035e079402b882709f6038c28a8b2309522cb2071c7670f5e083202bc4c70eaa4aac956850f019607a426c84e908920d9c1b980e300ae02849d1420d8d1a1a2c31d831883e306bc10681f1149908360d7801d005e0f6400e802f035e13ec106851a842b1d5431a92ac841b10bc3718af683e313ec0e181eb87b2146a0f4c1890399074609b9138839713ec40c41af803a06bc7f980c5046a049408e80d5085a315427a8bbf08fa4f2c52d8a4d112a298a0d7c01d13a202343af835f06f616fc1f088531419066e8d882ac832713f4133418d8d2a4dca0a9c50d02a5060e42d8102829f01f42454145806e2baa097c28b00390386179826280fb06740d7407b83c21eb2017c87d003d007691380e11592038400d8a55003a154c496401d803a038400d8a55005e01ec96c8b2c80f7056c0ec8b0905ce131c1c782990f461c7c13b8aef152e01f403d84ff03160af2070c12f003a0384561802f02b62b440a78ad6825f00741c6812f01c22b0c0cd8ad8825f038400d8a3481c30514017815b028a007400d802f01c204bc1c4834307721cb47ca819303b20e2417381cb0d5905ce1068b36829f31ec257814f0f5504be00e8b17003a06342578b1081c313e4526817311e20384863812e82e705cc0adc15b197a434c02387ec82e7293427c8a63144e131c1af808d0f0207520a7c7291b7105160a280f901ae1fc42a64145828a035c96c801b003a08fc4754145828a00740a7817303b20e240c18b1883970a442b84173a5b2053e017801b003a053a0a2c01d028a13e496c8b190f3e2cf20a2c01b003a05145328877047e293a0a7c15b099a293453282e7068641c40bb888f144d05163b48f95025f3b6c3878a4c81c348c430d8802814f00dc9318af080fb02349d5402f814e01f4070812f099a13ec413851b279640843b38769005e109c36e8f950ba21f52070c07d1409029e00d807d14a9026e00b8af680fb0384053807d013613ec0a78ad0813713ec04d407d803a01f456140a781c2007405340e1803600740a28173149a28d40e1851b0ed21dbc35c80e0838710bc52d40e18dba4fe47bd81d701c1029e05381c309f208320e1c1d9003a277c4fc81838ae2115417383430e5a1ab41488cee82e7006c00e89bd138210bc17f414f87b213c20a2c4fb138504be0a28b2b025e0514257814f003a21920a7c12f095e0514501412f828a177c00e85190ed21b740a78a07025e2b2a0a7c145003a177c28c87690dba2814097814e828b05cc0c181c3028a0074562819d09f6007400284af1581026e0c783d9013505161c58455028a1caa0e1c07d0305066e1a1855c830f3e440e14183803a))))) (q (q (q (ReplayFast.packedGroup 6 0x3449558367255a131c87484d90ea9034602c8005165e056434a800508de2b6a042cd731e5204246f64059a44e00b2027c555054900b600d80d7098e01e400d80d700b200b413f85e3074a07cc26380d10c6603fc0af8fc7054e02b405f91a7009e10ec3db404f800a006c06b81850f3a074c011843b289e01c404292b1009e28b45528cc907e605a207fc005125224c449f869501fd034600d80d7074a131c068818b029606f43fa81f5030615520c5c5e3074a3df40f785b10fe9034600d80d700b2178c13f83a503e6131c0c680bf04de07bc3fa8137037603447e3857d1baa17f42fd861681a3001449489310686062a02cc005035218cc02c8593035e0d041af81bf214a060434a80d0837f001448241af8036035c0d4805902be4aac1b992ad0f1a0e9426393a5105503461c69287076d016600d80d7098e016403cc50b083d016600d80d703520eb40af863f0bc60e940f984c701e6111c0c280790c9e194c0d7805901a23df426b8496835f0e940ee801305e2279c2f5843b0c0101e6002801b01ae06143ce81cf03a6008c09b8085276a062c85280788353006c06b875d01e6006c06b85e3088e06360c292f080f301e40c0418b800a24a4498893f0d2a064a0c1c18b25e106060028a9c80f31a5403c4059874a07740ab814b00b213bc3cc40d1874a136422481f709d901e61de922b02b101660ab814b08f10096803805a8037001400d9289004a016202ec6950e690166002801b251224f200ec69523f9006e00e80d124fa0344267801b0a0a060402c824f0d36249452686951dea102c395854d15850166068801b003a089c03c877700ba288200dc0d1003a49f406884cf08fe1a6c43c84e100b2191c00d818103521aec0c1818d094a0f5a0c1cb370c4613f40c141a987ce24ca0c6cb370d2a51120c1ca7305be12da0c0c0d10d3621e427080590a0a093c4968a55165618ec0c0843f164612940c1848e8037034434d887909c20164282824f003a0a2c1d280791efa1ddc09b801b0d2a0d0c43481931451006e4968a5501b207fc37383e700362c920c1c0d90d6905ce28685c481a3029c00e872101a105760028aaa81a3009c34a8027003a02c400280d115b60b7c0ba4159800a299a068c005005a2204533402f86be15aa00ec02f01a24a240ac891302ba03bc6208a3d15ce076421f818101b207ec00e927282bb0344944802f02b21414571805d049e28f20acc0d10a0a093c0689289005e0cdc52640e1800a0092068c005005e029c01280b1800a24f2053c0051635028e891820900fb0d9c874402f805e164c002807d123e028c57a869502ea47f416f87b3157a3e547f98c7b1605028e1e2802e80fb028c03e869505ba05d203ec00501460e4c34a863b04f64c5c48887a31fe601f2051c02f078a009a03ecc7b127d00be017807d0d2a290c03e88f101464aa451a40a380fa028c34d887909c2016428283a51efa04dc5318a5b087e129417440a3800a01f41f38a6080fb00bc02ec69525b100be0179225005e1a6c267887909c20164079892d01462cac59184a51c2500de16d8ac8805f489c013c005165d007637384250d8d006e17387510e260e4c21f862309fa117c436830680330d9c10440058d26009c002803700fa006406b84a913490016349801b003a13ec1768004803b00dc00284a91265006e01b800509521a4c00e84a100361cdc017805d140610cc1b285bf139d017601788de806f00dc0028792805f01f4017403789f21a4c3f74035847e035a017c02f086613e401a802f01f21a4c28d80370352035a01bc2c50ecd00d60178035006e006c349801d005a001427c8577086a296a01bc01b0d260074016873714a900d6358802f8d26009c349802f006a00dc49d805d118613e405384bf119e0b4428940a789f2034434988d309aa31ea01bc035005e070c7ec88c2806b00bc4668035127600dc25f88cf085e0d942df88c4806f13e406886930f3e234a01ac02f119a0344349823e805f006c349801d000a00b401784f90c7606bca01402f8d264b64002401b80fa006a00fc5e10069006e00d801f000a06a44c540058d260074002886a803f006c3498027003e00bc9138945014e2322017c0371fb2007e3498037004e006c00f80e1005e251446484fb016242aa017c02f01c21a4c01b8027003e05640b9877500361334219815c82e71a4c00d8037003e23641ec883d122d05762d6836482b31a4c0708027003627ac48a80a789f60bb2017c0e10d2600dc013801b003e094c01781bf014e0f6485540e18d2600dc23f801b003e05640c680e082b31a4c013801b006e007c349823f014f19bc0ac8af0805f006c01b801f0d26009c46c80a71235006e03e8693065a1a4c00d80270d2613e40ae401ba44e1a4c196801b030605cc01b801f0d26001401784f90d26220c46f41838d26060c4a384fb1106266a0c1c693000a13e4441892a82e71a4c01388d080371a4c196801b006e05cc34983a909f240dc0c1884080371a4c013801a82bb220c467401b8d2600dc00f801b042e24e40c688d080bb309c13a401b90d61a4c00d88c70b1a233201bc693004e072c0ae803703d2255434982f5148a0e4c27c88e914821ea42de807300ba1da43b785cf1f2a1ae433f88710c3628fc34e81eb01ae12fca15883506b6025a0f5c6d312a9) (ReplayFast.packedGroup 6 0x153439686dd1a6628340de872b0f5e20943d38204806b1a5401a404986c2357201aca9f006a08141d78049141a00b4081838d037a253c3c5872b0f5e47f406b8a5b045208141d7802d037a12041138f810aaa1f6489186a900da0d541344035840a0ebc0248a0d005a040c01a82050d360e340de894f0f161cac52587af198647f426180d6809300d40de8a9f162216fc0f283a106aa48e45aa876500d202b49b78ccb0b9e071a01ac03500920ebc10281bd03d2283434a9369037a081411f845501ae1cb42098b3680ef4b2c95840358d2a00d40818a5b10e21cac7c89051009100d634a81bd006a0bcc0de820500ee0afc506850501e10afe280831326d2269a03bc77d141a14041898102809306f4102838d0d2a012403b88cf0fe62dcc4388a0d126a1cac3d781eb11de089c1e241eb90e21cac3d7834910161a2c1e0884480ef012417981bd0d2a081402c8a0d26d224d4281824f11de0c6c01a4049837a081449182bf073623bc0f5834111fe1a6c2678077009107ae0de820512460afc9448a0d0d2a411c0f58b930e5602b42e787af23020f169078916873708140de8923057e4a245068695071a0b9442c8fa50b9e186c5bc88fe857f06f434a838d119e0afc1cd878b11dd0e6e1e28a0d037a1a54102894f068e1cb4209839a878b06f434a838d040a089c2c58916857f06f44918695040a035c34d86c311de0f145068cc318a2128415f8934878b06f43e781ac837b081421c80f90d362a7c2df86951dd606f477e41ad868e1a541c681ac878305dc319804d01ad0efe3668924829b053447840b5942602d456b41a1833e040a021c7f70342010a1dec4e30a5d0ede0c0834902d102e605c8ad0805b48ec944802c87630f84a2383de873724d43f288de871f15e47d243878b7e1cba1bcc391170506b63f9805d8fd21f9499d810f172618342e086390dfd00861a8846d04ea040c62880b7031601741a0830d068e16fc1748021035a0afc2ed86910c0613442a482ae84eb0e341cb827480bb0d4405b818b00ba009a1a8c0e101610d3e1a78291071608ca1a7c387072208ea17bc0d901b60bda167c0f9069d0a16101887d023e039c380811d06f20dac14293d8837f06fc167434f871e09ea1a5c13f016a38dc8888dce85370b1c1f3829a86734694931433581c20d42124c39b020507c61a583f7069d055690c83a7078e0dac04c835b03e2055421c80990a6619a409287250c150556020815483e302641ad83b1074e22347f591f50872492c94a866909920654081824903e20cb41fa833483e30ce40f84249832a09248988e2887630e9c4468feb02de132491143ad82de118c8f9439b82de06621cac01b090a035a1c7c0b1016a060a05cc933016a283204dc0b9013627da1c4c50507a643ca1b6d10b0a5d0d96148877105d10d762df809686b316cc2dc81ca854f009c16e8216838f08a41538b8517fe071a1a8c29104764da4174434f869e0fd46cf434f87e60d2e2fc83fb1b250cfe1b38ade857b0af41fa87da8647469c191857b21850cd674683eb1d150cb60be817914c90c0e1a38a96835b168417441a3836239c20cfc88b0346067c0d68e708347358c0d18d54857b1f6c1f583f71b1105ce238912280ef05cc5a3808b00ed0a76220844902e108e62808312846f08dc7ba8d76846f0fec39f41e79af20fec1fe8f3c82af08e42868505057a055c238876083c74f4c42a41e18d3e201a09ec13f03ce0c0a072c0b513dd010e3fb8d55035638a2001c003008604f407286a1016103961b692008087010c0018b9103c207740f1802326d64fd2001c32d03c2077c0014043865a07840ef82370007116407285370006010c081931117ca2d340cf8c0c846f0db41d383c10b560dd42e7832d03c207741a88fd7000e4fd411b816b027a235447b88c511f604fc5d2829c865b0d7419643318d424802196c36d20bd0cae1a282e70c461d32181c2e7027e0c0a150c2a101c24da415d43298aea15ec30543258d2a08ea047c25b011d0c7e2438eec81e30e941138f811efa1f6405f85d901e2448a077c0ef03d10c6e34a81f6800b00144484319800a2262081c00502050c3e00293b4861b001496242ff800a258a17ec00512fd0bde0028a4885eb00144c642f1800a22ea176c00514d10bae00289b285d3001459942db800a2c0a168c00515c10b360028a6a858f001459a42c5800a20ba160c00513910aee0028a50855b001452c42a1800a23d214fc00513450a6e0028b28853300144444297800a266214ac005163d0a460028b0e851f00144da427b800a2b6a13ac005159d099e002897284c700145584257800a2a1a129c00514f109060028a2c847700145054233800a2802110c005155d087600289d6843700145524217800a2bfa10ac005160908360028af4840b001459d41f788261ecc373868b1ef218cc25841f386aa2d520f8ce5b07de397a0f7c5d7270d07ae34a849c83d314147d680d083b303d410e82d4839f14347dd8cf30449072e33b867900b5070e4e880b514e906fe1b39162837b00143a784368377141468b41af831a009a0d4c005167d063692c8695014e08fc0c5c0051681060e0028a1682d30014549410981aa07fa03cc01b01ae131c03c80ff800a034449e407d8036035c956807d2555034600d80d7098e01e402c801b01ae)) (q (ReplayFast.packedGroup 6 0x40401d8b5301250b161628e23062e389a162c313066e3892080c3f7030e0b040f480ef00ee09a408080f9019e0b146b183f98626357a1fbc0ef1a860e3e1c783490632388a1c7d19d06920d4c71342c584fe1f0c5a9836710350b069128187a44e007e013869501f20d44068834f01de01dc1c7801f030e0b0200fc07701de03e41a880d1069e0e3c28083f704820b142df835f0686200c99d8b931d96159430f801e87ef14c4828438f81f20d4415d823302d21dfc2df835f05ca0e3a1fac3011b1d0fce7aa83191b350fbe13991a703b10b861808d98820b0d4c70a40fba75a03ea077c0f9098e0fb203bc105099e03bc08283ef01f20b84626852700ed0b8607782e1011604142df83d3089a0f7a170c3ef05172a5c16e8a8081df0a2c08280ef07de03e4267835f0d36093c61084d9154e1d5406b836d054e1bdc5e6428b820a0fbc267869b03a61bcc1f78105099e075434d85331842074c81383f31f4e03e406b926f07a617d414582dd15061a541b68ef4851729c41458a9906da3a9c1708ef087e713147ed42a79ac6041c6eb4105a44e0fbc15340d38756062406984c7257e1d54224810487e30f8c1e943ef81f222f41f6c11f01ad0fae8fc8fdd05f5092e1258487091a3d321f4c6e71f22203c3958606834f357476481a71cd50f9e282801b2442035a0cec19d012e01cc69c41c98cea19cc0e4860885b7483c16d43db82fa0e240db43d98d2a0ba218fc52f0bee14b20e4c60f092907160ae81c103920714925831e87a70f4c77683131dad0c7e34d83d101ae16bc32486530df60c7c03083d287af01041d843d3866e0c5c76a43d1a4420f3e26c87de8797384c1898e0e878b227447e43c380820f7c1e0c50326e90ef626d83bc877f3ccc1898f3c87430cdc798431f863e39ca1cfc83b02890b0682882c0806b101401a439b880e00d21cac40100690e461ff8034871312b401a436d894a00d21a9c3fd00690d261fd8034866f0fe401a433387ee00d2198c3f500690ca61f9803486330fc401a431787de00d2189c3ed00690c061f58034850f103c01a41cf881a00d209ec391027905960b281ce825309fc3c8409b813604a2101c2192785078e101839482af46c40f1414b8296055a07fc3af01fd03be07c80ee83d303e40f440d181f20342108c5750f4902a605482868397072c10842eda00225a211bc0130665079e01a82372036079a150c2c105420bb215fc2ad05220a7c2d3823a81cf0d1c07342bd86ca0a7a14dc31904a50a3e8d380e8850b12cc01a426981b2036c50f423f8a160db2071c0e3047e09a455384c30a0611040bc879b0d7a04dc5e98a8c84d31a7c11f878723de274a11fcaad01ae132420c40e382f21bbc11f89d501c615bc542423f8f0e2742071c69f066e484c3738f9501ae106421c84c90132481c55686691522038c305423d873e0cc406b819d25b21a4406b823d01b212ac29a87dc847b3f640ca80d702061a440bd8fd9073e08f2039c073006908f670283c7074e03ca086c431006903960728ab6810b02140868d3a84370efc4fd421985be4faa102ca75039b0b7c54b40238112020c011419983aa066408141a1839a06820f8c4e9089202ac01141559aca08f419041318af61e9208fc3e70069047607080a68137067404d410d821a041c6f940e786860a5a04ac26523b101ae0b7813480af07c401a405186520f8a019c05701ce00cc01a811f023a055404a828500a246c42df885280a3039c019815507562e547cc403382aa0c0401980e7151e453443a80510756039c547803302aa04c404a8f9909ca135c0ef83a31a2e314437283850a720f0c035812303b717d40ecc85300690146454853900a105560ec8a8f02ee00cc8fa8155052e0a7c14786950215076601991f5035d05568fa803303b1025601991f502aa025408181d983b2062c36980a683b347d401986950535071e34a8026837b0a4436982c6812b0d5404a4155812a00cc8fa8353035d02568fa81550756039c7cc84d700662a3c1b081bd1a2e3144372853900d6048c2fa803505c61344360405181ce0eac04a83551072499c0ec862900a102565478067023e02520dec0e702aa21d48a6830122f622a20aac3ab255606bc1ab828481d30af401a406d8d8200d2029c69d0a6a090201ac053006a2c8a029c06d162203c402980e908b62832078d227020501b6905806c80a7014c36d8f91244e05544c8922700da1a7c0f080f112b5055656a815500da1a7c02985351515055603681e114b503c6078895b20a2233a078c06d244e0554818898480a701b435086df0e2a1b6c7c88053166e0c5c264922314b641444994053a44e03a4506862300a6040a074c03516463f6410286a101d214d451240e981d2081428286a1066e481459c40e9840a0e7c1988af680f3382c1c48e6880db1a7429a821a806b01b452d80790d2a11bc03c83af040a06f40748a0d03d21a5401a838d0f1625da074c0790d2a00d4280889f15a101e60368695006a06f448588ef00f2283405cc50103b501e60de820511de01e449192890d86233a03cc1bd0d2a0e3410283af05e601e44678b7703d624d2036c1bd126600d4036883b156a03a434a8035037a081434d80cf0172377a074c035040a14340de83af0a0a07a44bb885d168e03a410c8ac116ee16ec569406d8d2a) (q (ReplayFast.packedGroup 6 0x2c41a8818701a2060c05280bb85320a4434a806b2625028e058835101460d4405880d1069e060c05282e9066a498c0a3862305ce1a4436f937b0e2a0d0418783070b7e021c10f814f01ad02961a880b101a2060c0c387e30d2a4c4c178806a81470e7c148408786da021a03ec351016201f405182ad0d2a0a82051c18301460ba414a87f305d6061c3a940a3823a0ce40c1407d80fa0a441748623072602c4068829f02860ab407381fd05ce4e2a03ec0b101a201f415d86c3052d01f603e8a6316ee0bfa03ec6c3020501e604683ee809302340ae402181623f6447887870479006690580b0802b3f6400a815d005a1434282807d02961ec47be80c1017605fc00c4015802a01241a88193022a008200ac049037605440b18015009206ec0a883a323c6040c7ec840502ce028c2aa80bf014a448c06a80cd1d66356c0d28078819b01dc0668e6b02fa0862052c2271fb2003403780a500ee03347068ea3056e23e2066c34711f902962028d5b00e60802051c167080a01240dd81630746478c28281031fb2077406f80a3019a151c7598c3f1ab602940d88bc282cf01240e684050746478c0b380a30f4e151a0b3c1bb06220c2c18a816302a231441d1850d0f7a3e2419185fb03b1005605b847102e6491c00a409f872a2462024c1030092027c03980f9080a3f6403b8d5a813f3f64024807702ce040a024c1030092027a0b3c3b702cd027e7ec8361013e3aca100c4010161037e5389079168d012648080df018a045402483cb0415012606f80c5009201c40608115017608041e59122840314147be82250402005208ac0330229012606f810307aa03140198049022b0a6c20140499fb2141408a804887ab040c7ec80b1080a012604f804881bf037c48083d501be10140818fd900ee01cc6ad43d59fb2037c05880770876043475b40df82063f6401980df03260edc201829b02cd037e286850523c61ec43b0836701be089401e9252822b045408d820b22461cec7be43cb822e0f521dfc3bf0795028e282850d0145102e6be83531e8d101e6b983531e59101620280670cfa4b8c3d844058a1a448c104806506ce4b92010cfd90041100e7ec818083273f6489984b908fa04dc081846d076e05a4110876d032510067ec802d020648ec47e8347044e0e5447c42198f4e24ea01bc219006d06d60da8f5686273ce41898f4287ff3cd41898f3e87fb3d041898f3687f30d241fc40359d92357401a8ec487f73c9c1898f2a87970f2c7a843f78d2214a420143cb8632365a1e4c3331abd0efe18083331b150e9e2df8242874338f472081cf1a990e561c6869517350cb61998da0863b19a4383430380da413417042ed86020ccc6c842a5854a366418c8f5285c30b8419b83531b410b866d583491edd0b0e6d883191ec10b061608da10626362a160c31906923d6a152c2a506663632152c39505c10a3619b8d6285173b7c1808eea850346c403081248487090c19883011dad005e1208695002e095a134c29b030109567a583171e890876841821c820f16fc21d860a81cf039c083829e825b154409689e684873b4c18b8ee2836b0c646ce406b8e561cb43d786dd1f2a1a2c34686370b2217747d288591a660a02001c3a704fe0e7483b8545036a000c9d68fc7054a0b0c12a40239f7a01ac011423b9aee0c64798423386920c4c6ba4223877e0c5c1d04205a106025a0f4c1810d8609020b3c3611d6504f60bc9344804b03dc012410781ce0d1414840fba29203ec11d8325063a08ca07dc11d0fe6009a042c2cf030e040c13d818305ce04f414686e080ef018c03b80fb020601cc6ae810700c6040c03980fb152e02141c689d1050a1b52042c085154d041e031836102ce01dc08388670206073428280731baa06ec949800d065a35520e6d0690cce0f220b3c06301f2059a042c06301f202140b3c1e906a20d82042c07700c6040c03980fb0092132403b810710ce018c081807301f603e431781cd010a3604883838902ce035a0e6c62f05e61324281844f020e03e49ce81cd2526035a0e6c063020601cc03b8389039a36946b6856d04461bd4801878f0ef6189429d860d0b52369c3298d9e820f018c083810300e601dc54b869b0d2a35aa0f4c0fb00c6040c03980771ab9041e07c843a82033b1c1998d5c81f7018c181810281df0bb404fc34705da0d14544407781f2025c031c09f00c6040403b80f91f8a40d204fc1011baa018e07d807701de061c16081e90202027c10285f50bf6041c13483fb21fe0fe46c38d711b463684031824284d30fdc083c349020e0c646fa4205813e081408383cb051609a21e5c035050e37da102c09f040a09a418b8d86840b0cdc18982048517041c1cd8df484d337f40838d9e840b36240838df681f703e403b8fc501de061c16081e90202027c07d83fd07fd03ee0c380f900ee3f1407782c103d2040404f80fb0be20814200828a840b17ec07c8fc5289e213c13482c481f703e403b8fc501de0aa4a2781bf04d20f2a04fc0f901f63f1404f40fb840a401407c82a901f64132200d00906ce3fba04fc0f90e1a455c034809f07ff03e453882d3038612ea1fec42b07a50fee689834907f506fe427827f037d0fee68983f701fa0c4c6a343f79a7a0c4c69f431b86361cf2080c187058207a403b80f90e86061c16081e901f2) (ReplayFast.packedGroup 6 0x47204fc08b0206009c3618158811716fc07c807d099a0d7c01788430c3618bc0688183069e027c2e785010d061eac35b92f5026e075404583e107a5027e07c8106810b040c04f872b07ca02140c18fd9004d027e38c80850306040c19e80f91fb201f406b84bf0a1e141c00a85bf01f210ec1b18056810b027c08e850103ca03e416780cf010a373a04fc103023a116c36f86d7068a04fc0f281df01f210ec05f83a90d3a0e7429a8849012e01cc086809f1aa206cc0dc80d702de04b40bb84a10ac242c205fc103023a116c36e872d05ce0d1409f837903ca03ec33d8455004d027e0398389037101766aa8b71034d00b603881a7034a068a00ec3c511a9006e17681b480330074492801b003224b200dc695003623c401688e107160b947d2861b005a23843e981ad020602c4267869b005e2402016c01d124a0e3405892890206006c40488f0803b006c47880b1003a040c010892d0d2a1a6c1f388e10fc6416449c831b0d15008691280b0803b006c478801d0d2a24b4016893b02f61af401088e0805b006c478801d0d2a24b405887870b4e238200ec393003623c4058801d125a2dcc0f58938803b006c47880b10da624ec3c388e103ee4da449c401b805a249400e8103068a0b9c00d892d1fb2238409f80b10a020e640eb850d23f624e417d83eb06561c4438f856705262432016c0b100360784496401d8162006c912892c803700b406b805d124a02c428686950036040c25385bb1271006e34a802d01ae017449280b10a1a006c470834305ce18ec00e810b02ea075c3d987b502ee015438d820906760eac1598918805b017449283af016214341a180bf02064aac0c484c5013e0d9c1b9922d005a24e40f688e080bb02c402e8103049e133c26c875507d9027e45e8203013d0176058805d11c2314449c86952656086202ec3470d2a1fcc1c587d300b902fe05887f30d2a1dc447086d31272141449d8441097a02fc1b384d323c502fe28281531f76059489b87b08173011c092403180620722026c4c507a1000e05f80d90172040c05f8073085a000c09e81108007030c06f80a70172040c05f807303f2008c056800303fe1ba436b817918ca086c1a285990dfa4c7c0db863301ae04dc0a084a10882037402640c38172040c0bc81fb0dce1b7407180b90206030c903845b15c9030e05380b902061a8401180c281c7037c05380b902061a8401189ef0187047c7b880d701c618cc26180c281bf029c05c8103017e01cc8ff8fa7026e0d0406c81792685000e1ce80a70d4207e4011913f1f8e17c400140dda13e0f0205fc0a7004602fa061c35b05ad02fe7d3835b120102e691280a78876008e0538439004e1a5401140a7887201e2029cfd900a501e6841815c804701e421c802304f501e621c80bf004e01e421c858d042d01e621c80bf004609d4019807902b209ec013878b0172040c0c18bb1014e056c440818a817f10e4011827b01be10e410e80bf006605640618c65014d030e2d380f0817f10e410e8023042e075c90787b304f60e5c06e93b701ce056203cc439004601e413d839701be08740eb80c3042e037490780bf0f664edc073cdeb014d030e0d480330186056206fc3971fb2056406e9041042d030e37780f0817b483c0a24079817a01e408140bd887202f4019802304ea02fc3c58026817f10e40ac40bd8872008c10b827b004e0b641a38394814316fc050926a80f310e40ae835f0b7e01e2055c1810fe605a2011c43900460572050d00500d9008e07685f70a6a03b42fa8439004602349358569200a01b426381ae804703b42fa85f70be2008c2d180ab017a07640ab90050552432c2a0857f04ca17ac3358033048a00e4235819501420da491e40bd81da17d42f880230156039c07685f503e617c42ed843904e60aa45db8341022e031406180bd069e156c99e82be8157046c2c2402381da17c47e885f50bee10e491c80bf022a046408d8083011206fc0f8837f03de0aa41f0849304c2037c14185c9055602ac1b483a507a612fc28484910045037e2b080de822b03b42fa826d200a076a05fd23901da17d42fb85f1087202fc21c81830206009c3f980a6817f0314899822b03de0aa426880bf04c2185a076c5bf01da046c0f7808907c2046408a8317107e3b6208acef908523852076c43901da420c0e340ed8b7e07cc21c8143020603b4036900504da04540c1814b0b9e051a0a5c2a9176e045c8658fef0a7e3fdc11b806f033d051e67b813f014d04560ab80c5182a07bc1f040ed8872420c08a8143020616fc0a380ed0cce180c1c685cf07722e4c39681831f2a1a0427a8c5481db04542df80ed08160c6418b8d82828f0d9425f81bc828716fc935835f200a01b426683ee822b16fc1a081d901db0dec80290cb194a09ca073d00503b1037e1358581272619b202cd28900b1034e96f80ec819b094c2c6825681833e1434540bf89a20f8c03640a587721cac3d782db0fca483c17a40a3859a00cc2c68214810f0d5c37681e302b24b640c5407d8162047403e81a909fa188c34a880280fb0d44043807d05d20af431180e707260a7c0a182e7060a1c5c36c87110f5e13f419585cf0d2202c49bd8325002a27d42ed868f00e60a140cb408786a201f405880d1030e060c05180bb014a0ba4173937b061e021c06980d6814b)))) (q (q (ReplayFast.packedGroup 6 0x99434d85bf0aa219dc30a8385059627d439185cf01220c0c28f81f50c4e072a016c0050f4e0014113923b00b2065406b8055009e00cc081802d000a48ec02c8415020500b601683891aad0156002923b00b21a8c1b0804f0066015202bc29d093101561d2827f0f8616fc036404f800a00cc351923b00b20e94282804f0a5607d47be80c7099242140b8805506c219543308669045a09b49bc82a30191015600284c301ae040c8ba938301dd013e002827f009200c4264923b00b2176401983a501d2194432e85bf070e09e49bc804e80630e940184033800a48ec02c8097000a1b14019923b00b20e9428280911efa001400986c5247601648324033800a089c91d83a50a0a07d499882d300aa015c68782610065015e002884f0bde14ca019c00500aa0e9428281f5018e48ec02c8033012201942df883900790156002923b00b2025a01ec0050d360aba019c005006648ec02c850b009200f414e8496809300141d2923e8067001491d8059074a089c2828a7f25c100c600284c90335009e016805c803f3e0400240178d36001200ac3f91ac60c6476a400f846608ea002c079004e1a540188005002e007c0588023002a003c0ff80d526fe048c090830f010202b401986db16d20122019c7af08421f841288e10801f007c0588015001e00c40138015003e02c418780330093021c0c140339f22063c1f482528063001400f80b10046009c1c6801500920ee439581231f22042200bc017000b00cc0028240802f009c34a801f0162008c013838d002a0014018805500ae060c28083bb0e561cb47c886dd03fe4fe406a80ad0ac6005a02ac0270066094c2c182568067007c058800f002900c600a801f016200c4007826880630054013801f016200cc0c684c70062015202bc0c5046a049202ac027000a005a019c027002a001400f80b10ad2005a007c023011a16fc007926a806302340504015804e1a54081838d000a1e2c0ac400f80ae13341474005800a37ac02a80150066003a00ac031099a0052019cdeb0009003e018844f002a0014179801f0162008c317803300be1934007806b1dce3b8c2af879480d700c400a803300be199c002862f003e02c4011833100d6090c235833302a901ae00a805f0cce3b2c326800f065e3aa202fc01f0162008c3058efd1dd6073c1c88d6b0e1a3b7a019c0310d221db400f80b100461824002862f002a12fc0198355217219b2018c031000a481c02ac0150cd2198c2df8055061a1db47684055803e02c400a8651001e16fc00284090c76098a018c01f0162008c1408242802b00140188deb0029014e02080b8806300c41ab8004802b00c4029876d0062014c02a805f002a060c018834107320ee40eb872b042606b4081405f803e02c4019920f041901560188053002a060c1cc83410f761ae41dc818080a70d540024031800a007c05880230066014c02a822f0062015c04188511fee14fc36583f080630154029801f016200147c5802304d609c41188229011a017c0188691004e007c0588033068e0bd42c682fc80bf015400f80b100a609c4046800504d608a47c5802300be02dc035818304ea009c00f80b10a0200cc3f480a510be186c0e8405f803e02c40028f8b03f20154029826b045208c401180310d22017c16880a3058d017e00f80b1000a3e2c02a805304d608a413a8271011a01c431d91fd021e1ed414f86d707b5015602a805e80d71a44075405f803e02c400a8183073200147c5803304ae06043b684e680ab007c05880051f16014c011830d05920254018869104c6007c058801503060e640028f8b006606048fe863b0f660304407826880a7007c0588033000a3e2c2df8015049a060c0eb839900a60c34164826300aa0db475c8ea704ae0ae4159832720ea4c2202ac01f016200147c5803304c60c3402a805f0c960f3202fcec304d20ad411040558d220f6415a816c80a7014c1948ec880a7007c05880231d8d0016029801f016200142df802304860f8404480b880a7007c05880050b7e008c019853f0a82014c184907e80a7001429f801f016216fc011803300a6199c3ad4053803e02c400285410a7e16fc011803307a615ec83f400580a600142b38103002a02ac0c14005800a05a400a8183003e02c491381af061e032c9bd822080a7007c058803300a6060434a80cc80a7489c0b4801f016200540c185010732075c019825304ae099c13b937c803f007c029856701c201540c3811d010a014a02ac01f00be489c02a4053803e489c02f824100a6040c08e8183234a116a02fd083003d0156029810301c204740c180f90696094a029c01f1fb2015417b80f901e6489c841810300a6029c43392dd0dd5014e029801e80ab410400fc055003e060202ac695003e01dc1c680e1061e0ed407c805f030603fc00a805480bf1cac1c681d7042601aa02ac10303d2007e013808b0d22027c0c1801f020608e408e401f81161a4404f8183004e140444f81d701c20d3c2df80f900fa007c266835f0776228480e872b0e5a159430d87af0e32084c36e867116d218cc05980af017602f436e92f503ae04ec02a85570e92170c02f85d30f121aaa05dc6dd16d202bc97a856503ae0ac405d82f904fa1ab204fc02701c203e407f81030d86056408e80f9004e038407f80848117022c04f80e1010a) (ReplayFast.packedGroup 6 0x29c00280a32736061443d8645008a009401f8a71064201541fd4035802e01a401a8653014500d603480350176489c2fa85fb0b7216cc2df805100d200c402a917100b60a240e9816103a9015642388fc80a716fc036900504e50146028801700d201d40408053005e16fc660806c80a7018c0288069002e01d404081e680a3014400b80690062070443d8059210202cc051805300ee088c2fd864507fa0c4c33d83fe80a716fc1e94051802e0012026c1c31201010e0068058807b0134006c00d0cd2010c066800d0cce19a401c8053007a0ccc073403d807a014408140538262182a028c0cd001a199c334860b019a003433480ed00724944066806500a610547374043819a090a006c0cd001a010c062805500f2014401e81030cc6010c67c83471e91015603c80cd007a040c1a3805480f342040328b2d007a05f40814051819a010c121400d80ca003401dc02307d9006e011835c801b00f4021800d00360e9c04b401b801a019429c800d007a040c02180390076037c8c2801b063a01f40a0805080ab0c0476340519cae0c0472a403b801a00ec75b8043210200f401c82431c7a198c8c2801b05160c7403e8050807700340219081007a00e412180e30cc6461400d828b063a01f41d9809b060238ea00dc03b0b7e428a006c03d0206010c00d81250246003407080dc8037015402180e90ca2032c331801b0bda02f43428ee480ab010c074866300361974152867b01a901461d9809a8087019401e80392342014402a810300c2010a02ac13907bd0146028806f0046019401e803900aa03c48374055807a0144011806f0202468401c91b100fa4f4c8d3908100ca03fc03c80550012001c43a884c80ab014402a806500720f8c7d082650cd901e67cc807f00f202341b8833f10ea0d3453880ef080d040602087ca81ff00e48d3827281e321d4103820907564b2a028c017007203c40288047808e012c03e40f18072469c840803d01e2084486d831d0b7e03bc08040f1807a00e407f8041009603c207fc0170072014207dc9030c4623ea07cc0bf1ac903de06c812e81eb175449d40a5894200cc02c80a7014a000c1c48285025e031c06b40f182064f9c0a083a081bb03746b040ed80ca090c01c803d10ea0f7a075c05f03ba434c41884f3008e408a073c3311ac9037e06f825481c7008c75b83011d69038618083c881bf0c041988f4681bb38f40d58ec681ab037406a83bf2036035406f8333069200e47b240df81aa0efc06e8d970652037c19640dd81aa03746cb83311b55037619983531ed1035606a80dd06a63bda06ec0dd058200f406e82c100aa0b0c06a810300e6008c07086690b7e423447e40e18cd2420206ec0dd01bf15d401c83dc81bb3bbc1a480d5819a0b8406a86650ca636c478085f50d0a36ba06ac0cd05820b84107819881a3013c03784f3017204cc2a183dc819b008c03283ec8187030c82640cb87e60ccc1fa40b980be01bc23080b881930c5c70a40c780ea017c22080b9817213cc02b802786de009a062ce6f060239b2061c0090b8d030609c81a0817f0d4c14640bd821a0062049c07500be0d8a022c05b01ea0112008c0090022024a05dc069009b005c02c4005809a001205cc3f7000902de18f800481670f5c00240b1879e0012057c3c3000902ae3c38004814f0ef400240a589be0012051c23f000902861d88004813f0eb400240958c8e0012047c879000900ae0158004811b2d1c002408b99860012044cd7b0009021e6268004810b478c0024083a3de0012040d1f7000901fe891800480fb1ec400240798416001203ac50b000901be28f800480d712f40024069898a0012032c4c30009017e281800480bb143400240598a66001202bc52f000901562958004809f149400240498a0a001201ec4cf000900e6264800480671a7c0024031a4960012016c00509ca1374013852f09de0e0c27583f6804f00140168027099e13240b7810302822f9a016c005004e05241be881f0872001426784c90a7a435c1ac91a103b1009e002838109ba07d47be8027251231440a891b106b210e4018802d272e0762018c0052512025c6238b4f0736314a016c355024e1e5a013c0050992001426e81f523620ddc7be852b00460f9c2ec90d7078e076433c837d09d619a403a80ef0071004e0028505074a3df4002923b006601643518361000a48ec02c80330d4603bc002923b00660e9402c802725ca00b413f8013006201fc2cf81d880732d6418c8cd0802700141138013247601640138f9d0066035c0168ff90495009e002923b00b2040c002923b00b201242ec86a3006600b41b0806900de13240134013800a0e942828f7d000a00b491d80590026001c03785d9053a12f43ef4013800a132c019802d00261124095807f000a142c2d2849e80670e94019803d000a1a6c2df815f0c7a00e4064403d800a00cc01682450d8a48ec02c83a5044e141401e8f7d000a142c7fa8056807b00142618033800a3e04002802d0066089c91d8059032a040c12286c5074a09fc2aa804f007a009c12e87c300d900f6123808f04be00f2027c24504fe015422582ef009e435c09a4055848e03dc68782590072001407a80c90a561812027c44b05de18649b88659059627d42df8661274100ce0028247048a1b1491d8059074a09fc28281dd0c82)) (q (ReplayFast.packedGroup 5 0x1242004c001075200cc1e3836f010e02240ef80d10186208c3014007819e01740ef810300ae029c26c805f013e002400380b5050a0a9c6bb4009815e0f4a003cd41066e34fa000c00d0002004400a400380ea00342dc85b327360112000c00103ba004400180050046011c04a82e307c2004c2a08007001211940058075018e006c811808480370dbc1b38023009204a40ee80b709e6201416a400b8022000401180050206001c0239129003d002602380a100fa02740d04007812a008c013806f234211840754001802200042e7904d27a60dd400480070b8e02e2000c023000a401400880030206006c00e800b07be0f8402f80390a82007c03a80a101061a44000807b02d634bc067804d0f82067447b401f81ae0e2405f8eec8017004400680078096001c00580050322068200ec0050bfe406c10791290072020c060401b8b7e004400680bf1dda0d246b24011800a008c006803b00360244033801080370014006803b213e0046058802a8007001401180f300360124001801f002200bc4738a23074a00740698007002e16fc010870d0f860f8430185cb0a7e17aa00ec023003e000c0178a2300220014081801d00e603cc00685bf1a920cdc6a5402f80220014081801d00e6006c01180f3001a02ac84180d7012e00f200fc01d004603cc0028103003e00bc052800d2106025c5e6402f803e0014081801d00e6008c07982051a89007e0018a55003e004600180110039007e00e8005020601cc21681130d9e1cc49894003803a006c002810300e6012421680d920a22ed43688f91015a1cac00182dd05be09bc04283a307ca2aca001c003000a040c039842d01b21b440568bb5003e00dc5774021801a16fc162401b8046006401180050206006c0108073001a358c3b18dd701fa3ae2010c389050a03d407b80170105006e010801b004603cc0028103005e24ec1c4800d1c2500be0178d43020a0d2432d901a805f01840358092804300c4056801b000a040c011842d00e6008404b804107c207bc0a6802f176900c600d802301e600c40028103004600d46da91b116ca432c2a086270172031c1c7893b007b0e246a44035800a008c3b18db48063008c0798005020601cc6da87631a85006e00e802301e6008400d80c91c1d00be011802f0031006e002801a805f008c0a680e5000600da010c005020601cc01180f31a8500760118018800b001401d803c8023036c521400580ea005c040805100ea005c04780690062001480d8cc1005e19d43358021068218cc47e869500390016002806907a5001605d8051002e01a401880750b7e16cc2dc85fb0bea489c01a81c50022) (q (ReplayFast.packedGroup 3 0x40c001807300e2077c01180170102029c04f82490e82003c005865f198239841cd8e5c801f01cc1428287120616fc720400b9cc603ec2df83531cc1000e0018009801a000400b808a8007000c006800100ba005c040800900c20f4a004c00d000603e2003c36f0059000e006800100ba001c2ff8057014e017c80d803b014616742fd80230bea000402e85b90b7e000c00280972736003c0128a70800f008c00c8001075200cc1e3836b0046021c0448099000a001c2fa901925061aa49659129001a0052003c001075200cc1e3836f111a008c2b38087011202640ef8005000e013c00481d9012e1aa412d80290152) (ReplayFast.packedGroup 1 0x2e010c00680230002000c0048007000a040c03980711bd6002c0298900801701cc1aa88fd0f8a06b446a4007800201740038009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32227 : (runProg 6 (evenMask 217) (s32227,get4 s32227 0) p32227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h35 h38 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s32227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4094,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z767,Z5122,Z767,Z767⟩,⟨Z1831,Z6214,Z1831,Z1831⟩,⟨(R u120 Z2887 120),Z7021,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z172,(R (R Z4434 u38 38) u102 102),Z172,Z172⟩,⟨(R u93 Z1076 93),(R (R (R Z5331 u20 20) u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 Z2191 35),Z6384,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7331,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z359,(R (R (R Z4790 u20 20) u38 38) u102 102),Z359,Z359⟩,⟨Z1327,Z5566,Z1327,Z1327⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6604,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3506,(R (R Z7481 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u27 Z531 27),Z4966,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1497 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),Z6832,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),(R Z5195 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u39 (R u35 Z1984 35) 39),Z6262,(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨(R u62 Z2964 62),(R Z7111 u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z218,(R (R (R Z4553 u38 38) u100 100) u102 102),Z218,Z218⟩,⟨Z1127,(R (R Z5375 u20 20) u100 100),Z1127,Z1127⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨(R u120 Z3310 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4827,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1357,Z5638,Z1357,Z1357⟩,⟨Z2467,Z6654,Z2467,Z2467⟩,⟨Z3591,Z7586,Z3591,Z3591⟩⟩,⟨⟨Z568,Z5006,Z568,Z568⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2612 113),Z6864,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4273 u20 20) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5225 u100 100),Z936,Z936⟩,⟨(R u109 Z2110 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7196 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z284,Z4733,Z284,Z284⟩,⟨Z1164,(R Z5433 u100 100),Z1164,Z1164⟩,⟨Z2272,(R Z6470 u88 88),Z2272,Z2272⟩,⟨Z3355,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z472,Z4904,Z472,Z472⟩,⟨Z1413,(R (R Z5802 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2507 113),Z6725,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R Z7670 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z599,(R Z5063 u100 100),Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),Z6116,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),(R Z6905 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4345,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1029,(R Z5272 u100 100),Z1029,Z1029⟩,⟨Z2164,(R (R Z6342 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 Z3094 124),Z7272,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z329,(R (R Z4759 u38 38) u102 102),Z329,Z329⟩,⟨(R (R Z1223 u20 20) u56 56),Z5494,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2318 109),Z6526,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R (R Z7461 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z501,Z4931,Z501,Z501⟩,⟨(R Z1460 u91 91),Z6000,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u49 Z2525 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3735,Z7762,Z3735,Z3735⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5093 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6170,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6946,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4138,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z5142,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1835,Z6224,Z1835,Z1835⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7069 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z179,Z4449,Z179,Z179⟩,⟨(R u93 Z1088 93),(R Z5341 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2199,Z6392,Z2199,Z2199⟩,⟨(R u63 (R (R Z3233 u31 31) u61 61) 63),Z7351,(R u63 (R (R Z3233 u31 31) u61 61) 63),(R u63 (R (R Z3233 u31 31) u61 61) 63)⟩⟩,⟨⟨Z366,Z4802,Z366,Z366⟩,⟨Z1335,(R (R Z5599 u38 38) u102 102),Z1335,Z1335⟩,⟨(R (R Z2381 u102 102) u126 126),Z6612,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3545,(R (R Z7487 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z545,Z4972,Z545,Z545⟩,⟨(R u29 Z1502 29),Z6050,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2576 49),Z6842,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4216 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,(R Z5201 u20 20),Z920,Z920⟩,⟨(R u39 (R u35 Z1996 35) 39),Z6272,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨(R u124 Z2976 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4564 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5384 u20 20) u38 38) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨Z3320,(R (R Z7417 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z408 1),Z4833,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1363 27),(R Z5712 u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2475,Z6662,Z2475,Z2475⟩,⟨Z3613,(R Z7635 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z575,(R Z5015 u100 100),Z575,Z575⟩,⟨(R u93 Z1582 93),Z6086,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6868,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4280 u20 20) u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z5230,Z972,Z972⟩,⟨(R u109 Z2122 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3082 124),Z7202,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z294,Z4737,Z294,Z294⟩,⟨(R Z1174 u31 31),(R (R Z5455 u38 38) u102 102),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R u124 Z2280 124),(R Z6478 u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3372,(R (R Z7437 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z483,(R Z4911 u100 100),Z483,Z483⟩,⟨Z1425,Z5956,Z1425,Z1425⟩,⟨(R u113 Z2511 113),Z6741,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,Z7696,Z3649,Z3649⟩⟩,⟨⟨Z611,Z5068,Z611,Z611⟩,⟨(R (R Z1657 u80 80) u88 88),Z6128,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),Z6931,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4370,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),Z5293,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨(R u124 Z3098 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z340,Z4770,Z340,Z340⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5515,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2322 109),Z6540,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R (R Z7466 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z505,(R Z4941 u20 20),Z505,Z505⟩,⟨(R u93 Z1485 93),Z6010,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3759,Z7803,Z3759,Z3759⟩⟩,⟨⟨(R Z694 u16 16),Z5102,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6178,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u120 Z2820 120),Z6966,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4154 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5151 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6238,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4518 u38 38) u102 102),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1099,(R Z5346 u20 20),Z1099,Z1099⟩,⟨Z2219,(R Z6401 u88 88),Z2219,Z2219⟩,⟨Z3264,(R (R Z7400 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z375 u16 16),Z4808,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1347,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1347,Z1347⟩,⟨Z2435,Z6620,Z2435,Z2435⟩,⟨Z3563,Z7498,Z3563,Z3563⟩⟩,⟨⟨(R Z559 u91 91),(R Z4981 u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1506 29),Z6058,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2586 49),Z6847,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z5211,Z924,Z924⟩,⟨(R u39 Z2037 39),Z6288,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2997 u126 126),Z7185,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z255,(R (R Z4597 u38 38) u102 102),Z255,Z255⟩,⟨Z1148,(R Z5403 u20 20),Z1148,Z1148⟩,⟨Z2255,Z6445,Z2255,Z2255⟩,⟨Z3328,(R (R Z7422 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1370 27),Z5732,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R Z2485 u80 80),Z6680,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3617,(R Z7645 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z585,Z5036,Z585,Z585⟩,⟨Z1617,Z6094,Z1617,Z1617⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6877,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4296 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u91 91),Z5242,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2139,(R (R Z6326 u16 16) u80 80),Z2139,Z2139⟩,⟨(R u124 Z3086 124),Z7225,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4742 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1196 u88 88),(R (R (R Z5464 u38 38) u100 100) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2290 u100 100),Z6496,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3413,(R (R Z7443 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z491,(R Z4921 u20 20),Z491,Z491⟩,⟨(R u124 Z1452 124),Z5974,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2515 113),Z6756,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,Z7743,Z3708,Z3708⟩⟩,⟨⟨Z615,(R (R (R Z5079 u20 20) u38 38) u102 102),Z615,Z615⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 Z2743 62),(R (R Z6935 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4384 u100 100),Z141,Z141⟩,⟨(R Z1040 u88 88),(R Z5316 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨(R u124 Z3102 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4775 u38 38) u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1304 u91 91),Z5535,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2326 109),Z6548,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3489,(R (R Z7470 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z509,(R Z4946 u20 20),Z509,Z509⟩,⟨(R u93 Z1489 93),Z6020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2549 113),Z6811,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3765,Z7826,Z3765,Z3765⟩⟩,⟨⟨(R Z719 u80 80),Z5108,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u35 Z1822 35),Z6190,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u120 Z2869 120),Z6982,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5172,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 (R u35 Z1978 35) 39),(R Z6246 u88 88),(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨Z2942,(R (R Z7078 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z193 u100 100),Z4530,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1108,(R Z5366 u20 20),Z1108,Z1108⟩,⟨Z2238,Z6412,Z2238,Z2238⟩,⟨(R u62 Z3280 62),(R (R Z7405 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z386,(R (R Z4817 u38 38) u102 102),Z386,Z386⟩,⟨Z1353,(R (R Z5619 u38 38) u102 102),Z1353,Z1353⟩,⟨(R (R Z2458 u16 16) u47 47),Z6632,(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,⟨Z3572,Z7530,Z3572,Z3572⟩⟩,⟨⟨(R Z563 u91 91),Z4986,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6070,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6860,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4258 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z5216,Z931,Z931⟩,⟨(R u120 Z2076 120),(R (R Z6300 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R Z7191 u16 16) u80 80),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4652,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1155,Z5424,Z1155,Z1155⟩,⟨(R Z2266 u60 60),(R Z6462 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z460,(R (R Z4869 u38 38) u102 102),Z460,Z460⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R (R Z5755 u38 38) u100 100) u102 102),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u49 Z2494 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3632,(R Z7651 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z591 u16 16),Z5058,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1629 u16 16) u31 31),Z6108,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6891,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,Z5263,Z1019,Z1019⟩,⟨Z2152,(R (R Z6334 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3090 124),Z7246,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u39 Z309 39),Z4754,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1203,(R (R Z5475 u38 38) u102 102),Z1203,Z1203⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7449 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z497,Z4926,Z497,Z497⟩,⟨Z1456,Z5988,Z1456,Z1456⟩,⟨(R u113 Z2521 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3722,Z7748,Z3722,Z3722⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5088,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1736 u33 33),Z6152,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6940 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4022⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4426,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1051 29),(R Z5322 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2186,Z6376,Z2186,Z2186⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7307,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z353,(R Z4785 u20 20),Z353,Z353⟩,⟨Z1317,(R Z5545 u100 100),Z1317,Z1317⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6556,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3496,(R (R Z7475 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4957 u38 38) u102 102),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1493 93),Z6034,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R Z6823 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩,⟨⟨Z724,(R Z5117 u100 100),Z724,Z724⟩,⟨(R u35 Z1826 35),Z6202,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u120 Z2877 120),Z6996,(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4082 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4098,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z768,(R Z5138 u100 100),Z768,Z768⟩,⟨Z1832,Z6218,Z1832,Z1832⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7030,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z173,Z4442,Z173,Z173⟩,⟨(R u93 Z1077 93),(R Z5333 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2192,Z6386,Z2192,Z2192⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7332 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z360,(R Z4792 u20 20),Z360,Z360⟩,⟨Z1328,Z5567,Z1328,Z1328⟩,⟨(R u109 Z2356 109),Z6606,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3525,(R (R Z7482 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z539,Z4968,Z539,Z539⟩,⟨(R u93 Z1498 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z905 u20 20),(R Z5197 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u39 Z1987 39),Z6266,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2965 62),Z7130,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5376 u20 20) u100 100),Z1140,Z1140⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3317,(R (R Z7412 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4828 u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1358,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1358,Z1358⟩,⟨Z2469,Z6656,Z2469,Z2469⟩,⟨Z3594,Z7611,Z3594,Z3594⟩⟩,⟨⟨Z569,Z5007,Z569,Z569⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2614 113),Z6865,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u20 20) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R (R Z5226 u38 38) u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2115 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z285,Z4734,Z285,Z285⟩,⟨Z1167,(R (R Z5434 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u124 Z2274 124),(R Z6472 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3357,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z475,(R Z4905 u20 20),Z475,Z475⟩,⟨(R u27 Z1414 27),Z5838,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u113 Z2508 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,(R Z7672 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z600,(R (R Z5064 u38 38) u102 102),Z600,Z600⟩,⟨(R Z1654 u88 88),Z6118,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2688 49),Z6916,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3982⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4349,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1030,(R (R Z5278 u38 38) u102 102),Z1030,Z1030⟩,⟨Z2166,(R (R Z6344 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u124 Z3095 124),Z7275,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z331,Z4761,Z331,Z331⟩,⟨(R (R Z1224 u20 20) u56 56),Z5510,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2319 109),Z6528,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R (R Z7462 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z502,Z4932,Z502,Z502⟩,⟨(R u29 Z1477 29),Z6004,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2526 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3738,Z7797,Z3738,Z3738⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5095,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1762 u100 100),Z6172,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2805 63),Z6954,(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z5143,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1836,Z6228,Z1836,Z1836⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z181,Z4450,Z181,Z181⟩,⟨Z1095,(R (R Z5342 u20 20) u100 100),Z1095,Z1095⟩,⟨Z2205,Z6396,Z2205,Z2205⟩,⟨(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),Z7356,(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z369,(R Z4803 u100 100),Z369,Z369⟩,⟨Z1336,Z5601,Z1336,Z1336⟩,⟨(R u109 Z2409 109),Z6614,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3546,(R (R Z7488 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z547,Z4973,Z547,Z547⟩,⟨(R u29 Z1503 29),Z6052,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2577 49),Z6843,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4218 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R Z5202 u20 20),Z921,Z921⟩,⟨(R (R u39 Z2001 39) u47 47),Z6276,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z2986 124),Z7174,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z244,(R Z4568 u100 100),Z244,Z244⟩,⟨(R Z1145 u88 88),(R (R (R Z5385 u20 20) u38 38) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2249,Z6436,Z2249,Z2249⟩,⟨Z3321,(R (R Z7418 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z434 65),(R Z4849 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1364 27),(R (R Z5718 u38 38) u102 102),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2478,Z6666,Z2478,Z2478⟩,⟨Z3614,(R Z7636 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z579,(R (R Z5022 u38 38) u102 102),Z579,Z579⟩,⟨(R u93 Z1593 93),Z6088,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6869,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z983 u91 91),(R Z5237 u100 100),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u109 Z2128 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3083 124),(R Z7203 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4738,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1192,Z5457,Z1192,Z1192⟩,⟨Z2281,(R Z6480 u88 88),Z2281,Z2281⟩,⟨Z3373,(R (R Z7438 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z486,(R (R Z4912 u38 38) u102 102),Z486,Z486⟩,⟨(R (R Z1439 u20 20) u60 60),Z5960,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,Z7706,Z3651,Z3651⟩⟩,⟨⟨(R Z612 u80 80),(R Z5074 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6130,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2720 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),Z5298,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨(R u124 Z3099 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z343,Z4771,Z343,Z343⟩,⟨(R u93 Z1286 93),Z5516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),Z6542,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,(R (R Z7467 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z506,(R (R Z4942 u20 20) u100 100),Z506,Z506⟩,⟨(R u93 Z1486 93),Z6012,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2530 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3762,Z7807,Z3762,Z3762⟩⟩,⟨⟨(R Z695 u16 16),Z5104,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u35 Z1819 35),Z6180,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6970,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5158 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6240,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2933 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4520 u38 38) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1105,(R Z5347 u20 20),Z1105,Z1105⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R Z378 u16 16),Z4813,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,(R Z5610 u100 100),Z1348,Z1348⟩,⟨Z2452,Z6622,Z2452,Z2452⟩,⟨Z3564,Z7499,Z3564,Z3564⟩⟩,⟨⟨Z560,(R (R Z4982 u38 38) u102 102),Z560,Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6060,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6856,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5212 u100 100),Z926,Z926⟩,⟨(R u39 Z2039 39),(R (R Z6294 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2999,Z7186,Z2999,Z2999⟩⟩,⟨⟨Z258,(R (R Z4600 u38 38) u102 102),Z258,Z258⟩,⟨Z1149,Z5418,Z1149,Z1149⟩,⟨Z2257,(R Z6452 u88 88),Z2257,Z2257⟩,⟨Z3331,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1374 27),Z5733,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2486 u80 80),Z6690,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3618,(R Z7646 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z586 u16 16),Z5037,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1624,Z6096,Z1624,Z1624⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6882,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4318,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z988 u91 91),(R Z5258 u100 100),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2146,(R (R Z6328 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3087 124),(R Z7233 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4744,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1197 u88 88),(R Z5466 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2299 45),Z6502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,(R (R Z7445 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z492,Z4922,Z492,Z492⟩,⟨Z1453,Z5976,Z1453,Z1453⟩,⟨(R u113 Z2516 113),Z6763,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,Z7745,Z3710,Z3710⟩⟩,⟨⟨(R Z616 u80 80),(R Z5081 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6146,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6936 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R (R Z4013 u38 38) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z4386 u38 38) u102 102),Z159,Z159⟩,⟨(R Z1041 u88 88),(R (R Z5317 u20 20) u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2183,Z6360,Z2183,Z2183⟩,⟨(R u124 Z3103 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4777,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,Z5536,Z1307,Z1307⟩,⟨(R u109 Z2328 109),Z6550,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3491,(R (R Z7472 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z510,(R Z4947 u20 20),Z510,Z510⟩,⟨(R u93 Z1490 93),Z6024,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2550 113),(R Z6818 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3767,Z7831,Z3767,Z3767⟩⟩,⟨⟨(R Z720 u80 80),Z5109,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u35 Z1823 35),Z6192,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u120 Z2871 120),Z6984,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5173,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1980 39),Z6250,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2946,(R (R Z7080 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),Z4532,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,(R Z5367 u20 20),Z1111,Z1111⟩,⟨(R Z2239 u99 99),Z6418,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7406 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z392,Z4819,Z392,Z392⟩,⟨Z1354,(R (R Z5620 u38 38) u102 102),Z1354,Z1354⟩,⟨(R (R Z2459 u16 16) u47 47),Z6636,(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,⟨Z3575,Z7551,Z3575,Z3575⟩⟩,⟨⟨(R Z564 u91 91),(R Z5002 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1527 93),Z6072,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2602 113),Z6861,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4260 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z5217,Z932,Z932⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z6301 u16 16) u80 80) u88 88),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R Z7192 u16 16) u80 80),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z275,Z4653,Z275,Z275⟩,⟨Z1158,Z5425,Z1158,Z1158⟩,⟨(R Z2268 u60 60),(R Z6464 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3351,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z465,(R (R Z4870 u38 38) u102 102),Z465,Z465⟩,⟨(R (R u27 Z1382 27) u31 31),(R (R (R Z5756 u38 38) u100 100) u102 102),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u49 Z2496 49),Z6720,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3633,(R Z7666 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z593,Z5059,Z593,Z593⟩,⟨(R (R Z1630 u16 16) u31 31),(R (R Z6110 u16 16) u80 80),(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨(R u120 Z2667 120),Z6894,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4330 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1023,Z1023⟩,⟨Z2156,(R (R Z6336 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3091 124),Z7249,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u39 Z310 39),Z4755,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1204,(R (R Z5476 u38 38) u102 102),Z1204,Z1204⟩,⟨(R u109 Z2315 109),Z6520,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R (R Z7450 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z498,(R Z4927 u100 100),Z498,Z498⟩,⟨(R u124 Z1457 124),Z5990,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2522,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2522,Z2522⟩,⟨Z3726,Z7749,Z3726,Z3726⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5089,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6154,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2787,(R (R Z6941 u16 16) u80 80),Z2787,Z2787⟩,Z4026⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4428,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1057 29),(R Z5327 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2187,Z6378,Z2187,Z2187⟩,⟨(R u62 Z3169 62),Z7317,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z354,(R Z4786 u20 20),Z354,Z354⟩,⟨Z1321,(R (R Z5552 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u45 Z2333 45),Z6560,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,(R (R Z7477 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z519,Z4959,Z519,Z519⟩,⟨(R u93 Z1494 93),Z6036,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2554 113),(R Z6828 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5118 u38 38) u102 102),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u35 Z1827 35),Z6206,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u120 Z2878 120),Z7000,(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4084 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4102,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z771 u80 80),(R (R Z5139 u38 38) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1833,Z6220,Z1833,Z1833⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z175,Z4446,Z175,Z175⟩,⟨(R u93 Z1082 93),(R Z5334 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z2197 35),Z6388,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u63 Z3216 63),(R Z7342 u88 88),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z363,(R Z4794 u20 20),Z363,Z363⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨(R u109 Z2359 109),Z6608,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3531,(R (R Z7484 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z542,(R Z4969 u100 100),Z542,Z542⟩,⟨(R u93 Z1499 93),Z6046,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2574,Z6840,Z2574,Z2574⟩,Z3810⟩⟩,⟨⟨⟨Z35,Z4210,Z35,Z35⟩,⟨(R Z906 u20 20),(R (R Z5198 u20 20) u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 (R u35 Z1989 35) 39),Z6268,(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,⟨(R Z2970 u60 60),Z7131,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),(R (R Z5377 u20 20) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2244,Z6430,Z2244,Z2244⟩,⟨Z3318,(R (R Z7413 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4829 u38 38) u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1359,(R Z5710 u100 100),Z1359,Z1359⟩,⟨Z2472,Z6658,Z2472,Z2472⟩,⟨Z3595,Z7614,Z3595,Z3595⟩⟩,⟨⟨Z573,(R (R (R Z5012 u38 38) u100 100) u102 102),Z573,Z573⟩,⟨(R u93 Z1534 93),Z6082,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2616 113),Z6866,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4276 u20 20) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,Z5228,Z968,Z968⟩,⟨(R u109 Z2116 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z287,(R Z4735 u20 20),Z287,Z287⟩,⟨(R Z1170 u31 31),Z5436,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2275,(R Z6474 u88 88),Z2275,Z2275⟩,⟨Z3359,(R (R Z7434 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z477,Z4907,Z477,Z477⟩,⟨(R u27 Z1416 27),Z5898,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u113 Z2509 113),(R Z6736 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,Z7689,Z3642,Z3642⟩⟩,⟨⟨Z605,Z5066,Z605,Z605⟩,⟨(R Z1655 u80 80),Z6120,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2708 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3985 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R Z5279 u38 38) u102 102),Z1031,Z1031⟩,⟨Z2171,(R (R Z6346 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3096 124),Z7277,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z332,(R Z4768 u20 20),Z332,Z332⟩,⟨Z1254,(R (R Z5512 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u109 Z2320 109),Z6532,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,(R (R Z7464 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z503,(R Z4937 u20 20),Z503,Z503⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6006,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u49 Z2527 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩,⟨⟨Z671,Z5096,Z671,Z671⟩,⟨(R Z1763 u102 102),(R (R Z6174 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6961,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,(R Z4058 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R (R (R Z5148 u38 38) u100 100) u102 102),Z776,Z776⟩,⟨Z1837,(R (R Z6234 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2895 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z184,Z4452,Z184,Z184⟩,⟨Z1096,(R (R (R Z5343 u20 20) u38 38) u102 102),Z1096,Z1096⟩,⟨(R u35 Z2209 35),Z6397,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),Z7371,(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z372,(R (R Z4804 u38 38) u102 102),Z372,Z372⟩,⟨Z1341,Z5602,Z1341,Z1341⟩,⟨(R u109 Z2412 109),Z6616,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3547,Z7490,Z3547,Z3547⟩⟩,⟨⟨Z551,Z4974,Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6054 u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6845,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4220 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5203 u20 20),Z922,Z922⟩,⟨Z2030,Z6280,Z2030,Z2030⟩,⟨(R u124 Z2987 124),Z7175,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z247,(R (R Z4593 u38 38) u102 102),Z247,Z247⟩,⟨Z1146,(R Z5397 u20 20),Z1146,Z1146⟩,⟨Z2251,Z6440,Z2251,Z2251⟩,⟨Z3323,(R (R Z7419 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4850 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1368 27),(R (R Z5719 u38 38) u102 102),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2483 u80 80),Z6676,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3615,(R Z7637 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z580,(R (R Z5023 u38 38) u102 102),Z580,Z580⟩,⟨(R (R Z1604 u91 91) u127 127),Z6090,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6873,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4290 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z984 u91 91),(R (R Z5238 u38 38) u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z2133,(R (R Z6322 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 Z3084 124),Z7216,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4740,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,Z5458,Z1193,Z1193⟩,⟨(R u124 Z2284 124),(R Z6484 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3375,(R (R Z7439 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z488,Z4915,Z488,Z488⟩,⟨Z1450,(R (R Z5970 u16 16) u80 80),Z1450,Z1450⟩,⟨(R u113 Z2513 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3684,Z7716,Z3684,Z3684⟩⟩,⟨⟨(R Z613 u80 80),(R Z5075 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,(R (R Z6933 u16 16) u80 80),Z2731,Z2731⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4380,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),(R Z5313 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2178,(R Z6354 u88 88),Z2178,Z2178⟩,⟨(R u124 Z3100 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z347,Z4773,Z347,Z347⟩,⟨(R u93 Z1287 93),(R Z5532 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2324 109),Z6544,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R (R Z7468 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z507,(R (R (R Z4943 u20 20) u38 38) u102 102),Z507,Z507⟩,⟨(R u93 Z1487 93),Z6014,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2531 49),Z6799,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3763,Z7814,Z3763,Z3763⟩⟩,⟨⟨Z696,(R Z5105 u100 100),Z696,Z696⟩,⟨(R u35 Z1820 35),Z6182,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u120 Z2867 120),(R Z6971 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5159 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1917 109),Z6242,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2934 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z191 u100 100),Z4526,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1106,(R (R Z5363 u20 20) u100 100),Z1106,Z1106⟩,⟨(R Z2236 u99 99),Z6408,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R (R Z7403 u16 16) u80 80),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨Z380,Z4815,Z380,Z380⟩,⟨Z1349,(R Z5611 u100 100),Z1349,Z1349⟩,⟨(R Z2456 u47 47),Z6624,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3566,Z7500,Z3566,Z3566⟩⟩,⟨⟨(R Z561 u91 91),Z4984,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1508 29),Z6062,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2588 49),Z6857,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z5213 u38 38) u102 102),Z927,Z927⟩,⟨Z2048,(R (R Z6296 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u63 Z3011 63),(R (R Z7188 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z261,(R (R Z4602 u38 38) u102 102),Z261,Z261⟩,⟨Z1152,(R Z5421 u100 100),Z1152,Z1152⟩,⟨Z2260,(R Z6454 u88 88),Z2260,Z2260⟩,⟨Z3333,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z455,(R Z4861 u100 100),Z455,Z455⟩,⟨(R u27 Z1376 27),Z5738,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2487 u80 80),Z6692,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3619,(R Z7647 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z587 u16 16),Z5042,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6102,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u120 Z2661 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4320,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,(R (R Z5259 u38 38) u102 102),Z1017,Z1017⟩,⟨Z2150,(R (R Z6330 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3088 124),Z7238,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z300,(R Z4752 u20 20),Z300,Z300⟩,⟨(R Z1198 u88 88),(R Z5467 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6508,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3433,(R (R Z7446 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z495,Z4923,Z495,Z495⟩,⟨(R u124 Z1454 124),(R Z5982 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2517 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3715,Z7746,Z3715,Z3715⟩⟩,⟨⟨(R Z617 u80 80),(R Z5082 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1734 u33 33) u38 38),Z6148,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u120 Z2764 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4388 u38 38) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,(R (R (R Z5318 u20 20) u38 38) u102 102),Z1042,Z1042⟩,⟨Z2184,Z6362,Z2184,Z2184⟩,⟨(R u124 Z3104 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4779,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1310,Z5537,Z1310,Z1310⟩,⟨Z2329,Z6552,Z2329,Z2329⟩,⟨Z3493,(R (R Z7473 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z511,Z4952,Z511,Z511⟩,⟨(R u93 Z1491 93),Z6030,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2551 113),(R Z6819 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3771,Z7847,Z3771,Z3771⟩⟩,⟨⟨(R Z721 u80 80),Z5110,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u35 Z1824 35),Z6194,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u120 Z2872 120),Z6994,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4190 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5178,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1981 39),Z6254,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u62 Z2952 62),(R (R Z7081 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4534,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,(R Z5368 u20 20),Z1114,Z1114⟩,⟨(R Z2240 u99 99),Z6420,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4820,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5632,Z1355,Z1355⟩,⟨(R (R Z2460 u16 16) u47 47),Z6644,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3585,(R Z7577 u88 88),Z3585,Z3585⟩⟩,⟨⟨Z565,(R (R Z5003 u38 38) u102 102),Z565,Z565⟩,⟨(R u93 Z1528 93),Z6074,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2603 113),Z6862,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4262 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z5222,Z933,Z933⟩,⟨Z2083,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2083,Z2083⟩,⟨(R u124 Z3028 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z276,Z4656,Z276,Z276⟩,⟨Z1160,Z5426,Z1160,Z1160⟩,⟨Z2269,(R Z6466 u88 88),Z2269,Z2269⟩,⟨Z3352,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z466,(R (R Z4871 u38 38) u102 102),Z466,Z466⟩,⟨(R (R u27 Z1383 27) u31 31),(R (R Z5796 u38 38) u102 102),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6721,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3635,(R Z7667 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z594,Z5060,Z594,Z594⟩,⟨(R (R Z1631 u16 16) u31 31),(R (R Z6112 u16 16) u80 80),(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨(R u124 Z2669 124),Z6896,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3974⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4334 u38 38) u102 102),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1024,(R Z5270 u100 100),Z1024,Z1024⟩,⟨Z2159,(R (R Z6340 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u124 Z3092 124),Z7250,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4757,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1209,Z5488,Z1209,Z1209⟩,⟨(R u109 Z2316 109),Z6522,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R (R Z7451 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z499,(R (R Z4928 u38 38) u102 102),Z499,Z499⟩,⟨(R u124 Z1458 124),Z5992,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2523 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3729,Z7753,Z3729,Z3729⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5091,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6156,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,Z4030⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4429 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1065,(R Z5329 u20 20),Z1065,Z1065⟩,⟨Z2188,Z6380,Z2188,Z2188⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7318,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z356,(R Z4788 u20 20),Z356,Z356⟩,⟨Z1322,(R (R Z5553 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6564,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3500,(R (R Z7478 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u27 Z522 27),Z4960,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1495 93),Z6038,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2555 113),Z6829,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3795⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5120,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u35 Z1828 35),Z6208,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u120 Z2880 120),Z7016,(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R (R Z4086 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),Z5141,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1834,Z6222,Z1834,Z1834⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7068 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z178,Z4448,Z178,Z178⟩,⟨(R u93 Z1083 93),(R Z5335 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u35 Z2198 35),Z6390,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),Z7346,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z365,Z4799,Z365,Z365⟩,⟨Z1332,(R Z5598 u100 100),Z1332,Z1332⟩,⟨(R u109 Z2362 109),Z6610,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3540,(R (R Z7486 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z543,(R (R Z4970 u38 38) u102 102),Z543,Z543⟩,⟨(R u29 Z1501 29),Z6048,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2575,Z6841,Z2575,Z2575⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R (R (R Z5199 u20 20) u38 38) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1993 39),Z6270,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2975 124),Z7152,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4562 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5383 u20 20) u38 38) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2246,Z6432,Z2246,Z2246⟩,⟨Z3319,(R (R Z7416 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z406,Z4831,Z406,Z406⟩,⟨(R u27 Z1362 27),(R Z5711 u100 100),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2473,Z6660,Z2473,Z2473⟩,⟨Z3596,(R Z7633 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z574,(R Z5014 u100 100),Z574,Z574⟩,⟨(R u93 Z1581 93),Z6084,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,Z6867,Z2628,Z2628⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4278 u20 20) u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z5229,Z969,Z969⟩,⟨(R u109 Z2121 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3081 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z290,Z4736,Z290,Z290⟩,⟨(R Z1172 u31 31),Z5437,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u124 Z2278 124),(R Z6476 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3366,(R (R Z7436 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z478,Z4910,Z478,Z478⟩,⟨(R u27 Z1419 27),Z5954,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u113 Z2510 113),Z6738,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,Z7691,Z3644,Z3644⟩⟩,⟨⟨Z606,Z5067,Z606,Z606⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6122 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2713 113),Z6922,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,(R (R Z5280 u38 38) u102 102),Z1035,Z1035⟩,⟨Z2175,(R (R Z6348 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3097 124),Z7291,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z334,Z4769,Z334,Z334⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5514,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2321 109),Z6538,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R (R Z7465 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z504,(R Z4939 u20 20),Z504,Z504⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2528 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3758,Z7802,Z3758,Z3758⟩⟩,⟨⟨(R Z692 u16 16),Z5097,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u39 (R u35 Z1770 35) 39),(R (R Z6176 u16 16) u80 80),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u120 Z2817 120),Z6964,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4060 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R (R Z6236 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2921 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z188,(R Z4516 u100 100),Z188,Z188⟩,⟨Z1098,(R Z5345 u20 20),Z1098,Z1098⟩,⟨(R Z2212 u47 47),Z6398,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z374 u16 16),Z4806,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1344,Z5603,Z1344,Z1344⟩,⟨(R u109 Z2421 109),Z6618,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3550,Z7497,Z3550,Z3550⟩⟩,⟨⟨Z556,Z4980,Z556,Z556⟩,⟨(R u29 Z1505 29),(R Z6056 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2579 49),Z6846,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4233,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z5208,Z923,Z923⟩,⟨(R u39 Z2035 39),Z6284,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),Z7177,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z249,(R (R Z4594 u38 38) u102 102),Z249,Z249⟩,⟨(R Z1147 u88 88),(R Z5398 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2253,Z6444,Z2253,Z2253⟩,⟨Z3325,(R (R Z7421 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z441 65),Z4852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1369 27),(R (R Z5720 u38 38) u102 102),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2484 u80 80),Z6678,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3616,(R Z7644 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z581,(R (R Z5024 u38 38) u102 102),Z581,Z581⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6874,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R Z4294 u20 20),Z88,Z88⟩,⟨Z985,Z5240,Z985,Z985⟩,⟨Z2136,(R (R Z6324 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3085 124),Z7224,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4741 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1195 u88 88),Z5459,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u124 Z2287 124),(R Z6489 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3395,(R (R Z7442 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z489,Z4916,Z489,Z489⟩,⟨Z1451,(R (R Z5972 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u113 Z2514 113),Z6754,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3694,Z7742,Z3694,Z3694⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5078 u20 20) u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2734,Z2734⟩,(R Z4009 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4381 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1039,(R Z5314 u20 20),Z1039,Z1039⟩,⟨Z2180,(R Z6356 u88 88),Z2180,Z2180⟩,⟨(R u124 Z3101 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4774 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5533 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2325 109),Z6546,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R (R Z7469 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z508,(R Z4945 u20 20),Z508,Z508⟩,⟨(R u93 Z1488 93),Z6016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),Z6805,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3764,Z7818,Z3764,Z3764⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5106 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u35 Z1821 35),Z6184,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u120 Z2868 120),(R Z6975 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5160 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6244,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2939 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z192 u100 100),Z4528,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1107,(R (R (R Z5364 u20 20) u38 38) u102 102),Z1107,Z1107⟩,⟨(R Z2237 u99 99),Z6410,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 Z3274 63),(R (R Z7404 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z383,(R Z4816 u100 100),Z383,Z383⟩,⟨Z1350,(R (R Z5618 u38 38) u102 102),Z1350,Z1350⟩,⟨(R (R Z2457 u16 16) u47 47),Z6630,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3569,Z7520,Z3569,Z3569⟩⟩,⟨⟨(R Z562 u91 91),Z4985,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6064,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6858,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4256 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z5215,Z930,Z930⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z6298 u16 16) u80 80),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨Z268,(R (R Z4604 u38 38) u102 102),Z268,Z268⟩,⟨Z1154,(R (R Z5422 u38 38) u102 102),Z1154,Z1154⟩,⟨(R Z2263 u60 60),(R Z6456 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3337,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z459,(R Z4862 u100 100),Z459,Z459⟩,⟨(R u27 Z1380 27),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3620,(R Z7649 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z590 u16 16),(R Z5057 u20 20),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1628 u31 31),Z6106,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u124 Z2663 124),Z6887,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4326,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1018,Z5261,Z1018,Z1018⟩,⟨Z2151,(R (R Z6332 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3089 124),Z7240,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z308,Z4753,Z308,Z308⟩,⟨(R Z1199 u88 88),(R (R Z5474 u38 38) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2313 109),Z6512,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7447 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z496,Z4924,Z496,Z496⟩,⟨(R u124 Z1455 124),(R Z5984 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2519 113),Z6772,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,Z7747,Z3719,Z3719⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5083 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6150,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u120 Z2773 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,Z4402,Z163,Z163⟩,⟨(R u29 Z1044 29),(R Z5321 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2185,Z6364,Z2185,Z2185⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7306 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4784 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1311,(R (R (R Z5542 u38 38) u100 100) u102 102),Z1311,Z1311⟩,⟨(R u45 Z2330 45),Z6554,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R (R Z7474 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z512,(R Z4956 u100 100),Z512,Z512⟩,⟨(R u93 Z1492 93),Z6032,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2552 113),(R Z6822 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3774⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨(R u35 Z1825 35),Z6196,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u120 Z2874 120),Z6995,(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z5194 u20 20),Z883,Z883⟩,⟨(R u39 (R u35 Z1983 35) 39),Z6256,(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨(R u62 Z2953 62),(R Z7107 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z201 1),Z4536,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1116,(R (R (R (R Z5373 u20 20) u38 38) u100 100) u102 102),Z1116,Z1116⟩,⟨(R Z2241 u99 99),Z6424,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3309 124),(R (R Z7410 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4821,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,Z5633,Z1356,Z1356⟩,⟨Z2466,Z6648,Z2466,Z2466⟩,⟨Z3589,Z7585,Z3589,Z3589⟩⟩,⟨⟨Z567,Z5005,Z567,Z567⟩,⟨(R u93 Z1529 93),Z6076,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2605 113),Z6863,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4270 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z5224,Z934,Z934⟩,⟨(R u45 Z2084 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z281,Z4676,Z281,Z281⟩,⟨Z1161,Z5432,Z1161,Z1161⟩,⟨(R u124 Z2271 124),(R Z6468 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3353,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z471,Z4884,Z471,Z471⟩,⟨(R (R u27 Z1386 27) u31 31),(R (R Z5797 u38 38) u102 102),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3637,(R Z7668 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z595,Z5062,Z595,Z595⟩,⟨Z1639,Z6114,Z1639,Z1639⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4336 u38 38) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,(R Z5271 u100 100),Z1025,Z1025⟩,⟨Z2161,(R (R Z6341 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u124 Z3093 124),Z7266,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z328,(R Z4758 u100 100),Z328,Z328⟩,⟨Z1215,Z5489,Z1215,Z1215⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,(R (R Z7452 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z500,Z4930,Z500,Z500⟩,⟨(R u124 Z1459 124),Z5998,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2524 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5092 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6164,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 Z2802 63),(R (R Z6945 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4032⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4430 u100 100),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7325,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z357,(R (R Z4789 u20 20) u100 100),Z357,Z357⟩,⟨Z1323,(R (R Z5554 u38 38) u102 102),Z1323,Z1323⟩,⟨(R u45 Z2336 45),Z6602,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3505,(R (R Z7480 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u27 Z528 27),Z4961,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u93 Z1496 93),Z6040,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2556 113),Z6831,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3797⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5121,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1830,Z6210,Z1830,Z1830⟩,⟨(R u120 Z2883 120),Z7017,(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32227 ok32227)
