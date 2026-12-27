import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s18690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698303697944592) (lf 57349) (lf 57349)) (node (lf 3825524773) (lf 747687708499165220) (lf 3825524773) (lf 3825524773)) (lf 119310502109321) (lf 14093884496544902398014)) (node (node (lf 110510650499207) (lf 1080969473886257176) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105872015) (lf 9076545756577952743432) (lf 105015105872015) (lf 105015105872015)) (lf 135804250415303) (lf 3457327)) (node (node (lf 97316511015049) (lf 131955757334556) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424633159703) (lf 6789194535126662774806) (lf 65424633159703) (lf 65424633159703)) (lf 6510288977) (lf 3252619)) (node (node (lf 5973155865) (lf 139654084493438) (lf 5973155865) (lf 5973155865)) (node (lf 1581245) (lf 972885277557784644) (lf 1581245) (lf 1581245)) (lf 140203907735727) (lf 864785697394393132))) (node (node (node (lf 1335443) (lf 900815592649768976) (lf 1335443) (lf 1335443)) (node (lf 10920724719606016802824) (lf 972868789379727398) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 59928551661581) (lf 17248952513)) (node (node (lf 13624270987) (lf 94563637493788) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 9076536751577721241612) (lf 132503030849709) (lf 132503030849709)) (lf 6510288921) (lf 3473723)) (node (node (lf 29139004465171) (lf 8265060173910305767468) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 7305703376888051138596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892515) (lf 864780748316999696)) (node (node (lf 972878684850651272) (lf 882790748243132424) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575599) (lf 16577896691) (lf 1008905283517022260))) (node (node (node (lf 11074117765) (lf 131954818285584) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 101165472284728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 130855441318030) (lf 3178761)) (node (node (lf 774698310208405636) (lf 98961684070428) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7717969971) (lf 738668409583337486) (lf 7717969971) (lf 7717969971)) (lf 1810643) (lf 3211591)) (node (node (lf 98966248267922) (lf 900819993112264756) (lf 98966248267922) (lf 98966248267922)) (node (lf 532537) (lf 882795692287361060) (lf 532537) (lf 532537)) (lf 16040911015) (lf 878307490654584856)) (node (node (lf 794641) (lf 85221547048972) (lf 794641) (lf 794641)) (lf 1153027620231151800) (lf 7986667575) (lf 131954281570368))) (node (node (node (lf 9597689991) (lf 109961363554328) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 5239505895649074839560) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 3391773)) (node (node (lf 9346855575561) (lf 1008911876090232860) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859493557) (lf 7969732111551181389844) (lf 134702859493557) (lf 134702859493557)) (lf 15101305037) (lf 3490135)) (node (node (lf 963853893275631750) (lf 1008906378532257846) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548443) (lf 1153040262869221412) (lf 1548443) (lf 1548443)) (lf 16175177963) (lf 13423108124)) (node (node (lf 810742502000967812) (lf 738675560972320788) (lf 810742502000967812) (lf 810742502000967812)) (lf 918844288368394372) (lf 974905) (lf 1144031961552699427)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864770297587531792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 882795697320525860) (lf 3288653833) (lf 3288653833)) (lf 118760746303624) (lf 1153061708850118878)) (node (node (lf 110511187435657) (lf 963853888913047576) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781442908838841073806) (lf 1062924286098538504) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076798002144061571270) (lf 3424565)) (node (node (lf 96766755192972) (lf 139654083887132) (lf 96766755192972) (lf 96766755192972)) (node (lf 93696104703966975552176150) (lf 1153040261929697302) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1153045214564942040) (lf 3187075)) (node (node (lf 119307280507029) (lf 1144037459110920276) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 17114718383) (lf 963864884028997667))) (node (node (node (lf 872488965) (lf 7896017190651223769104) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 140748629434406) (lf 11745468587) (lf 11745468587)) (lf 1062962225558880396) (lf 3162371)) (node (node (lf 42334217674763) (lf 810743593928343580) (lf 42334217674763) (lf 42334217674763)) (node (lf 106114751766673) (lf 9076626823570268815372) (lf 106114751766673) (lf 106114751766673)) (lf 119311441666201) (lf 3408193)) (node (node (lf 29139004465157) (lf 9371954890327439704108) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 9076590807967389319204) (lf 1515577) (lf 1515577)) (lf 1990851) (lf 1008895936393117712)) (node (node (lf 10478164998020038557708) (lf 1098963530357309448) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 17114325167) (lf 7852679253) (lf 864791194952532022))) (node (node (node (lf 13221798021) (lf 1008885487811330064) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 972885282054144068) (lf 95119232770189) (lf 95119232770189)) (lf 184724396580940) (lf 3244301)) (node (node (lf 918828891447050372) (lf 1144013269854748700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 9076536752677232869390) (lf 12282388627) (lf 12282388627)) (lf 1827019) (lf 3342663)) (node (node (lf 1237015) (lf 963880283500363828) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 891802891542118436) (lf 106115288719513) (lf 106115288719513)) (lf 1108016365720617126) (lf 1008895936929988632)) (node (node (lf 319523) (lf 1107970729880502284) (lf 319523) (lf 319523)) (lf 565315) (lf 135805995245751) (lf 112163609403468))) (node (node (node (lf 10134610055) (lf 131951596109848) (lf 10134610055) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 630578719991365640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 102762974726246480931749908) (lf 3359007)) (node (node (lf 3288473615) (lf 13422460956) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 6125057705276382412822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523620447) (lf 3440987)) (node (node (lf 963870385950048390) (lf 1008916280579457088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 9076590809066900946982) (lf 1466539) (lf 1466539)) (lf 16175177901) (lf 117653515821084)) (node (node (lf 8412526040113556504708) (lf 972862741596012564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 1693418338862694456) (lf 131956428505155)))) (node (node (node (node (lf 1335429) (lf 1008885487810871312) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 972867689868099620) (lf 3288637449) (lf 3288637449)) (lf 1679563) (lf 1148553160883421374)) (node (node (lf 900803498022609030) (lf 1080987066072563736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719405) (lf 6051207673089068548108) (lf 3288719405) (lf 3288719405)) (lf 9076798002144061472918) (lf 3408183)) (node (node (lf 1543675923) (lf 8264952087519248678956) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 7305658340891777351716) (lf 135802102669491) (lf 135802102669491)) (lf 1594336947366019106) (lf 3383707)) (node (node (lf 101715094446217) (lf 698134917183275016) (lf 101715094446217) (lf 101715094446217)) (lf 8523358271) (lf 141303419363505) (lf 819750800632234030))) (node (node (node (lf 4630618117) (lf 8264961079325340647440) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 96767425773616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16040681671) (lf 3227907)) (node (node (lf 42334217805837) (lf 95663149137948) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 1153056753933271052) (lf 864788446912544912) (lf 864788446912544912)) (lf 119311374549144) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 8264961095818015064110) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 828752496758816804) (lf 3825655861) (lf 3825655861)) (lf 15906676933) (lf 89620398440472)) (node (node (lf 237593) (lf 698140415009931276) (lf 237593) (lf 237593)) (lf 106115691389105) (lf 16443547829) (lf 1008913531129298998))) (node (node (node (lf 2617319431) (lf 9371909838938003128336) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 1107993270875504708) (lf 130304007577741) (lf 130304007577741)) (lf 1513262256791060496) (lf 3260687)) (node (node (lf 3154239499) (lf 963870381587218460) (lf 3154239499) (lf 3154239499)) (node (lf 93089501971846011145191444) (lf 9076626824669780443150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663131) (lf 3244369)) (node (node (lf 84023517546404981246148614) (lf 8265060178308352278580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532897432) (lf 1153030367264423972) (lf 105565532897432) (lf 105565532897432)) (lf 15906726091) (lf 1143997876692082712)) (node (node (lf 1368227) (lf 738675560569667598) (lf 1368227) (lf 1368227)) (lf 1614019) (lf 135805189939383) (lf 117653516222499))) (node (node (node (lf 13355901063) (lf 1080959578281459736) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221931) (lf 6789140484234552836104) (lf 131403519221931) (lf 131403519221931)) (lf 48934106488855) (lf 3326247)) (node (node (lf 3288473613) (lf 139651399532572) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 7305649325995941199894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1040479) (lf 3514795)) (node (node (lf 48929945346069) (lf 8265105220901695832128) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 1153051258119880742) (lf 4362575925) (lf 4362575925)) (lf 8855504637150434525356) (lf 123151745310748)) (node (node (lf 127005875364007) (lf 738675561106538518) (lf 127005875364007) (lf 127005875364007)) (lf 14430052551) (lf 17248985309) (lf 1144037463741677664)))) (node (node (node (node (lf 1335431) (lf 7527046280379342618640) (lf 1335431) (lf 1335431)) (node (lf 303113) (lf 792724804284579878) (lf 303113) (lf 303113)) (lf 44535388921925) (lf 141304358904033)) (node (node (lf 9597722763) (lf 819749693805658140) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 7231862344203410636812) (lf 4362477613) (lf 4362477613)) (lf 5973401685) (lf 3522871)) (node (node (lf 14161207443) (lf 963880282963492908) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9076545771971115532324) (lf 135802102669479) (lf 135802102669479)) (lf 1876163) (lf 3506559)) (node (node (lf 828746454143238280) (lf 738675560167014408) (lf 828746454143238280) (lf 828746454143238280)) (lf 516143) (lf 132507124990128) (lf 1008913530592428078))) (node (node (node (lf 10000343173) (lf 1080969473349386256) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 1107982275759226928) (lf 59926672416805) (lf 59926672416805)) (lf 16040648847) (lf 3350935)) (node (node (lf 112709673787531) (lf 1144009971319816220) (lf 112709673787531) (lf 112709673787531)) (node (lf 1080969475564863632) (lf 6493992582353198022670) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 680011) (lf 3260741)) (node (node (lf 99516071190675) (lf 131954818531374) (lf 99516071190675) (lf 99516071190675)) (node (lf 466999) (lf 9002839860469435924516) (lf 466999) (lf 466999)) (lf 15369543845) (lf 783715955561054232)) (node (node (lf 204817) (lf 792718755963994124) (lf 204817) (lf 204817)) (lf 141300197728441) (lf 7986896983) (lf 963875879145463872))) (node (node (node (lf 4764852231) (lf 774702701744455704) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 135250333057104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1089988771729391762) (lf 3211543)) (node (node (lf 9731956871) (lf 109964048203804) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740197) (lf 6493992585651732906004) (lf 101716973740197) (lf 101716973740197)) (lf 6510321693) (lf 3490133)) (node (node (lf 118207768879239) (lf 109963377279030) (lf 118207768879239) (lf 118207768879239)) (node (lf 11585104751533025017898) (lf 1098968476817162276) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1071986469458493610) (lf 100060054863900)) (node (node (lf 3557138469) (lf 882790748645785614) (lf 3557138469) (lf 3557138469)) (lf 1613893) (lf 1112522164304265398) (lf 123158389325908))) (node (node (node (lf 1140924421) (lf 9371765728147973521432) (lf 1140924421) (lf 1140924421)) (node (lf 131403519221903) (lf 6494001586253917896712) (lf 131403519221903) (lf 131403519221903)) (lf 103366625961301253300994070) (lf 3391789)) (node (node (lf 5435957257) (lf 123151745450012) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508519) (lf 8781388851895389683734) (lf 65424767508519) (lf 65424767508519)) (lf 1827031) (lf 3309933)) (node (node (lf 3825410069) (lf 1008923977697722454) (lf 3825410069) (lf 3825410069)) (node (lf 4094074909) (lf 8707691961886615994416) (lf 4094074909) (lf 4094074909)) (lf 16175194347) (lf 139646432993308)) (node (node (lf 1035923583015338118) (lf 891797948437413910) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8486466154191170060422) (lf 140753864851644) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 90117) (lf 783705503086903312) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 792723704772952100) (lf 2617548809) (lf 2617548809)) (lf 118760746303684) (lf 14093884496544365527102)) (node (node (lf 84122371432581) (lf 963880281621315608) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458746023) (lf 1153012773199069192) (lf 131404458746023) (lf 131404458746023)) (lf 119311441649815) (lf 3506479)) (node (node (lf 97316510998665) (lf 1144031961552699420) (lf 97316510998665) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 9076590800270807924758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 12986944728738600517712) (lf 3424633)) (node (node (lf 84628054252196339615170568) (lf 1080987069562224716) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685058221) (lf 8707836088069808390212) (lf 12685058221) (lf 12685058221)) (lf 16175194287) (lf 918828892922937388))) (node (node (node (lf 1597587) (lf 7895990169053459496976) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1062940781927301158) (lf 3154485291) (lf 3154485291)) (lf 130305886822541) (lf 17248821441)) (node (node (lf 7453250302387237781643) (lf 1008900880973791260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751783057) (lf 1153011673955860492) (lf 106114751783057) (lf 106114751783057)) (lf 12691792317210438565912) (lf 3522875)) (node (node (lf 46731190509587) (lf 1080976072298299436) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 792723699739787300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990891) (lf 878307490117713936)) (node (node (lf 1269907) (lf 85221278613512) (lf 1269907) (lf 1269907)) (lf 17114341567) (lf 16443662547) (lf 1008905279020490804))) (node (node (node (lf 13221601413) (lf 1144024266179592208) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 972878684984377400) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130856783528078) (lf 3211529)) (node (node (lf 918813498284261508) (lf 963869282075574300) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 7969732108252646506510) (lf 12282405043) (lf 12282405043)) (lf 1810635) (lf 3227975)) (node (node (lf 810731505810817156) (lf 8264961099116549947444) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466969) (lf 7969876235535350530084) (lf 466969) (lf 466969)) (lf 16577781959) (lf 918841536568459288)) (node (node (lf 794689) (lf 972862741059141644) (lf 794689) (lf 794689)) (lf 1153027620231151792) (lf 69826975031351) (lf 1144019869408149568))) (node (node (node (lf 10134560903) (lf 83568521084952) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 6051162634893771505672) (lf 61026184060943) (lf 61026184060943)) (lf 102762974726248130400632900) (lf 3440925)) (node (node (lf 1140973581) (lf 131954280759324) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 9002749779680795328532) (lf 101716973625493) (lf 101716973625493)) (lf 1843421) (lf 3277145)) (node (node (lf 963870386017198226) (lf 8265105215404137693238) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564851) (lf 1153051257985663012) (lf 1564851) (lf 1564851)) (lf 16175177957) (lf 13423370268)) (node (node (lf 1026919682631049378) (lf 747682760227078164) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8412634141899923931268) (lf 958553) (lf 1144031961552699459)))) (node (node (node (node (lf 1106053) (lf 109960826683408) (lf 1106053) (lf 1106053)) (node (lf 401447) (lf 891802896575283236) (lf 401447) (lf 401447)) (lf 118760746287240) (lf 1153061708850118846)) (node (node (lf 684626317392527492) (lf 1008889885857841176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8781505959783715651726) (lf 6051171644292049518604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8191327264458147414166) (lf 3506485)) (node (node (lf 96766755192968) (lf 8264925065921484406828) (lf 96766755192968) (lf 96766755192968)) (node (lf 93696104730989123407757334) (lf 6494001601647080685604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 140752589668572) (lf 3219847)) (node (node (lf 101715094462601) (lf 1080987070233313366) (lf 101715094462601) (lf 101715094462601)) (lf 4362592311) (lf 9372026984762366017710) (lf 1008913530458210348))) (node (node (node (lf 1409359877) (lf 8264952072126085890064) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 828759098861748272) (lf 11611234443) (lf 11611234443)) (lf 1062970472097464460) (lf 3187075)) (node (node (lf 24740957921293) (lf 819750793317302300) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607917) (lf 7969876222341210996748) (lf 132504104607917) (lf 132504104607917)) (lf 123709622395033) (lf 3473729)) (node (node (lf 46731190509573) (lf 900818893197967406) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558581) (lf 1153018272636338212) (lf 35737953558581) (lf 35737953558581)) (lf 1990819) (lf 1008913528579162128)) (node (node (lf 188431) (lf 1107970729612066824) (lf 188431) (lf 188431)) (lf 1144019871287656622) (lf 7852679221) (lf 100066497560630))) (node (node (node (lf 7231862348606289805445) (lf 131951059697680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1062957274601717828) (lf 97318390243469) (lf 97318390243469)) (lf 1513262256791060496) (lf 3326221)) (node (node (lf 918828891648401540) (lf 864791188308672540) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929043885775664726162) (lf 1153011674090078222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1826971) (lf 3244363)) (node (node (lf 3691192343) (lf 1008916279774150708) (lf 3691192343) (lf 3691192343)) (node (lf 106115288703129) (lf 7969885242734605287460) (lf 106115288703129) (lf 106115288703129)) (lf 1925227) (lf 1008889885857701912)) (node (node (lf 352291) (lf 140747891376140) (lf 352291) (lf 352291)) (lf 581699) (lf 140204310323415) (lf 123158725681248))) (node (node (node (lf 11208351879) (lf 1143997876691763224) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 8707493781512778776584) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 102762974726248130400518164) (lf 3440927)) (node (node (lf 5435957263) (lf 117661166649372) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 6493992586751244533782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 794719) (lf 3490139)) (node (node (lf 1253401) (lf 131954818678848) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 1153018272770555942) (lf 1466523) (lf 1466523)) (lf 15906676941) (lf 117653516083228)) (node (node (lf 1368103) (lf 1062934734143586324) (lf 1368103) (lf 1368103)) (lf 1468220762288046086) (lf 1040507) (lf 131956429316192)))) (node (node (node (node (lf 1597573) (lf 131951059238928) (lf 1597573) (lf 1597573)) (node (lf 401445) (lf 1062939682415673380) (lf 401445) (lf 401445)) (lf 1925323) (lf 17249067249)) (node (node (lf 900803498022609028) (lf 9371954879332323426328) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 35737416622125) (lf 6125057699778824273932) (lf 35737416622125) (lf 35737416622125)) (lf 9076798001593970114710) (lf 3424567)) (node (node (lf 10134659219) (lf 900819992575393836) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 747687703466000420) (lf 105015777091735) (lf 105015777091735)) (lf 1892581) (lf 3408255)) (node (node (lf 119307280490633) (lf 698136016694919176) (lf 119307280490633) (lf 119307280490633)) (lf 4228309039) (lf 141303419347121) (lf 864786796906020910))) (node (node (node (lf 4630683653) (lf 1080963975791165456) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 972874286937866288) (lf 1417261) (lf 1417261)) (lf 13624729743) (lf 3260675)) (node (node (lf 80999653353768227677749252) (lf 963865983540641820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880044) (lf 6051198666989325418510) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1008925627905540248) (lf 3178821)) (node (node (lf 83418980732527781374738436) (lf 8265006131814288850990) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543159) (lf 7969822192339821985828) (lf 4362543159) (lf 4362543159)) (lf 15906676901) (lf 83567380234264)) (node (node (lf 237585) (lf 738675560435449868) (lf 237585) (lf 237585)) (lf 141300197744825) (lf 134706416615604) (lf 1144014371850010678))) (node (node (node (lf 4764803079) (lf 1080987065535692816) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 140750776918086) (lf 130303739076749) (lf 130303739076749)) (lf 5839167571) (lf 3178773)) (node (node (lf 3154239495) (lf 1008906378532012060) (lf 3154239495) (lf 3154239495)) (node (lf 93091568025198314593337380) (lf 9002983963562884136974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 999920077649821850) (lf 3375445)) (node (node (lf 100615582834835) (lf 1080987067951611956) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532881048) (lf 972867685371740196) (lf 105565532881048) (lf 105565532881048)) (lf 15906726059) (lf 94568939094044)) (node (node (lf 1400995) (lf 747682759824424974) (lf 1400995) (lf 1400995)) (lf 1630403) (lf 1144050111280365782) (lf 117653516222531))) (node (node (node (lf 13356032135) (lf 8264952076524132401176) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 738665111048454152) (lf 97318524477583) (lf 97318524477583)) (lf 65426915254295) (lf 3424553)) (node (node (lf 5435957261) (lf 1008918473160097820) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 738672807629848598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101321431) (lf 3195235)) (node (node (lf 1677910025) (lf 1080987068756918336) (lf 1677910025) (lf 1677910025)) (node (lf 4362575917) (lf 7231952435987167510576) (lf 4362575917) (lf 4362575917)) (lf 1957999) (lf 123158389325852)) (node (node (lf 127005875298439) (lf 747682760361295894) (lf 127005875298439) (lf 127005875298439)) (lf 15503794375) (lf 17248985277) (lf 684626310076760080)))) (node (node (node (node (lf 1597575) (lf 7895981161854204739600) (lf 1597575) (lf 1597575)) (node (lf 466993) (lf 828753601303609382) (lf 466993) (lf 466993)) (lf 59928820162629) (lf 141304358904001)) (node (node (lf 11476770955) (lf 864785690750451740) (lf 11476770955) (lf 11476770955)) (node (lf 3288702993) (lf 7305649320498383061004) (lf 3288702993) (lf 3288702993)) (lf 6510288983) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 1008916279237279788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 1153012775078117412) (lf 135802102669463) (lf 135802102669463)) (lf 1876131) (lf 3539327)) (node (node (lf 972861642219094152) (lf 747682759421771784) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523341871) (lf 1153054011731837104) (lf 131953073610798))) (node (node (node (lf 11074084997) (lf 109960827142160) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 140749300785200) (lf 59926672416781) (lf 59926672416781)) (lf 16040845455) (lf 3449251)) (node (node (lf 95117487743109) (lf 819754091852234780) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 6789140487533087719438) (lf 1466419) (lf 1466419)) (lf 1007699) (lf 3293509)) (node (node (lf 99516071190661) (lf 8265060175009817395246) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 9076626836764408348708) (lf 4362543157) (lf 4362543157)) (lf 1099008066820014244) (lf 810731500307120152)) (node (node (lf 532505) (lf 828747552983023628) (lf 532505) (lf 532505)) (lf 141300197695665) (lf 7986896951) (lf 1008911880586788928))) (node (node (node (lf 2617434119) (lf 783709901133414424) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 1062968269717995608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 64327403610181) (lf 3277079)) (node (node (lf 11745239183) (lf 918839882200645660) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 6789140490831622602772) (lf 134702591025331) (lf 134702591025331)) (lf 6241820749) (lf 3539285)) (node (node (lf 118209782161559) (lf 1008916279908368438) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1107975676206120996) (lf 1564861) (lf 1564861)) (lf 1941613) (lf 105564055535644)) (node (node (lf 99517413499013) (lf 972862741193359374) (lf 99517413499013) (lf 99517413499013)) (lf 46734412128261) (lf 1144050110474928310) (lf 139648916504660))) (node (node (node (lf 1677860873) (lf 900825488791437336) (lf 1677860873) (lf 1677860873)) (node (lf 96218744414351) (lf 6789149491433807593480) (lf 96218744414351) (lf 96218744414351)) (lf 103367511432038939215151126) (lf 3440941)) (node (node (lf 5436219409) (lf 16106815516) (lf 5436219409) (lf 5436219409)) (node (lf 65424767508503) (lf 9076536757075279380502) (lf 65424767508503) (lf 65424767508503)) (lf 17114587351) (lf 3285391)) (node (node (lf 5972893717) (lf 131955758268502) (lf 5972893717) (lf 5972893717)) (node (lf 4094009373) (lf 9076626843361478115376) (lf 4094009373) (lf 4094009373)) (lf 140203907735783) (lf 783720904101576748)) (node (node (lf 1035927981061849222) (lf 972862741730230294) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 119310502125765) (lf 140753864720572) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 155653) (lf 810727101253779472) (lf 155653) (lf 155653)) (node (lf 319525) (lf 792723702625468452) (lf 319525) (lf 319525)) (lf 110514207752328) (lf 115457101795695841518534718)) (node (node (lf 110510650499205) (lf 1008916277895102488) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 6789194527430081380360) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415255) (lf 3375413)) (node (node (lf 79724123619464) (lf 131956428505116) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 9076626829067826954262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1153045214564942040) (lf 3449251)) (node (node (lf 84122774184073) (lf 9371954907919625748556) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548469) (lf 1062968266563715152) (lf 1548469) (lf 1548469)) (lf 17114718439) (lf 918841537910636588))) (node (node (node (lf 7158066364012550996100) (lf 8264925050528321617936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 1098969578946330662) (lf 3020251147) (lf 3020251147)) (lf 1062970472097464516) (lf 141303419248833)) (node (node (lf 1155085) (lf 131952938418204) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 6789149493632830849036) (lf 132504104607919) (lf 132504104607919)) (lf 123709622509769) (lf 3350935)) (node (node (lf 46732801122323) (lf 1008900880974118956) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 7969786163542802956324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925315) (lf 109964250185744)) (node (node (lf 1269899) (lf 972862740790706184) (lf 1269899) (lf 1269899)) (lf 12819292335) (lf 1108019665060905138) (lf 1008913530995081268))) (node (node (node (lf 11074183301) (lf 7896125277042280857616) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 891820488761327684) (lf 97318390292621) (lf 97318390292621)) (lf 130856783495310) (lf 3326217)) (node (node (lf 7527046280383705464964) (lf 1008905279020367900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 8707601871202370748430) (lf 12148170899) (lf 12148170899)) (lf 1810587) (lf 3260743)) (node (node (lf 98966046916740) (lf 8265006135112823734324) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719541) (lf 9002893903664964468772) (lf 106115288719541) (lf 106115288719541)) (lf 16577781927) (lf 83568521404440)) (node (node (lf 4362313753) (lf 1062934733606715404) (lf 4362313753) (lf 4362313753)) (lf 1153027620231119024) (lf 140204310421719) (lf 1144019866924638272))) (node (node (node (lf 11208302727) (lf 963853888912588824) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 6124949611188743929864) (lf 61026049810447) (lf 61026049810447)) (lf 102762089264516544363790356) (lf 3490077)) (node (node (lf 44531361898509) (lf 1144019866924613660) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 9002758786880050085908) (lf 134702591025317) (lf 134702591025317)) (lf 1810637) (lf 3359067)) (node (node (lf 7896026202252887867526) (lf 1080987068085829686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 6789194543922755797030) (lf 1564843) (lf 1564843)) (lf 132507057823917) (lf 112163272884252)) (node (node (lf 1026915284114751620) (lf 792718756500865044) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1026930679425286276) (lf 958521) (lf 131956428505123)))) (node (node (node (node (lf 1138821) (lf 79170474573840) (lf 1138821) (lf 1138821)) (node (lf 466983) (lf 90170356006948) (lf 466983) (lf 466983)) (lf 1663051) (lf 1153061708849987774)) (node (node (lf 900799099506311300) (lf 8265105198911463276568) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715618958) (lf 6789041407241773760524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9076798002144061571222) (lf 3522869)) (node (node (lf 96766755176584) (lf 900818893063749676) (lf 96766755176584) (lf 96766755176584)) (node (lf 101717107957927) (lf 6789149506826970382372) (lf 101717107957927) (lf 101717107957927)) (lf 140752589668568) (lf 3416479)) (node (node (lf 119307280507017) (lf 9371954913417183887446) (lf 119307280507017) (lf 119307280507017)) (lf 4362592303) (lf 141303419363565) (lf 1144008874291871788))) (node (node (node (lf 4630585349) (lf 900819990696345616) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 882802294390292528) (lf 15772000427) (lf 15772000427)) (lf 8707854107422429315212) (lf 3195139)) (node (node (lf 42333143965709) (lf 864786790262095900) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030833297) (lf 972854491232206860) (lf 132503030833297) (lf 132503030833297)) (lf 123159866687688) (lf 3506497)) (node (node (lf 46732801187861) (lf 8264952088618760306734) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 7231952429390097743908) (lf 3825655861) (lf 3825655861)) (lf 8929278100447367282850) (lf 131951059296272)) (node (node (lf 4228046863) (lf 140747891343368) (lf 4228046863) (lf 4228046863)) (lf 1581121) (lf 7852433461) (lf 1008906383028650038))) (node (node (node (lf 1006706695) (lf 8265105194513416765456) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 1071964473856475204) (lf 130304007577765) (lf 130304007577765)) (lf 184723389906960) (lf 3162383)) (node (node (lf 1171471) (lf 109963377033244) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7969822180245194080270) (lf 1482805) (lf 1482805)) (lf 1728715) (lf 3178833)) (node (node (lf 5838675991) (lf 131954818580532) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897460) (lf 9002902910864219226148) (lf 105565532897460) (lf 105565532897460)) (lf 7449976939) (lf 1008913529116033048)) (node (node (lf 417827) (lf 698139315632504846) (lf 417827) (lf 417827)) (lf 614467) (lf 140204310323383) (lf 1008918479804039244))) (node (node (node (lf 13355835527) (lf 8264916047727113371672) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 6125057697579801018376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1761367) (lf 3490079)) (node (node (lf 1140957193) (lf 123158724870172) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 6789140491931134230550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523604055) (lf 3318163)) (node (node (lf 1677910037) (lf 8265060184905422045248) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 9076626837863919976486) (lf 1400987) (lf 1400987)) (lf 15906676909) (lf 123151745048604)) (node (node (lf 3691372583) (lf 1071941933398343700) (lf 3691372583) (lf 3691372583)) (lf 179225160597510) (lf 1007731) (lf 1144037461594194016)))) (node (node (node (node (lf 1138823) (lf 1143993478645252112) (lf 1138823) (lf 1138823)) (node (lf 3825508361) (lf 1107975678689460260) (lf 3825508361) (lf 3825508361)) (lf 1663115) (lf 17249067233)) (node (node (lf 1006739467) (lf 783720896249823260) (lf 1006739467) (lf 1006739467)) (node (lf 4362477615) (lf 6493992581253686394892) (lf 4362477615) (lf 4362477615)) (lf 1777753) (lf 3473719)) (node (node (lf 14161191059) (lf 8264961094718503436332) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 7969741127546529169444) (lf 135802505339063) (lf 135802505339063)) (lf 1925349) (lf 3441023)) (node (node (lf 119309428007061) (lf 698139315229851656) (lf 119309428007061) (lf 119309428007061)) (lf 516151) (lf 140753663541484) (lf 95668451049518))) (node (node (node (lf 4630814725) (lf 7896071233846752313360) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1062946279485440048) (lf 26941055131685) (lf 26941055131685)) (lf 16040681615) (lf 3293443)) (node (node (lf 81000833945388945089052676) (lf 1008901980485435420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961229026328720) (lf 6051207674188580175886) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 778333) (lf 3195205)) (node (node (lf 83418980840614172431630340) (lf 963880283097710638) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 8707691955289546227748) (lf 4362543159) (lf 4362543159)) (lf 16443547845) (lf 107212584484888)) (node (node (lf 532509) (lf 738667312957390860) (lf 532509) (lf 532509)) (lf 141300197744817) (lf 2023543) (lf 105564055699520))) (node (node (node (lf 1543626759) (lf 9371954874934276915216) (lf 1543626759) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 129752774836304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7718215763) (lf 3195157)) (node (node (lf 9961448974183116652550) (lf 131953609588764) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 9076770939857856561166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 3391829)) (node (node (lf 118207768879251) (lf 9371954894725486215220) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 1062939679261327396) (lf 516147) (lf 516147)) (lf 16040943819) (lf 98966985670684)) (node (node (lf 1466531) (lf 792718756098211854) (lf 1466531) (lf 1466531)) (lf 1663171) (lf 1144050111280365750) (lf 123156241842260))) (node (node (node (lf 7305658333200028598407) (lf 8264961083723387158552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 7969732104954111623176) (lf 131403519221927) (lf 131403519221927)) (lf 65426780905495) (lf 3457321)) (node (node (lf 44533509398541) (lf 131955086163996) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 7969732112650693017622) (lf 1499191) (lf 1499191)) (lf 1843423) (lf 3309923)) (node (node (lf 5972893719) (lf 9371954901322555981888) (lf 5972893719) (lf 5972893719)) (node (lf 4362575901) (lf 828759093828583472) (lf 4362575901) (lf 4362575901)) (lf 69826438324271) (lf 16107462684)) (node (node (lf 819750800901554310) (lf 792718756635082774) (lf 819750800901554310) (lf 819750800901554310)) (lf 15503909063) (lf 16443613373) (lf 6420151563962208682000)))) (node (node (node (node (lf 1335435) (lf 8264916043329066860560) (lf 1335435) (lf 1335435)) (node (lf 401417) (lf 882796796832153638) (lf 401417) (lf 401417)) (lf 44535388872717) (lf 141304358772929)) (node (node (lf 13624254603) (lf 109962705862684) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 738667310071709708) (lf 106114751783085) (lf 106114751783085)) (lf 6510288981) (lf 3391803)) (node (node (lf 1220629) (lf 131954818514988) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 6789194542823244169252) (lf 135801968320663) (lf 135801968320663)) (lf 1990887) (lf 89619861569552)) (node (node (lf 972878684850667668) (lf 792718755695558664) (lf 972878684850667668) (lf 972878684850667668)) (lf 1040447) (lf 140753663541424) (lf 1144009973803499566))) (node (node (node (lf 13221568645) (lf 963880281084444688) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 882806692436803640) (lf 59926403915789) (lf 59926403915789)) (lf 130856783528134) (lf 3514795)) (node (node (lf 112709673787525) (lf 864790088797028380) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 7231862345302922264590) (lf 3691421747) (lf 3691421747)) (lf 12765696389844770111562) (lf 3342661)) (node (node (lf 810731505810817156) (lf 1008901980485746734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 1153022670682914852) (lf 4362543157) (lf 4362543157)) (lf 16577847527) (lf 819738699561877528)) (node (node (lf 794649) (lf 882790748511567884) (lf 794649) (lf 794649)) (lf 869299194305118384) (lf 8523800663) (lf 1008911876090257472))) (node (node (node (lf 4764917767) (lf 819738698689249304) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 1098997066737025112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972254741) (lf 3490073)) (node (node (lf 783705509597364358) (lf 105558753935388) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573477) (lf 7231862348601457147924) (lf 134702322573477) (lf 134702322573477)) (lf 6241820701) (lf 3408215)) (node (node (lf 118209782145171) (lf 131954818596918) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 140748494864420) (lf 1548467) (lf 1548467)) (lf 59930564993069) (lf 105557613084700)) (node (node (lf 125906229502117) (lf 1062934733740933134) (lf 125906229502117) (lf 125906229502117)) (lf 1459208065340948484) (lf 974965) (lf 139646433132611))) (node (node (node (lf 9739988966106397196292) (lf 7896071238244798824472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 747672310303211528) (lf 131403384971431) (lf 131403384971431)) (lf 103367511432038389123694614) (lf 3506477)) (node (node (lf 79724190736521) (lf 139646433132572) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 6494001593950499291158) (lf 30239992635415) (lf 30239992635415)) (lf 2089183) (lf 3482023)) (node (node (lf 48929945329673) (lf 131956429357152) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 9076770958549554233392) (lf 12953559221) (lf 12953559221)) (lf 16175194343) (lf 810742501865848876)) (node (node (lf 8486322024707295297670) (lf 1107970730551590934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 110514274869385) (lf 140753327849660) (lf 8264825971336519286800))))) (node (node (node (node (node (lf 90119) (lf 819734300642738192) (lf 90119) (lf 90119)) (node (lf 3825606695) (lf 828752501791981604) (lf 3825606695) (lf 3825606695)) (lf 972888033719779464) (lf 141304358953199)) (node (node (lf 110511187370117) (lf 131954818351128) (lf 110511187370117) (lf 110511187370117)) (node (lf 7010555477762724118670) (lf 792708306576998408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804116066455) (lf 3391797)) (node (node (lf 792713258540826760) (lf 1144037459110920220) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730989123407855638) (lf 9076770944255903072278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709958095064) (lf 3539321)) (node (node (lf 101715094462613) (lf 131956428505172) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548461) (lf 1153056759033544792) (lf 1548461) (lf 1548461)) (lf 16040911023) (lf 94568939421740))) (node (node (node (lf 1089541) (lf 1080959577744588816) (lf 1089541) (lf 1089541)) (node (lf 7181017131) (lf 140748629696550) (lf 7181017131) (lf 7181017131)) (lf 990904631520952460) (lf 1157564758318907584)) (node (node (lf 42333143932939) (lf 1144008871808172060) (lf 42333143932939) (lf 42333143932939)) (node (lf 132503030849681) (lf 1153012773467504652) (lf 132503030849681) (lf 132503030849681)) (lf 123709622509721) (lf 3375425)) (node (node (lf 46731190542357) (lf 1080987067414741036) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 9002803831672416895012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925283) (lf 918841536031588368)) (node (node (lf 1946329101) (lf 1062934733338279944) (lf 1946329101) (lf 1946329101)) (lf 17114325175) (lf 2007157) (lf 1144013272338382900))) (node (node (node (lf 13221666949) (lf 8265060158517142978576) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 107762542051396) (lf 130304007577771) (lf 130304007577771)) (lf 1071978770662473870) (lf 3195149)) (node (node (lf 918828891648401546) (lf 131953475354652) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 9002749776382260445198) (lf 16308936883) (lf 16308936883)) (lf 1827027) (lf 3293511)) (node (node (lf 98966248267908) (lf 1080969475765305396) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107974297) (lf 9076680879959936892964) (lf 101717107974297) (lf 101717107974297)) (lf 15503777959) (lf 963853888912908312)) (node (node (lf 6510092313) (lf 1071941932861472780) (lf 6510092313) (lf 6510092313)) (lf 1153027620096901296) (lf 140204310421687) (lf 112163609141324))) (node (node (node (lf 13355786375) (lf 1008889885857382424) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 7231754255613330292744) (lf 61026049777679) (lf 61026049777679)) (lf 102762974726248130400632852) (lf 3522845)) (node (node (lf 1140973577) (lf 112163608428572) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 9002803822876323872788) (lf 134702591025301) (lf 134702591025301)) (lf 6510338135) (lf 3391835)) (node (node (lf 963870386017198214) (lf 9371954895824997842998) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564827) (lf 792724799251415078) (lf 1564827) (lf 1564827)) (lf 16175177933) (lf 5637693468)) (node (node (lf 1026919682161262724) (lf 828747553519894548) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1026932878448541828) (lf 729145) (lf 131956429054048)))) (node (node (node (node (lf 1204357) (lf 963849490866077712) (lf 1204357) (lf 1204357)) (node (lf 319497) (lf 90168208523300) (lf 319497) (lf 319497)) (lf 12175328511995280900106) (lf 1153061708313116862)) (node (node (lf 900803497552822404) (lf 1080981568514342936) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 6051198665889813790732) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3359031)) (node (node (lf 1204243) (lf 7527082324569524437036) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 7231871364596804927524) (lf 101717107957911) (lf 101717107957911)) (lf 140752589652184) (lf 3359103)) (node (node (lf 119309428007063) (lf 1144046261780856928) (lf 119309428007063) (lf 119309428007063)) (lf 532543) (lf 132507192107185) (lf 810743601377476654))) (node (node (node (lf 1409392645) (lf 7896026197850478526480) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 891809493645049904) (lf 11745452171) (lf 11745452171)) (lf 1062970472097415308) (lf 3219847)) (node (node (lf 42334217707533) (lf 109962840096796) (lf 42334217707533) (lf 42334217707533)) (node (lf 132504104607889) (lf 8707836057283482812428) (lf 132504104607889) (lf 132504104607889)) (lf 123159866687640) (lf 3522881)) (node (node (lf 46732801122309) (lf 900819992709611566) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772813337) (lf 7305739405685070168100) (lf 31339772813337) (lf 31339772813337)) (lf 16443613413) (lf 131952335257616)) (node (node (lf 1288081174635397134) (lf 698136016963354636) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 11806208975238779568176) (lf 16443662517) (lf 1008906378532118582))) (node (node (node (lf 1543577607) (lf 1080981567977472016) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 1098986071620747332) (lf 103915728511117) (lf 103915728511117)) (lf 184724396580880) (lf 3244303)) (node (node (lf 3154255887) (lf 100061195714588) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 9002839848374808018958) (lf 64324987412517) (lf 64324987412517)) (lf 1728667) (lf 3211601)) (node (node (lf 5838921751) (lf 1144024268595511348) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857240) (lf 9076689887159191650340) (lf 101717040857240) (lf 101717040857240)) (lf 16040960235) (lf 1144003925751349272)) (node (node (lf 1351843) (lf 698140415144149006) (lf 1351843) (lf 1351843)) (lf 680003) (lf 140204310192311) (lf 131955086876748))) (node (node (node (lf 11208417415) (lf 8264925054926368129048) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 6493992579054663139336) (lf 97318524510351) (lf 97318524510351)) (lf 65426915254343) (lf 3309863)) (node (node (lf 44531361882121) (lf 16107765788) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 7231862349700968775702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 778327) (lf 3490145)) (node (node (lf 13745439023113) (lf 1008911876090396736) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295240175770) (lf 140748629082150) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906480301) (lf 123156241842204)) (node (node (lf 10846928735012479320070) (lf 1107970730417373204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1468220762288046086) (lf 17248985325) (lf 1144037459110920259)))) (node (node (node (node (lf 1204359) (lf 900814493138124816) (lf 1204359) (lf 1204359)) (node (lf 466981) (lf 140748495216676) (lf 466981) (lf 466981)) (lf 1679437) (lf 17249067201)) (node (node (lf 2885804043) (lf 810742494416699420) (lf 2885804043) (lf 2885804043)) (node (lf 3288719377) (lf 6789140486433576091660) (lf 3288719377) (lf 3288719377)) (lf 53332287348821) (lf 3506487)) (node (node (lf 12013723795) (lf 8265006130714777223212) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9002758795676143108132) (lf 101717107859607) (lf 101717107859607)) (lf 1990885) (lf 3473791)) (node (node (lf 119309428007049) (lf 698140414741495816) (lf 119309428007049) (lf 119309428007049)) (lf 8523341879) (lf 1153054011731837104) (lf 1008901984982138926))) (node (node (node (lf 9463472261) (lf 8265006115321614434320) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1098975076504469552) (lf 26941055082509) (lf 26941055082509)) (lf 14966907023) (lf 3326211)) (node (node (lf 95117487743115) (lf 131953072652316) (lf 95117487743115) (lf 95117487743115)) (node (lf 1080969475564880016) (lf 6125057700878335901710) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 761931) (lf 3227973)) (node (node (lf 83418980840616371656237060) (lf 1008916279371497518) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825655833) (lf 8781478931584518651940) (lf 3825655833) (lf 3825655833)) (lf 16443547813) (lf 774708756306296856)) (node (node (lf 794653) (lf 747682759690207244) (lf 794653) (lf 794653)) (lf 106115557171377) (lf 8523800691) (lf 105558753960000))) (node (node (node (lf 2617368583) (lf 1144046256412147728) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 134150821412944) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 3277077)) (node (node (lf 9731956875) (lf 1144014369366392860) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 6051207677487115059220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510321749) (lf 3424597)) (node (node (lf 100615582834823) (lf 8265006136212335362102) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 1071946878650286116) (lf 417835) (lf 417835)) (lf 16040943787) (lf 98960543219740)) (node (node (lf 1351717) (lf 828747553117241358) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 1144050111280234678) (lf 123151745450051))) (node (node (node (lf 1122313) (lf 1080963976328036376) (lf 1122313) (lf 1122313)) (node (lf 105015240155279) (lf 1153011673687425032) (lf 105015240155279) (lf 105015240155279)) (lf 103367511432038939215151174) (lf 3375405)) (node (node (lf 3288473609) (lf 117653516222492) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 8707601875600417259542) (lf 31339772698647) (lf 31339772698647)) (lf 17114603743) (lf 3342691)) (node (node (lf 1677893641) (lf 16107765844) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 7969822198936891752496) (lf 4094074925) (lf 4094074925)) (lf 140203907735787) (lf 16106676252)) (node (node (lf 1035927981531652258) (lf 828747553654112278) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14430036103) (lf 140753864851676) (lf 6715299469142098378768)))) (node (node (node (node (lf 1597579) (lf 1080958478232944656) (lf 1597579) (lf 1597579)) (node (lf 466953) (lf 91269867634726) (lf 466953) (lf 466953)) (lf 59928820162573) (lf 17248952545)) (node (node (lf 11476787339) (lf 918828887084204060) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 7969732107153134878732) (lf 97318524526737) (lf 97318524526737)) (lf 5973385241) (lf 3440955)) (node (node (lf 46730922074131) (lf 918828887621337132) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 7231916400593078714404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892547) (lf 107212047613968)) (node (node (lf 972878684850667656) (lf 828747552714588168) (lf 972878684850667656) (lf 972878684850667656)) (lf 12953575607) (lf 111830139851395719213236274) (lf 864790095440904244))) (node (node (node (lf 10000375941) (lf 1008916277358231568) (lf 10000375941) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 891813891691561016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 122059348295822) (lf 3547567)) (node (node (lf 112711552868493) (lf 109963242799132) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717953587) (lf 7305649321597894688782) (lf 7717953587) (lf 7717953587)) (lf 1827037) (lf 3162439)) (node (node (lf 83572884127876) (lf 1080987067548958766) (lf 83572884127876) (lf 83572884127876)) (node (lf 466997) (lf 7305793448880598712356) (lf 466997) (lf 466997)) (lf 16040911047) (lf 864780748853870616)) (node (node (lf 532497) (lf 891797947766325260) (lf 532497) (lf 532497)) (lf 9445602264933595545776) (lf 8523800631) (lf 1008913531800387648))) (node (node (node (lf 4765048839) (lf 864774695634042904) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 140751984877656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 64327403610133) (lf 3375389)) (node (node (lf 1187857) (lf 963875879145439260) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 738671708118220820) (lf 103916265447573) (lf 103916265447573)) (lf 6241755165) (lf 3424599)) (node (node (lf 819738705199775878) (lf 8265060179407863906358) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548459) (lf 9076770951952484466724) (lf 1548459) (lf 1548459)) (lf 1639370194860736556) (lf 107215269134364)) (node (node (lf 125906229436549) (lf 1098963530759962638) (lf 125906229436549) (lf 125906229436549)) (lf 1459212463387459588) (lf 974937) (lf 1008923977362178134))) (node (node (node (lf 84122371432583) (lf 8265006119719660945432) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971407) (lf 7969741112153366380552) (lf 131403384971407) (lf 131403384971407)) (lf 122610110881943) (lf 3359023)) (node (node (lf 97316511015053) (lf 1008923970718318620) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307581975) (lf 9076545764274534137878) (lf 34638307581975) (lf 34638307581975)) (lf 1843297) (lf 3506547)) (node (node (lf 5972893705) (lf 1144037464077221984) (lf 5972893705) (lf 5972893705)) (node (lf 12953559213) (lf 1153056756349190192) (lf 12953559213) (lf 12953559213)) (lf 17114734831) (lf 819749701120606252)) (node (node (lf 3288653861) (lf 140747555692566) (lf 3288653861) (lf 3288653861)) (lf 119310502125705) (lf 134156258083004) (lf 1080947483116503056))))))
set_option maxRecDepth 524288 in
private def p18690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43c09f4c9394e6083c5898c7f19262c8a64bca731692083c589802b02de325c0358ac114e62fec650c6bf0e1219040734c9794e605bc0888b490796083c58981d1043e2cc463f8b2317962d6c60f84750d8a1bec32d815105ea325c0fd4bcb83a22f2a646c48309611b5638686d4984f0f2461344598796323208cc54506322f0a065c0cb09a6046422c4c9f8a46174a649c273192532762308c9b87920f7a123c553048d32665e98c9783ea15041398440992b0eec1a84c9384ea1102648c6070ba507f603781d1063a07f261cc5e51871320e0e88c82991f177c5ad4c8d88e20fba645c5e7166132160288c8503a22c4a644c1d1063a2ea2643c4770dbf12f436f87050dd13216028804f16262bcc641c317175132062f08b5a98ff08745394c438b4214d46214bcb8a8a2f2a63dc195096105c6088817102a111160c88c7a80e30f4c038848707f1110622084c908891936384864c8a9b08ec210854c98b3063c62c4c7d832631ee01c808e814313e40504c7983f231de06d809098eb1c4434d835898e70e8c30d83c2826b04440b8845d006604d2073c0e700f931c61e583ef0d8a1bec32d86c10e161954088815103660bd409882cd069d31be2d085d287d70f2c1f54c2388ea0bec6114c6d80d630ea635cbad18c931262108c4916a931a60e88ba898cf05b456f4c658062044422e81a70265318e56f8a9d18c3069c43043e587a20f9262fc05f0206040454e8ac1012a099c62ecbfb01aa30643614c5b899a13242444c418d6a1c2c02f8c4085bf0b7c1a94c59890a0c6c00b4c5784de0dba2afc411088515362a6855e98ab2eb41ef4c5383de09846074c5182220542627c2cd05be0b8456f8b5908c2044409a4c4d8a3e14840124c4b81ce2b02624c5ef16b9091e1378247013e08c2623c627188b138c2d14bcf8e161bcc28845f58ae217d45e74491892201f2621c2e70b6530c6618835098831b045fd4c3f8a9e15c25e5c31903f5190e0c38bca8923190c35a402d805a124261ec1d103f530ee0d58ac09867065c048424f986629cc0738ac100d6083c5894245849e09141b74c3997862d6261bcbab0d8130d6173814298670184560806303562bca618c3bb16b930be2eb85d90a7a2df2616c3dd0c5718ac35945238a46162a615c1c90a2112461e4845b07bd123e24784c7092130a62d085350a59309e22e83de984b0f2402e84751847307c179815097df14d45f74c218bce178c59882e716b10bce17986c4983f11d41f74c1d831a018c04743258a86019c1fc432386460d8c1924c1b80aa02540044c198e02193a1aec00f0016057a179c6fb0cb50bbe179835d05dd305e27c83f109112ea60398ba8982b13d42854bb789fa15fc304416787522eda0b1c4bf018b0e9c3064015806e022c00a80c4802f059c00b81629827073c02081e09823104421f40a1888a10f405080dc83d314e40f44b8f82260582136c26d0bd62e3a607c09901b9176e2d085b28baf175c28e85da83fb15140fe4c0d89c2168a603c4bf098610f2287c1c1180d143628784bf0a191a8e38d83590d621a8a605c7150d271c1434948798b8216f443c4c098a7a181c2ea4c07837206cc4334c05838206e40df887e980706fc0dc81b310bd030e0d280c29803074c115802497ff1fcc0db87fc97fb0e841de462b8c561afc5fdc3cb07d92fe627a843e97ef150403281f88c871c2c3214bf597ca1b325f9c6bf0e121902387c70f0e221b4a5f8c229050d1b5e38286d68b13162406e843e97df0f44200803d07c92fb641c8beb836a204a5f4c9050366214a5f3c7090c511c0e1c683ae8c7718ec3814be58e121afa5f1c1b11169216e0db81bd10b52f8626284d1084d18e631c86bc97bf23640dd886097bb01845edc067087d2f660358bd780e610fa445c3c907b905ee0bd845d11152f3e123836e8b4713d428340cb8b46134a063c0c7001a032a5e4c4fb0b9e18325cfc3a309ee1874306853d0702138c2fe854f028d2df627b861d15ab0e8c3074ad3974e19aa1e3c4e50bf9051e2fd85fd0b4214bc29641418282003c0a343c5839e00ec29b82e503cd024e1e3835b07890246049800b01212b4603180908c5f0024317862c959f0a745cf4acd8a8e2f245678ad5159a121c18e85d90bca16845694acf8a8e179c2f18ad1159e121c5e74b7797ae2ddc2f08b7c97af179c2ef8b7a97ab0ea43084bd383a20c5c0fd4bd1874e182a5e7c31d17852f362a185a1063617625e5c11302c92f262ef85e115992f1e1e881cf009200925e2c6ed0d752f0e2d085d88147069405146e38df61b8a5e0c411084d2efe2a281fa977b07440fe4117822e057a5ddc11302bd2ee62c48442976f13f42c4860e976b07442a381fc97671adc324c7010c912ec61c083c2975f195c09a4bad8d721a3637d86568c7f18fc3464bab8e161ad25d4c54703f519e638686788dc31bc43704ba78c761b7a5d2c6e10de21a5a5d1c6890e0a198a5d0c70f0e221a12421c1b310852e7e1bf83bc973b0d2c5c44b9b83a607541b746618e1a1982343c70d0d0d2e661ea83d709a52e5e24c845308cd2e56229847a972708a41c1836e97230af418346af8c7e1aba5c7c6030e2e1a0637e86808cff1c4433f4b8d82260092334c7110cd119b6378866c97171c443874b8986fa0ef2332c70f0e221a9a31ec63d0cc9) (ReplayFast.packedGroup 6 0xd44187831302fe2c4c0e4811315be11d45a0803300c62d241e5808b048e00dc5608a9d17f60254360870b023d07ee13b8b5b05be05fe050824f1662000c2ee8b5916ba018c002816b141a074418b8351069e07d40fd83b307720b6c2a0817e84ef093c598800305e60b7a127c343000905c62f3817116a502860028af30142319a123c00502d62d241e58a0d06de2e6c1238b550b7230b20a1c5e718422cc40a18b5c81430adc5918003007200140b58b49141a09dc589820d1662093c5ad8b5d077602841a8835305860c541b7827d01be317c5ab853d0b22181c2ab82710b1509f60018a0d011609f40308591088109de15b8b23000600e4579800502d6019413b808a856f0adc16fc20b16250ade001800502d6086c59882f316b617745ac82e702810ac625f8283898610fa08fc0330d6a18b41ef811f001109f615b8b930571029e03281d117ee150413e8283014d02861dc82de800b000c050800516a6179c2ef85e316622d6c5ac8b5d03220bcc6218b13080609bc18d820b01220ac459142f380ca2f2a002c0a10006064c01c8b49000a2c4c0e4820d1662044c5ae820b16460eec1a882f50562022c0308ac117f61b1c376866f03de098413382b70b222d5a158caf3000609de0808c3a84bb1a94338424f8bba2d745ac820b05ce2c8c0a1c3bb06a5044e00181930072018c0898c3516b217745ad831b090a190a002c0030142064c01c8b4900ca093c579800516622f2c63e8b5b080217745a08b5905ce0d3c0a182f5021e3092002c24f15e6000c03285e116b6086c0028b22849f093c59881718bc22d6c2a28485063a30e2053c1fb061a0dba050cb490006283456f80a106322c4c05385df0bc62d6c5ac8b5d02e209bc0c5820b15e62c8c0d583bb15820d34030810105c20b6c12e827718ad097606e82b1181e0adc04f859304b905c61e582f506362bcc238817105e60fba137c20b192a2c8a0b2c1a7016904c6208842a814f02845a9831916262b7c5a483cb02ca2bcc0538b590bba2d6c5ae8131027f082c591413196b2000c0cb8adf07760d441a9831105e204c45a084010122040c63141318066118462a8c4e814f000c0cb8a0d17de2d04019820b1646029c17a830103da0d3c1a88b5b05c20b6c1d8836f02622d5c0a78c710356317c560826f0fe904c61a8853d04e22f0c438846d055e31c43fa40a780062fbc5a080330222065c6128b5b091e0c4418a81c900062fbc5a08111184a2d6c01981970796029c5fd86c10e161ad41ee85db0b7214bc5aa40a7822200cc1e58003141a0b345fd86c10e161ad4316865507ba00240988417014e04fa2dcc003141a105c210813f827e2a722a5c53d1921123e2d0835110ee0abc3fb8c7108da30bc0e0887487db0404560416580062d4c0cb8adf0796018c23a8b4100660fb45ac85dd08c22d6c1ef831b090a1ae41a781650df60b340878bae87db2b7c0018b5308ea2d0401983cb07da0fbc360870b000611d45a083cb0d6a0f7420b8197141a082c591848f06260c3c09f8c491539123e001819718610fb60018b53032e11b41f682f50b820d445ad85a1185e12ba1f6c46d00062d4c23a8b410066065c1e5848f06360c4c1878b5b0b722d741058b230a961c2c36083ec8a97000c50686f30d6a30ac1ee854b082e04fc54e842116aa14bc2c985f4891f000c031835102ca082c0078b2310ee0abc0454475807a100460e43198142000c0328bcb16b611d400180a1032e01945e58b5b03a22b7c5a48a0d0bba2d645f78b41049e2bcc0888c2505ea07d41a7835106fa0b6c1d0836f04f630ea127c00300ca2f2c5ad85dd16b2065c0e88a0d062e07d40fd834f06a215041be82db074205fe1b7827b088105ce2f38b5281432cc4050820d1625028600180a115e6018c59880e7190104fe08182450029039e0e8831d177d02865988adf1692000c08880e716b608345898065014200162a2800481cf0f2c611400583a20012050cb3104362c8a03cc4cd0925000e539821f1662000c0298c851691000e539821f1662083c589800319062bcc63f8b2303a201cc2a3800583f209cc61d400394e600145a9817f000a2d241e58a7301ce11b41f786c30e02193c35f87090c82083c589821f166201e4037806b049e123c560807d0632000c13080d480f329cc1078b1303a2087c5988c7f16462f2c24783171931001609f8adf14e6083c589821f166206540028af3062e01bc5dd400594e605cc539820f162631b45a483cb14e6039c23683ef0d8a1bec32d86c30e02193c1078b1303a231fc59180a10006001403c815105ea07d4130827301aa2b02050ca7316920f2c073846d07de1afc3848641041e2c4c63f8b2300fa037c62581d104e607e42a080a0827f29cc015820f1626074410f8b3118fe2c8c64b8af3062e01bc0fa8273158205dc5a483cb14e6039c2368ca107dd039e5398b49041e2c4c0e8821f166231fc591813f062e01bc32181f515be09cc5fd802b15821afc3848641194605ac0734ca394e6083c589821f1662324e18b8016827f29cc1078b1315e631b409f431983a20c642a281f6827f2bcc539820f1626087c5988bcb16b604fc23ac5df16a504fe539817314e6087c5988c9715be06545a483cb041e2c4c5e58b5b183e1b1437d865b08ea07444418405008e324c0fa82f502a2)) (q (ReplayFast.packedGroup 6 0x177c56446a59522069c56b46a183562bd2303c607107d1a7e31881088c0f06ac2808af484b3181c12c469d8d36083434ccaed165e1a64599469b95d22c4458a86998a0211c44bc4259807a0ac41f282590a6204c2303c03d00ce181a327c5e70c9d1a3e50584d28d132b242f08aba8ceb06ac574467383562bb2041c2f705f22bea038c08300c601c4007c00f02c119163228b2e8cab2c441058b20810719540018071006e00e40c680830c7220f4141883f101620ec24b8a9f034e2b8232ac071001e018c0b08063096217d40018071006e063404186710c6618e432a467183160634302c605166519be549841d161d199e596841d152d195e32b82768a7f0d6422744b18a7e07ea038c4b100e1181e0fd851307c901c63038063000601c4046808f01be062c55d8b33165e197602c85010cb72fec32bcbf5089d1956280883e80e3181c03180710ca2062c04746519666193e2ef8b3a8c97107444544b1831a12c2323c4c7099a10fa322c21b1641190e31280928c830f9429a8ac68c7303ac0798a8a8c0f018c0018c1d0c0e18d42fa8441050615040fc85830c6e086c59246378a0225f231ac20d04362c2a319c5a309ea0542303c0630c0e17d4318c4410c5b09d4314c54103f1181e60e85e70c0b083458a44b389fe12ca301c5e11651002634680088c0321fc0da88668beb151c0fd40fb81d603ec55c45db81d620b2141c5a309ea0a0a2dcc5e116bd032e5cc80ca8b3f14f464f4143806e050a099c061026514461e88c28897b0f2c60f448f973e2df20f7c1c903dd121e2f58604890b17ac300447f8bd6180a207c6b10d310fe6358866686271bc418943ef8de21bba1f6c6f10db10f9e378865c85031a9414043e38d4a191215bc6ed056d0f8637e867487bf1c1434443dd8e0a19ca187c70d061d0b7e38682de862b1c4418a43b18e221a3a186c70106190d6638086d0869f1c2c32342cb8e120b2a1a1c6ff0b3d0c9637b8510863b1bd428843198dd212f218ac6e509790c4e37584bc861f1b9c25e430d8d96103a17fc69f06b10bf6350835885bf1a741ac40098c66002216dc63100110b2e3148008856f18d400442818c6e002213ec05917f509ee1e9832483d3073c0f4427780be2fea138c3a1159d097e0378bd28237068c08d423183a608c20fcc1d103f107de0e881f683cf073c0f341e3839e078a0f2c1cf03c907d60e881f484b30f441f0424f87a20f9a0fdc3d307f107860ea82ca82e3073c0f0411f87a20f8a073c06f01cd01c62a18070822f0e9c5e440a180e62ed2002c05900be2ada001c003141a0284031811f1692001402c805f15822c4c0e881fb02e20404591821b16620c5c0fa828104f6045c127836e82e305c408f8b49000a017c58980030142018c0738b5b03f601645608ad10116003401e8039006e100c56f8a9d08fe0374142827317aa2c8c10d8b31062e03c40d388150b7e201a127c34f06fa0d42123c0250a3e07e20b8c1fb023e2d24002805f1626028400b831702e107ee08f8b49000a017c58980a10006062c0b8c1711661050e081808a823f000c0508143023e2d4c0c68c8c8287000c1ff8b53023f02842f385df0bc62cc45ad8b59090e2f32050c11f1662000c579814300ba02845a4417f80ca074413981f882e709641af825e82a3130c2214143800a000c08f8b310143050c0508b528287047c645413f8b06166208fc003023e0194579814316a60544002813f07fe07ea0a8c00302862d4c0cb811f00ca0744579805d00aa2d24560854707fe31e209fc00302862d4c0cb811f00ca0744579800507a6151c5d483ff03f20bd4222808f01220fe41308c7715be00dc06f846d1582044454e8151012a196c09f80d48287000c08f82f3191d04fe37d8650823f2bcc589817302fe2d4c0ba8b13027e2bcc5898173023e2b7c127817f02862d4a099c1010115047e02d80050006047c1fe8b41079205fc5a983290392283c088845d022600cc35d86b30d721bb438486fb0cde18a432b8009026a04cc1238ac1012e09c406881ee84e30de417e82ff06b21a6c38886850bc60b4a137c10101b9091e02d8005000605fc5a9824f00ce04fc0018101048e022a127c05b000a000c08f83fd168205fc5a980670322022456f81130d761ae437686fb0cde195c6328a9d03562b041f8824f00b60724629424f82fe2d4c02d800505ea0c045ad85431786178c5ac411f827e05fc5a98003023e064456f824700b6001403381ab07da0232123c003007a00dc1238b4118d62a72123c003004e00f46138b40823f05fc5a9800300b6001403381c9027e000c0478091007a04045a0811f158107ee001844518cd05fe001805b000a0ffc0d58ac1027e04046194173966205cc5798b131662016c002800301430284640411f8792000c0138039006e2b7c54e8111184e306c5f386b2822700cc61340a187fe0f4c2408324800b0284002816b0006093c598811316a6177c5ad8b5d05e60c6c1378b128227093c59880a1000a05ac5a483cb000628340898adf03f62c8c23a8b41006631645ad85dd02fe2d745ac8b1307760d441a98313061e0b841b7811f01be040c0808c5f153a2b045ab81a7012a164413882b30bde08cc5aa80b30b72192c31c83dc823f093c598800502d602840fd8b2318b22d6c2ee8b5900062d741dd835305c2) (ReplayFast.packedGroup 6 0x15c3028b2480af1a94007c071001e2c441ff825d0356152a007c00500e2003c32a83ff0db1003e0028689001e001432a80050416177c2f18b29179a2c9a00ac00301d6005402c8bfb0d860d6434f86710231005600a80711622015c1ff83fd04ba2c3c0c58112802b003c0c580150d4a046200ac00f032e001436c800f0316001408985f504162c7a007c259000b003c55b80710006001456183ff08022afc55e8641010600543158276802b040c20b841b002a094456240b58bc217945648ac7016a2b2a002c00f00e2000c24a850106222afc00285e7157606440f78ab508e205d4446850d077621f40da886483df179c55d85df159207bc565419182d6021c0c58191156a2acc23883eb0d861b141ac86e30946117422f8abd158e14d4127841708910c460018501092a01c41e9806707fa179c2ef85e315762b245638acb0776150c2d080b51786174c319831b062213f455a844302ea133420a8601157a021c0c88ab3023611743ea802485070a0c426462b8d860d64224860789fe12ba12ec62f162900be2f38b2e801f003c017825d023219d4350800301d6000c302c2770d860d6425784ff089d046608c86a084bb00bc00780710d420ffc31b41c9911600c635d844c805f003c038800300c619c40a1803100b20724017862b152500be1ec80030796018c0a182770d821b2412e802e8393072458a8401161d072602c83cb00c6050c0e482770d821b2412e8605080200ba302c69b0c0900c6018805796220ffc58a40318a7e19c403181c900ae00c41ff869c8063015c0e48031153d14fe29f83ff0c0d14fe5a583fd1685003e32b84b3001e044c0018071092a0f642018067028618e431a81ab1521044e00180eb0bce000c280844f0d9e2eac089853f032219ca29fc1ab15ad003e03884950cae12cc1ec840300ce000c29f866f00ae07240a183d9001e179c2ef80310cce2a840f78aa28a7f195c25980030316061407585010bce2b6c089853f0d6d195e32b86750d4b000c13b86c306b203ac34fc003089e140400146578cae1a7c2f385df161a2c640f78b1a8d3f000c03181430c7209dc36183590a02113a32bc003031603ac28086570c5f179c58644b380e212cc2fa81ab15dd17d603883fd0bbe178c2fa8b4e8967052431783fd0bce177c2f184b3165918be2f385df165e2d3c5a8818b03df0c6c64a410f806603ac04a841d02c9003e031800e8107020c545402f9756015c0e48161002e2e3c08782f503de0344317802f153200cc547402f888a00bc56e42b987760ae234ec03115351a6e031818b02862a7c04a8161171e043c570802f050119be0a18a9301ca14045878a930cde1afa31ac445083a112e35b83590a02112a018c3c9012a111401886350d65003e007808a8ccf037c08185010c972a5c33386be8c6b0b2c08781608c0f100459f45f5969a2d4405a84408a972ba458a85df0bc62c645e68b1689672bbc5a38bcd1689020e620844480e301c403280830122023c01b85f50d3d1116018864a816b16842a54071816a2adc038827b84162ae2038c0b5156e01c455a8083000609ec55f809101be083455d82770d860d64222816d02ea2acc63d8ac2888b220c2388ac30966113a13dc06704f62b242f08abb028611145458ab302da318205ac071016a06ac31a40b58356020c048810301be02d4038800315e22ba4548805904ee02543618c1906b203541338af90c0e06f42274607889a221c20f858f15ed02d604180710006019c048808f01be009c01e8037007206ac5778a910d4a025405a41938992142a041c1930106065c303869b02061a72358c94b036e22fa34ecabb04362ae234dc0830c0e064c01b86cb156e19060cb820d1575181e041819300e2065c01b81190d96040c2edc1ab15da086c575445b8b0607e208cc1970d8d020e0418193006e05ac03880030bb6181c55a8ac3157e11c402e83eb0d8a1b8c280864109462af422d85df0bce2b1c5648119157518de0d58af08c0f176c038808300ca000c22082830a8207e42c181ab0c6e2bd22edc083032600dc03886070322176c55a8ab3156e2b0c55f805f08e20fac3608bab0226190455e45db8106064c03885db02061a6a31ac63515d11a6e00182830d361a260d5863584162baa303c08300e2000c141869c8bb7000c14180eb0c0d020e0c980710006019c13d85f50d62065c3448083020618d43394083864619cc33a80830bb51b46416814f10791ac603886b104f606ac36846d984162c92368caf50bbe2bea358c6b115851b2e032808c8ca320cc0a7884e84b318d4586820b1639064e038800304b219440c981970d961b445458abd156610740d382b11782239a368c00304b2194431c8071032606ac5488aef0d4a025401880b5883a02d432486b711151b2e03385f50d8e2aec1068ab68d8f19cc10686748ca3096403880030ca22a2c55e8ab515861ac455f805d08e21ad6018864b186e0faa34cc0650c5918ae018862b0c95194635a8191000618e4328807108820a0c303869900fe0424316820d0d351ad612c80030c7201c435a46bf8062192c22586bb86b21ada328c25900e2019c13d85f50962000c31c86330d6a0644191865103562bd457d8ae90a020be44ad46b583562a4457a8ad70d4a2bbc04a8113005e10745d980b48c83178c32046b184f6))) (q (q (ReplayFast.packedGroup 6 0x1932365c69305fd1b1e1ab82d28d8b0af419882d28cfb19f431e81a88d870e8415283c28d7f0a8c5ce423586ae08d416946bb8b06036c22146b988a6126423d46a58c3e3052302c3af0d4e2e2c30240a3882a028a34fc4ed0c091a76310809283170e7c0c5455389d2154a34dc2ab18e5119e22984990b7a119c38784848d1b13dc30a850a8cf702ec33d468986820eba33dc0b70049028e06b80a28ceb13242154449857a1122339c53107c919c616a863f8c7e1b6a224c395092a129c47588e909de053c2e08453089119be27b86150a1119ae1ca84ef029e17040d783070ccf1a4c335465d8a8207da32dc4f10a9501de1c380770bea138c03b85f50cba196c4b543f987f21b6a32ec1b511de196e30f81828c0b16f424245f58bea23640e188ec80ef0dfc03b82a90c0a195e1d186170785193618181ab04d11816302864c8cab190c4c0464d8c9a193e4bf81b711e119361bf84e30c4617f42b4898080ef181403b837f0c56138c31185fb08be143425386410c97210c478464196fa0e8c27b860d0a7a2f0a315c62b107e06dc405462b8366070447645b986fe0a742dc4605898e13c41ce807706fe18ac320845f0c0a0f0c04983a106520d2c31a86b10c52191649b81b7115d190626386210c6f25f40db88ee8c6b256c0db88cc8c6307b4182462b86fe07044be82ab0c4213c41ce845f0786024c4ad83a106520d2c49b894b0c530af42df81ed060a1a4c38a85528c0b0aac154884080ef01dc2638603910a06dc43044c78c4612c627a84e30a150f9e3408694830715a42fe407782d606c40de86050c52180c47788ed055205ac31586250786176c1b18365073e131c05d80b70c4a143424a8643065213c41ce87630ec222bc466814b0c621a5c33683e7035e0334085807709ea305415881830982130c033811d088600942588483023518c60f683290b7e0c2a263c109021a095403084c68c5f188c285462b855217944784629836206e440546078c460f0a302c37f0c072f7c0da81b110f517d60db81b512d1179e1c085da8bcb0e8c30e83c28bc317a431d87148bb70a8c2dcc3a10785155e2e184848aa70e5c2a5c5bf090914fe15e8c7489b70ddc26d80b10a7304b40d444c78076023a259c6e10e31128e29b81e288e30e7c1a28b8888df0cfc4a64171808a05c222fc39f06920f02034c069171911663698468800b01ac002444f8056309a226c53900920792224c307085f2e9423d44298016079a20bc5390092093a200c39f17390fae2ab823085c70b8c0f343dd85860c821dcc54703f10c46029802901de2fec170cbf300f9072620e81c8850b14dc0f3428385860e94190427b82aa046a13bc37f077a0d9412d425d8a720792019c03b02e1002601983c90222002409a41ef89f2157a0c8c08b026f003406e41198d721a340d3813681f7092c06040b58d220c1a038c429098610ba00ac54701b607e2002c2850c5100060018071000200540028abf07fe2b0c18880fa800b0054002800307d2110434c80fa8107017422c4015800a000408c801513a202d455d82f3159217745638083159502d60008119016900560008119002a2b0c0cb8abb016b02d422040158002005455a80710112046455f8003092a1404238828283170d241de4015800201c40448119157e0014001818d01ce2b0c00a8ac88233046400280650a8e000403883ff158607bc55a817503f2064434c85831572062c4474191958605d400185010c66064444641ef99062b3208cc00500ca151c03881f9011200041ff8ac302322ad40f786990b062ae4427818b88e6086c0c58ac883df000c56185010c6621340c8c4731592179c0c5cbcb157504660c58acc8063154c0184113873e0efa06ac2c305d1026e2a281f880af131c26684428003000c02b80010136065c07580590c0e196a04dc057000a026c0d58af50316324a04dc00301d61974000405780ae01c400280010136100400180eb00b22fec36183590226035410d844d16762cb459e841b0bba2cd42f78b388227039c2ed40d58c062c7204dc09b166617845af80e70d41026e32780e70bce19ca04bc4cb09a210fa02bc00107d200140328630805f0fa4220401588de14041414001800a01c400080150a7e0f640178a0b0806015c0cb82f3169e17745a68b510107110405382e107720d4a02bc28f0c8900c604d8230805f001403883ff04362ccc64186a0802b001400a802f0bbe0bcc5a74015800a179c2ef81ab002a320c1798afa802b193c6448aec8003000c0758071000214fc0028065000600540188b210286003c54d403180ca0ffc5928143001e2a7a00ac001000a019400a863116410056038800507fe1a840c580e70b722cca000c00301d6001400085e70bbe2c741798b28800300040028065028618b4220800300e2001428083fd089e1b3c5d585e70bbe12cc325844505e62a82007c445083a00c2000c00300e20014032862d001e14040008089092a18cc227884d0d9e2eac24c8c9b0965003e001800500ca18b4280844100e2022400280650c5a12540f580770006151c0fc82610c66113c42986cd054a0a843268837103a03541b98097012a08fc33d83dd0bce0882002c00f156e001413d400f801e000c00a80eb00ae01645fd86c306b2113c27f8501095e2c5202bc20b001e000c00280eb002a) (ReplayFast.packedGroup 6 0x814515899d14320bcc10a42e3843e086451582e314050b9e2f78a3a830f068c0d28187004a073c0e882399406081450c42158bba28e20c3ca311372134426283d1145a109c20e8765088a1adc1ac841d01e606dc2284177836a1eea0b2c1a3034a3132003c6550472001c516803d133a01240a0c2191405001e11c89b9146a19542108141047a280c02289e500762674013888b0d6e1af432483e302ee03b403e800702c905de02289e5007605dc4ce4141898a13441ec842d047226e451a84210caa0d841b6825b028200ec022899d030e087c5154187830e27941728705121d061e4f28461146d050626284d107b210b411c89b9146a108432a802706c20db412d845b133a012c0c3814105ce17fa0c3c99d140608545154141884205040b5818713ea013c07684911115116e44f8039034e279211dc0f5083a206211cc23b06c20db412d865508b6292c10e89a7007600e44f58239098a134421689c514aa107436c445b809200f43468a1284770d841b6825b0caa153410e870b04761344262845b0856268c20f80f50e11116e38586ff098a134401e842d007200ec11d84210db2278449181ff13c6150422d470b932200ec37d4709821a2062382c89f025a247a230c461123d1c0618880028dff084c37cc6f9009200f44cc46f9934200ec504435d862e0d722a6c54d0df2084c10e89988dfb013c0b78c508df3153437c86fb842626ca37cc4c509a2195401e842d06c20db412d854d047200f41098a0908421664491454d8caa0d841b6825b09a2068c26281a5178e0114216854d149a271c4f6842104761b660d3889e8a9b06940d18bc70caa00ec013854d043a26422a6c6d90842153437c8bc511151b6610e89a08d1b08444d3424783a2091a11cc68d04722712346c2370476284a32ac36106da096c26884c50caa28d44dc86d90856280c11e868d083e28c237bc20313391b661b0836d04b6196a368c4d10d63132c352c3d3087d196e0d181a50d49195632d836106da096c32a84d1098a10ac35886cd841626da358c1a3034a08ec3468683083e2f1c50f81ff00051a960f281cf0a320092346c1a3034a1e0c3c280248d071a0c20f841b13791a0e4e08421148d19be33781ff0422266a337ca0104122662336c2130416280232dc36106da096c32a81a3034a288c3368025039e196a336c36106da096c32a8a230c9e196e0ff8a128cab13440d184c5034a074401283d10a3210b432a89c50cb60794509465b87a2292c11b8785083a295232ac4c509a20f4421682130a320f4432a823b0f0a10840f28a088cab07944d94239847226ca327c51903c9193617281e28aab1554269422f845e0a2a325c3d107aa1092321c5630ac214b231ac5af0b6214b228ec51d0a2616ca03cc4f900f2111a315c1c10beb06dc40444b983861d2220cc0d907ee110203bc0770c5617d2146c4b908321192144c28d06ca0a22319c0db0b060a9c145462b80ee18ac27181b50d4a25aa291c5810a4518ae27186a511dd18761a084488c0b16f435c45238752183a237c4e30d191126277838f0c090bfe27186a480ef0e0403b82ff0c5611241a5846f0366148c31a86430d9a2e72291c26105fe01dc31584490bca11bc0d9834b0a46129c319861d0bae07b43278643055e192c368883d0b7a0ce4326464f8bae26044bd85bf0672053c326cb050c9a2db2319c6f50c55148e17f80770c56112423781b30696148c37a861d92ba20b415786428a47098417f80770c5611242f2834b05ea148c32186550c9e2472291c2f505fe01dc31584490bca11bc0d9828f0a46088c48e82af102d17961d1861d0ddd148e0f6865b03da098417f8449069601dc31580cd0bca18ac4c083390b7e1434319865d0a4630245b6465b873209a434087170cda196c4c0466d80ee0bfc31585e58c4a1432237c2ff08920d2c03b862b113a23bc31286c30c86117c37788af051e0abc46683890746088c40581ed0c96033c13484f10d0619b40d7814f11d6129c286444980ee0bfc315866f08de0abc31286c30bca062c32183c30a1a0ca40ca8197031e0e24253810b021a03340528c130dee1b6435884488db324ac49786d912691bde489890d12321b6615e866a8d63088c2eb82910d62253c4a489410b7a053c58146b186f607645028ad9047e04b433b853f12b111be315891d11de11bc4a6837b03b2188c22f85db0a1a257449c84a7072a07b415e897712f604b40a782d10606195e1d886848c6f18942584449917e112446646358c6a210415189388c6b0abc15288208c5718d431582af0c6d193e2df8339052207b45bd8b650c8b15140fb46358702195c36c86370702062c31080930d860f0c1a583890d62193c322863506ee13c437b411b88ae046a37bc2230d4519be263862a8c8318741c084e30bf619bc37a84a70c811bd61c0862308bd1bce1c085fc8de313cc284c4a70c46138c28446ef86fa0d2c1e046ed80d607d2375cc6908811ba61ce84f108fd1b962d684db025a1b9433146e78746185c1e046e587be0b5e1bb81d9067e0b5a371c3a105460ef236dc53303c91b6648d81b711391afe1d086be8a47147429146a38bd616fc15e86a309090bfe26382fe8d9f31d433b82408d9b0e8449c464d80de07d2301c53303c50bfe30181b1037a23b217ec1ed072a0bfc17e86930d02)) (q (ReplayFast.packedGroup 6 0x8560e8811e841313442658bdc823f19b411c406d89a2132c299803d03ca094c5ee800e807b093436d400794aa1344265806d087e047c00389c5007a010c1e881a3034a019c1fe80250a360f9208fc9a7023e01b404b40fb834606940e88073004900f60368097007a13142688425000e271407d8209023e269a104c36d06c2069401b810304ae032208fc06d007a284c26884cb0422080c51a8a2300e6043a07dc4c509a21094036803d1426001c4e2836d06c2132c07d80c304ae002c01b89a70406288c087c62d088501b60368007138a043c51a80ff007a284c0e38061134e01ac08f41c789a2132c0d280dd04f210f2036c007138a043c51a80ff007a284c0d2806d01ba09cc1028a22821f00f45098007138a0db41b0828f04ae03ec07e868c81f7134426281a5018e03040218424807b001c4e284d1034613140d28041007a288c07d8bc7084a030c064824b146a043c07e81c6821f001c4e281a5008213440d180fb039e1ac401240fb821e1344265843f000e271402081a5041228d407f80fa841301844d3803d0412288a0e3c209134d043e03389a7007a288c00389c5021e092c1048a34807b13442658bd90079043e02084d1098a0694064825d084900f600389c50082073c26881a30996069401283d3087e001c4e281a5008213440d181cf004a0f4c26580050879001e052803d13ba043c0038a22821f043c4d381eb038d001e035800701f309cc035862d01f1047e1018a22821f00f44ee84d1014a132c030810f000e09e41398a23087a0f4c08f80e583460694241403d8476134426280a5085608544d384cb019a10fc01e8a4b083a03941ff8a5b0896111211dc4d1098a02942158215134e132c066843f007a292c20e806707a608ec51181a3034a1f1c012803b023f0814509403d80ce00f42a683fd0a36047a11dc215134e033426880a50996019400386990885085606684d1014a132c0e3821517ae003a10ac1c7019a13442658443019a1344265827505ce10fa0e3c20f144501660798058821f0694030826f000d03e626884cb01f103b626884cb042a043c0e380ed04e603e6173843c81db071c2c9810f01da040422889ac81db071c2c9810f01da1314265850b00b203e407989ca81f3069450f89a300c20374150845b040a000a076c4c50996142c02c80f901da270202cc23b00b111461078a26838f043c10a800f00da0b820e2c1c50eb61cc40e3876e838b07141e2c1b10e7d07160e284b885cf01cc1dc410f821e085610a858f001e134426582e701ee2f5c0e442e789a2132c5ed423b836a070c40842158b1e003c035806101ee0726107821d1431043e26884cb088503de00780f7132601ac4cd820b133903de4ce800f01e201bc105899a81e306ac4cb40e9801e03a44dc80ed01c6267403089d481d303dc07880e9132201844d740f58e3e06d439140598c5620da029c5190a360092007c21508c2003c0298059043629045e583c514b2177452b4059801e08ec029400f821e11840e4854103f2098402984bd01ea15cc10a81d10a9a07ac0078a4508a20164173400f834a068c23081d1001e009402981c9000a12f407a84d1098a08542a68427083a0424393400f80a6118410a81d10a9a12f407a800f0ca9043e0298461042a07442a681c9000a12f40d181a507a6009401d80390caa111435b86490426274408789e08cab00ec32a44bd80a611840e48005042a074426881a30996069437d803b04ab1a9401241c9842a11840e88053034606940e482e107a6009401d823b8426000a0e4c21508c2074426881a3099606940e4803b09790726029821508c2072426884c503a21534213836d06c20d9c12a82e107720a2c37d865501b608ea32ac213141112f6012823787a610f20e4c23308b6072411b445b8076196a0e4c1d10a9a12f40d181a508b619541e98025004e1bec07a81c8846f270411b8002897b12f44de465589a2132c26284cf137e08dc347446188c219b4029454d834606941e8803d004912f611b8a0888c311840d281a3178e13442628427042a014c25e86cc8a8f1d340d88772897b06940d181cf007600945e384bd0416287225ec0f5083a1c9c3b287c9011206c43a14483839e00ec0124461943e082c029445b87d20b82228ca4d13b2001450e442d839e0092203c917036e226a1aecc9d005a27a2179c40700ed0b9e04a8c5c842b014c10e821513590b8626884cb0879085602980070416266c10a821b133d08565e589ab0bba17bc4d4418780b23172077c2131331024639a81b50e8101761f8807680a7014c00385e305cd014e4dc8a33030e02445178053133a00f401d8a2d1406085c1028a2b143228c40cb82f3088a0d7451c86b313ea2f9402e84bc80a7009c10c821f041e014c5018a2b143201145e589e5147203bc0b5818f13ea03b417084bc81df014c01380ed06ba27d425e816f05c102460c38027137202444ce821901de280c02289e4812308540c38a33000e13441b6836109960d9c262803d00760ffc12a8a03042e08145158a19032e151c04881f918ee18cc2218427187d03be0d181a50432087c1078a03145628645e38c8300a228b44fa816f14621114077849086b3068c241816085cf0b9c51b4215800e14cc297821480a3014c028804f145e286464189f4842b280c51b82170432) (ReplayFast.packedGroup 6 0x2792016c21f043a28aa015c04100cd009e3378a190dee280a004c007009600d401c802b0a6600f4126804500821934013804903c60b34004802d134a178c4d4402d809e083c4db89e3144a2874016817d00d9013e1078a208013001c0158533049a078c16680390c9a012c01e8049008a009c005804103ae0a3c01a84cb06ce133c02780f9179618b4308848d00a6017c00489db139a277c4ec80550059017e4fd85df13f9002602680091492270c4f48a5d01c205bc248835c801300242398a5113de113c02acbad0269002600481cb039a1e243b487e106f606b42f586ce8013177c4f789c9009a025400485e3149d014e26584cf091a009c37c89a5132a26444cb899313560f2409a845d0222025402a84730ca61f44165402b807200d402c802b006a03e44c9804b009e03c2015c04b007200d402c804f00560212027c1a30996133c03780e7062e320c24481688057012c10c8a11006a016401c805300c627840be84d1099600ac00580430c5a26cc3808a0b02fe0b9a015c04f00960864508803500b200e4029806313c205f401583d103a213440d184cb098a133c0d280fb004a1a3c035808701061b241f1807d01be038402f89b280c70f4402380fb081219ca029c2191422016417980731796177c50a4039806a014c031803880a700d4029803c80db117408c405380ba002c029404b806a012c02e80f900d9017602e899b041a267a036c4d100da00f400584cb021d01b6025803500da00e601c899e80db012c031c21f00d9012e01a804b00c60d842628533049a19342fd85930571018e26884cb00b203e408784cb09a22f5c02c405f834a018a025c08b04a2012c005803d006a017a045c04b001600f401a84cb01160164039806b1821022e025800b007a00d40d280c900bf01640358104809700d41b084c50096017c01e824d0082193404585fb07760acc06d810481170abc076405f806a0164029c62d0996134407c8442809700d428985150a6214cc2978053011601640fc82a700960a7c12a405980be0162045c4d1098a02f4213404b854e0a8c26884cb00ee101404586270166065402580ff177102ce1b0836706d60d641a8835305e200fc08284af01f2173c193408b86c20dac255835305e2036c01f8104810f08644e84085843227c202ec21f00b901b610c8a0680bf083c10c8a0080bb083c50d4059933608144cc4039842e087c4cc403580ee017c045805d01ca00d426584c500b20f4c1ff80fb0a0e00e4042808700da06040bc89e880b3017c34c82e0806b017c02e84d1099603d434c8077006a10f426584c507a60ffc07d8507148200dc0428059137500d603281d10a9a28f426584c5006a0f4c1ff80fb0a0e290c5208039010e14040bd89e6806b04cc1b383610782164c34c84d1099628fc01a8273088d00d60458a0700ca07442a68a3d006a06940fc80dd056a05944eb823304a200e413e89bb13ce1b0404a80e3034e0d3c059413380ca0d84371808502ca07e207ac05f01160174072406384a2030202fc05d00c6017c03080f513ee06ac4eb40f580be018c032806102da06ac4e9820713a9019e299825303c9017e007803700be068c0d28067042a0092033c36700ba0d841de84d109960f4c099806701e90246048811f836a070c3b940918ebe06dc3df406386ce01741b083bd03460694031800f006e017c08f81d101ce153401283d3012206340a1409187a6018c0d184cb099e05840478091091212940de81bb0f7d019e033843e82db27cc103820113ea022c4f840e581ca085c1068a0081cb281c1028a1a80bb017410480e500ee07440d181a50112021c0b28025187a0d2407a8133836606fc3af40e5841205b41e9805d032e039409981750346132c26281a50a0e01dc0438025038a140411c41c58e52061e0d9876e82eb022403b416d8412068c0d2809700ce05b45e381c7023d05b602e81970287100c03b413384762842033c0fd0202003a02ec06700ba04cc032806313e6082c4fa413380ba019c007803702ca017c08f825f13e2084c4fa405f84a6116a02ec0670346022c09989f100c605840af831b062e050c50089b30006017423684d109961314267868f0912017c23a86b5141104ce099806700ca018c10289f282671344265816d026613442658101087d05b6033816d02ea061c18d8359099e305c03b418789a2132c267820513e61a645e58493091a0ee41ff8c77088505d60d184cb099e057c10289f3179631a4249416d8286068c0b089b1040a27cc0c389f902da07d4130827302ea273a0c3c69909a2132c1dc817f84e6110a0b6c69913f201dc0b6817f03f2273c1308175812a038c0c3416d89a2132c0d2816503e2021406e8446811700ec01e406780ce002c01b800f007200ec0458361099613141b5850b07760d4c2f782f0811701dc0058037001e00e426884cb010a01b404583ff0267071c21f408b82ea05b44f4406d8a1e2ffa033c06d0266019c04781430116092c12e81a50346023c26286d1004a132c04b83ff038908e611c800280a7068c0d28052838b141c0e2425d89a2132c15782a9077609545f083fd087d09561b084c50ae214bc2fd424b8346069429285270049019e033806d0266025a11dc205144108e61028a1e80db0824036808b001e03f408f84d10346132c0d281d104a9)))) (q (q (q (ReplayFast.packedGroup 6 0x14540ef80e301f5032e1c2810f03ca046409d85f101960662104c38509fe11040a8810504120f4c05084910b62043c07a82c5831e070c2eb81b711ca237c46588ad0b7a053c0f68afe81eb083417981e481bb102c03b403980720ba2018c13901b900a61c2847d021a042c04c83f500520b0c1a382c50ad21662014c6130c4211f41fa810b01b6043404c8385075616642ad8569005200c400480c901ea2e6c0098643059601da245c4a900ed080e543820316cd0fd62b385988413110410483f509590b1e27c848a821f07541b482c7021d12461c285fe890707fc1088a7c8437001410d409b839e120a035c06b013512361be8bfc806b13fc01a438387e6152211bc38303b605b411b82e88907074c12b445d8ab6002206ec45701b9086e10d845c81371bb404d83dc88fb188422d447b82b6081a01ac50f006a06dc3f94237870608da09bc2c304ea06241908323074a04da23ac011002611ce1c286350bfd086e10e820b043629ea235c4d909ae2032212c4e508490b1617980c884f702f401240dd858a09ea006c1b70386126c46f400b801a002c06e4355836e1d6a0a0c03f0281001e34180068497070c0db88da8057070c0de802a843f128424d8354841b083423582050432092a106c21f041a092a235ca71041e2c32230c461040a086453f446194ea083c58a445d88ba2d9410f8a7888bb083c1068a8488b707040e185f481f72e6c07d836e88a30e4c318444f89fe30140de81c30ff10d5624e8888832313bc0a781ae82cf14a428c85b280a7254c482835502ce24fc27e8ad517d20e641d1860d0b6a15cc227896503220cb415e86310d2a1a04135892706fe014a135c29104d5113e1aa840308870d2403e435586aa254a135c22304d50d562218be9131e25941aa84f1065a0e042ed8629127d112e1968628888f11343018c1300e10c5e2628317001111160d8886c8887103c1c0845e884720440d887fc882721cc0d888c4881f2414201c1b111210fae44983e38362241a0b0c2bd065d04d609a814b02c106460c8893e87bf06cc483428b872e170c1458c0b0c610f1e1bc84dd0a71039e0f6833901ce18c21dcc1bf036623821d4c1b311690dd615e832d09e20e6c2e1814f0c62199c0d7436b865a0e6c314436181be2fa21aec1d9124d0d6625186030bf101d61fb807486ab0e541ce8966865f088c1bb82de80f30af41978078859f19e416f82cf04810d4e1c3836e869f170424c85e886870e4c29f43038ad20c0c2fc433b857a0b4a0a8c4bf02a10a2e276828a866b0fc42044309825a0c22199c7130d3d0c6e2d688f8862f156c37941c9874e0722140c5ab064909fe09685ad05a904a62d0851d0ba9027e13f809e82430484094828084d30764134430d8cc60f7c168430b8616250c19d895686170cb4199894486132e8c16a430384b6095c142c04105090bce020803f05d10bbe2df85c113190b8e1d082e1854a013a16cc01f00260302165c3f3080906160c2803b84ea00ec17442b981ea14b2144c6eb05110a862078706851b199c181427585d209d40f2428b8b86121a11cc23905150a1e27285670261027e04f83ea84fb115c269427585d214dc176427385d614cc08c426f89ca159c2ff423b874608ea134c0ab04bf088c11f425d8746186c37742558c420f02128c4dd024e127c235424f8b82114c24c814f08f509362978594849729ec10b8a6c8477186c0bc4235846a083c10c8b0a8473161c61e8286846f0da416e8256818b0e0c0628257098a0b942ff423594de081453c4215870616c42b685f884130fcc220410f821e14b2103c2c3063d08061f881f189f210f20e5c1cb150503e627c80f8832307b44b2413780d607e2030c061032102360308137011907a638c806683bb0e6c34f41cd8cba1914305407982960c1a037c06f00f1072e1028a768393173c30841c786ea0dcc45141c587d211f207cc0f9091506e62f88b990c6906b65cc8146834f0e9c0bcc57f02f106963098166830313f42af417f8ace0f1a0bec3f1088105ee25f867482f313f4307416f8952067a0b6c1db02760bba0b4c35704d1059619a88d282c3053c44641418272009209ac875029a258a099c2c70b49046617582ed008b01140f241118fce1fac296410f8826156207dc2c5004902ce2e680b281f3133421e40f7871a0e2c49840f5858e0dba078c5170a261762077c3d5046d03161c180c481db07740b940e983da2daa073c35704d5038e04f823081c3076c0b940c584ae0b641b740b38b8e14b204ac5790afa14b2045c4f90885021e25b828c80e70ddc11a404b89ce012a01ac1b9006900560398014810b17b41a14083879a0c32033c4f100cd018e1cb806280fb0e0437340398a6a00e2024c04903d101b6363823e80cf0e74242406389da155a02fc4f70189015622184c30a09014e15483c280a31044272856f0855013e3108bb08097125c5ca404787521604305403d86160d541844039808e093a01ac1b1037a2042016c1b512d900ae0db885e805314c40218423049d00260038009005a072401a802b001e01cc01680350056003c0e4806b005100d610e8140805300b426884cb0052111a016c03501ee267401580ee805307242a0802d04be087401689f5145e014410c8a0317f614cc01586c9001e03a44dc83e3001600a403e82e302de) (ReplayFast.packedGroup 6 0x2da201fcb0305f22bf2006c099007e00320a3c53d0bfa153c0a3406982a6055c05c400d801a01a213cc00d08e505060068140812b003404a40b3801a02ca134c00d0c85096600686348493003433d4231801a300210cc00d091d051e0068146842f00342964025801a00920f2c1e5088a228a103c037011d07de0fb8407040706d445140b9801a02e413d41f983f2080c556841b1555080e20f8421170107e65c28aaf083a2e0a016c24b005a23ca0fbc1b70386226a0f2c1b7037a21620f0c3470505044e1cf811282870d1403e411f8c2e2b52089c34507b903be10c81ca814f096410982170225004e1d082a50779003603b80ef07a6004c08f83d1014e0032077c2070027004c077401f8006120c10140138026007c08f8637003e047c0a182e505b9044e1028b64803f003403b801f03c9030e1a582b880730df408940239656082c58d401b8c2e2ec2009c01308de004c08f801b00720a140118617062d029e0448404803f02240f040138026007c27a84e10492156c0048b98803f007c0e0811e803f004c28f85250b16050c053801f03ca047c2558724803f0f4c1ea80db087e13d408f803907420a8c00f81f6814f0f4c1ea80a701b610fc27a8284814f0f541e884250ade07e2048c0890215007e0cb810a8027149428f80c309ea162c11880130bce0242009c5250a3e030c27a82310b1610ec2658013053e0e1c0858627058a029c13840138a4a147c06184f50462162c21d8013003e032408482a30c4d08c606184f5040d030e28f85250b160f4c1ea843f04f2036c0618b9909c6081a108c29d0589081e0f2811e83f30f541e882d903cf139421341e5836e070438f41e187a60f442024023804614a41d186170702176c377845f03c2149400f83c306de0aa4118401b89fa0f4c00d83d5003e162421e41a78c26069a09ec3450781047e08f87bf027a1dca0c6c4dd0b5a2e5a0c2c3870ad217e20c1c3870305059e30b8052827b06140118013028a04f40c681850f4a084428f85190036004c0f381f903ca059c5738ae503fe2b8a0f2c5ad0fb104f60f2818d0f3206143d282110a3e1464011801b00260edc1dd8269055e0aac0f381f90e560b643c581d901562a3c549813d03da081a134c1e5077609a20f2c5250a3e146429481e5022109a60c28052840f117c3d841e583ca0a3c0c68799030a1e941bc8211055e0aac06e872b0f161f3413480ab09be19f20f2c69d070506360c683a1030a0b84029418d8a32149428f85290c4204420c2c36d050a0df428f801b06961afc0fc818d05860e7c0c5820703ca0aa40c2418d8036147c35f81f90f320d2c1be85290f620ce40f6831f031a01f42ea418d86720f4c1eb8b6d0b7e1fc41d184fb03ca12240c68492863f1ec428f85290fbe17642e08b6c83cb147c28c801b00261b8c1de81f90552079410642f1855e31ca108c21105e21dca089c345022509d61be831e842302441c18355023a147c28c801b002614a41c0862105c6117c3cc87b1177a0eac157827518e6024c0f387f10baa065c0f685bf16d22c641088a8087571cac0d98772870714a428c851f0a4a044213ac37d06961bbc0498363055209d21aac773023a1f6409687cb0ee60d541ae836d83661caa1aec08903410d563d2834b01210c7e161834505d90bce1618345073e0c7a178c7d9024e1d32172c4ab00ed0b7616e874103621d7a16ec1bb036a1cd2061c01b0026030c007414387a60f440a142cb86961232162c3a117e10ae61578092850b00342a3424f86fe1a6a124c4e10c9503be27a80ee848f0d1c23d421b837a08260db886883ef0e041de40fb89c603ea002c005087d077e2878035084506e622d83b9106e06d440841af805618040cac1bb0362238207dc38101f506461bf82ab078504de1728284822f0d744a9410f870217e207dc6230bf503d61c0860681c7159c30985f681bb0e04310817e81af076400140cb867a1122062c39d0d3d02f630b8116813f0e740d7408b83ee07d4289842880db13bc127405d872a0642021c37700d90106276846680530e5c35140078c42001c015400d836e06f439a4007800e00a40068439081201da01cc4ff012100a6003800d087611f406b85910af215f42c1858d0c2600a41a58195068e04341d583850072026c062836906da09240dc82f0807316341c285830c260eac21a85790afa027c01c80c9084a09bc1e880150c6900e61c280130022010c23a80410c6a131429d82b88053001c2c8821b001b001c2c8800c802b070c1aa400d821611f2003c47d0c2618841c280290b260a9c156800708221094272826f026202f422685b101fe0f94220808b05ce0fec00683470419003600680e2800f01741618347000e13e420c815b006203bc0cc80f50276035c1238025039e0832003c05d068e0b0c07a80d901ae03fc00381a1027604e4123820d0c9e0372003c4ff068e0b0c1c284ad00720f4c21b8433002a0fcc1fd824b000e0834065851703be174c09b4039870a301c2028491082e00e207ac3850882054408282e7092216c407a405d80ba122c19a807681bb0684106813b08590176006805d01c61bb4230841701b9038e1c2844102a20414050849108c216c416e82e501e9017627f83ab0bae12b410480d901ae1bb41c182c5070a083402e8417080a0f4c21b84330196)) (q (ReplayFast.packedGroup 6 0xf241e781770daa05d40dd81810282061c010875d09ba049c232418787921f1407d85a704a21de20a0c4ef02822e9c38a80c4830312940bb86d502ea1254277814103762e9c38a87b7004203143ee41758fa606040ba4177894a125436e8177096a05043e9818189ba1daa0bbc4a502ee13c4277846f0fc505de36e8495079e0f340a087d302ea1b4c18a85eb0fc600840dd87b882eb12541e483cf08ca049c3b54141879e0f2c0a6847880bf0f3c1e587470e8a13bc0a086dd08ee01b42da85bd0e7a1d4430a805e8283050426e873282830f3c27186d50792044423185eb0b4e16b43a8827b0e7504461e683cf061d026e2bf82ad0ad2166a004c00901350036004800c81df002417b4069801201a2071c009053d02e600480b88183002413c40b38012050204ac0090129029e00480b280b300240d6403f801209a2013c00904b1009600482488047002428840218012086200ac009042d004601280098022002401380208023004418b4009802207440e780a7002207440e78009007e0162004c0270f82009c0048347002a008c30c8176802b1ea4008852103a214ac3e185d50b7e0054060820516d103061098015802207440e78b2904162c62004c1cf03a2009c00a8023007e002414887930cda1e7c0ec834d074a2e6c2f9879f00220d542d687b4804f008c00883b3030d00560608015004e1f0200ac0c10046188430f80150f75030600881d1039e016611a83ad0046016430f817680b30eb40cb802302220eb46238022807f0a6400440238022008a00ec39b04d900661b384cb0c1d00460e5802701c600440ba80208023072c07780e30022036c060801903a2074c0ea81cf041a0eec1a982b28023072c0778011030100660e881cf00b1004607181d1002207540e7801d01fe016410683bb02ee00840608019048a032200cc4f50a4200646068c11094e00fa0c0c10501c503be0718181055203bc0808521003205dc0108c150a1a022415884a703f506060e580e301de0404081818103ce0c7c013817683cf149c28d857103fd060628d8011039e00040c0841105b20f940f34181839e149c28d857103021f3a077c1d1039e03ba0ffc20503a22dc45b78aa7047a107c3c141cb81c60abc17f81768303000c551841f16c503be07781cb041e2c6a0afc57f0301038e0af80e30e3a06dc17f872882370b2408d418d825a06320c4c61305f1027e278809e82ff0ddc16740e78726039a0a3c13b046d047e0e083b880f30e5403c40e5873e013a04dc3810746185c0a3811e8133184c0bf4009851e002404d83870132039204dc387013503960e981d501ca0d4a004c28f00121e040da875281cb0394011c1d10046084c1028b6a81cb0c5c072818903a2073c11a8197004e31140bb4189804e00860c481b5004106261e2875a81cb062418b802701ca009c31383510416138c0e781d10426087453681970b45062601381118c2a05da072c3a50f820a543cd402783a2073c08880e5076a009a072c111070207440e981d5039e0dbc0c383bb01c9061e1a2800882231dd429385210a3614ac0db84b10221057e071872e813715a404d40e381c607040c340e38962188c17d40c1876a1f040da87748133117404d403f895607ea010c1bb0e61003e27280e280130304007800907420e7c1d1835b0a420064010852b03aa073c2ea80990f1a1e74148803f02be0d2c174818916ed00fe0e8803f06960d7c3a740998a5600241d1839f0a421754060800f0742006401080990696057c18081d1039e16fc1b6873902962bec0ff8afe86db074414881ed0e6e052c57f43018b7e0c021afc1ed02962bf2180c1d116d22c0c0f6814b0e710266295800907460e7c29085d501820d7c1b6403f8706026401f8b0081330c0404c8b6487072dec04c8b0286db16fc19c8b7a86bf002429583a3073e14842ea80c103a2073c2df833916da07fc59d40c180120e7c3bf839f07421e4414880c103a2073c0138b2a81830e7c1d08791052208140e881cf16d6009e1d980a6801f00241d0839f0746003c3d3878d0f661e740e881cf052207b40ec8b0a801f13c4007800907420e7c1c480270ef61e3c3c88377057a076419682d30d0a2e2c2a58790804f131c01380c10f41009e2788009073e0e24013844b039e1dfc047c1d905222caa013c00907660c5a007c00f0efa16b43c3400f8012169c07d83a1073e0e8c013808f09d2003c060c1b70ea9003e1bb85ad0f2a003c3d5408f8f4e16b43ed40278fda1eb43cb87a106ee13c4007c2230051002600881d30032075400e838106de003c06080c906be009c1de80090696023a004c019001e03f4004855b09a210941fe809686bf074c0ea838106de1314004855b0bfe146c29585b2804f073c0e8802686ab07440e78355164d008e0e881cf00450d561058b168183004400c801d0182003a1a2c1d303aa0dfc04d845d06dd05de00a81770edd0c7e2708c1485f7037c17d431783a2073c05342fb85f606d40df871c85f71d6c0d9872085f3158417c860f097e13242fe835f0ab10be61ad83650bfa130c2ac42f781662f42170c5cb05050b7642a85bf10610b6627c83f118210b1e0a783310b820e545c840cb86e2032a162c2930e05051e0a3860c853f172c2e28216850b0fc4163428389f6182213dc615070a17ea04cc2fb05ee) (ReplayFast.packedGroup 6 0x11fc2b9829d11d9006630984fd176e015c0a884410a86006207bc3730446234c19580f711fe184c0bc835b0243184c2bf822d049a158c2fc40f7857a053c2e084ef058e19ac3488697019a15fc16f86e1088212ec0e2408b8566069c04580e30406029c0da88d302ca23e447f826902ee01b2053c613014d038e0da88c48117069c07b81c70c260b340da81f711a60a4c111832b057a1c0c3538c7503da0764514808b142d029e12880e2807f062430980a702c6173401f40098242072c00482bf05a5051605d8025028a063a139c5ef04e50b3e1428972807b170419c814f00da2e9401e42cb8cae0b1a13fc37904fd0b261bc83c70b5a0c22162c971056f0f1c1fc818c856706d445a429f836a241a03ac0d900e90a7625480f8850b06d4482422b8456028a141c91701622382140c14f10b909ee271862e81cf039c263826284db0a5430e426384c60bfc073426b85321a22131c881036a21a2073c0e703bd085e15e837504c60a2a0b4c33903da00f410b81ab02d1039e0d78891055e1884027809306ca04dc43681af11220b8c4378291035e2244157801b1126013c1cf88750b7e13c41c482e310de09ac073848684d706bc44882af0c4207a62b9859c81cf1c5c34087150d26039a0bac5eb08a605d2064c2a70191075630981e881df09ec1f3826a814f184c0c481d50a2603ba01fc5c7014e00fc13640ef8af603ba01cc2af007107a60c48581054e07a42b1859684bf0a4412f422f86ca0c0a103c2af01c9020606c808082fb07744564037854e00da09fc2a7027d03a610d80e902fa081a040c0810215081e171844e806f036c27c86bb0212042c20a803682fb03a415380db0b06042c084817d0832081a0bec0db02f903262c1822f0212042c01bc037019109ae1c981ed04d503a610d80e910b5095e0f681d9163503a601a81bd005618841578093009e0d9409b84ff03ca0abc027839f0c4206dc074885c826f0abc3108381030a15a412d813704ad03a6037829101d109f61c082f0842b08542d780950b3509ee19b803c82c30e6c2f5816084f30d9402740ed8aca03b2116c6130459026e309809a80ab13d402a4133870e15a42ff40e38c2606241c281d5004e13042fc8563007e038c09941d5870a009c2fd411187b6075204bc3f1012e0442136c3850b6217e2134c373058908b65db85c504d104f61cf813c83eb19742cb415d82b2096208dc39f06920efa00ac369045a0c842e48014822313e408d8441087e191c24981110ba209b208dc3f1056102860ae811a80df0284376865d03ea1914037426d8aaa162a134c18901c600542bd828284b312a414242518b0a0b82124c4fb0a4503e61f880f8848b0f64038423d89ca030211bc4d909ae2372107c5ad1009068e0d1827c822313ec08841e182b607820acc159041d08d61a5807c843306dc0e084ff037208641278812843306dc0e084ff037208641718812843306dc0e084ff03be06e410c88050696204c10ec2ab0d3908660db81c11006205427f81b903be13ac0db837f06d6201c22f86211025039e2df80e6842f0ce4228421382b6044a107c1550021082e2d682018aa616fc19885e083ff07041b041fb89e20daa0f4c0a7008d079e14e82ca83ab07240e8400980120a02090c0090241074e00482da83a3002418e41cf80122f3a0e5c0090649072600482b683030f642314127838203d60c080f5024e0aac42741278392049c42686410dea188c428882f0bae16fc18f880f1036211406380b1156107263fd81b1101d06b65d0806681eb03d40c0c835036a203a07ac181004221440c0880f0c4603d4049839f074213c40d8882f10461fec1a5836b1051006e1d1801a83032134093c1b7101d01660c28569042a16bc04a8594801300240db805880bf0294143405980be01640e587bc80b3017c3eb800900be06b43a5812709ba0f241e780590da6127c232405980be01640c087ee835b002426e81ad00be01643f785eb079e0f341cf87af09e216fc18981e8835b017c0d687a30dde18843f441ad8012137402f80590fde16b409681ac80b3017c3eb81cb0f7a0e041d18617078201643a5834b06921e8c0e487ae80b306c400440198c1e00641ad805909a615442fe41c9801213741bc82bd0b5a0cc40968671039106262bb8188839706d400441c980120f241e7812d08d1002602f80090ee106b61e483cf08b206061e783cd0bd60602004c009093a1d9a0cbc0890219063e03f819a8283121423f85b50ae60502088c5cf039210c4249400980be1dc40e581d10eba0024310877680130e0402f8771001213a42f583cf079a0c4c38c8067037a1ccc22f85bf0eb10026088876b00be1dc41e483cf07960f343bc84fb09d607443ae83a30012185c3068767037a1ccc0c783190dae118c37785ad0ead063e529848114bd002626a80088223073c08881970ef104460e8875d035a04440a784430eb104460e8875d039e017c3b884e7035a044430b807d14be063c4ff41d180be070c3b841cf80be1dc40e5c4d70ecd06b60d68732807b07b401e41ad80be06f43b841978bd60f3c1e583cd09da16f46434111879e0f2c088418789c6141a0c0c4f10629017e02f807682ef1b843564175861e0cca088c1110dba11e202fc4e300bd05061f88c5b0401017e2d18495094a12ac02f84a5092a))) (q (q (ReplayFast.packedGroup 6 0x1264229869f02ea1c4c20686d50302109201bc08303a500be01b802f02d60792017c0371242010400480e7007200bc48b40398c42030a01bc009008200dc31080c301ce06c40208009006e1884061803901ce011c15788d30b7e179c0f480ee808f010401b80090c42030c0738047014e0f8a023c009008200dc31080c301ce00e400b8135095e011c4c489670bae127c1778b06808f002413e803780ae019c499804712ae01cc4ba85bf072a13c42428715174e00244b7806d006e25c2033c057008e255c03989750b7e019c03cc7170d021c543498395052205a2039c0410012029c4b8896f00e3054406680198afe0062023c057032a00240388933074a011a038c8e101ce01044b7837b001200fc4ba838504c20d1c1ce84f1058625b403889710062056c01d811d0276035432f8b8b0dd212142b985b508320c8c1ee801105ce0d94051809d03e101c64b685bd03ba1c4c38a8661174e03540a586b880af045c0b58070808301e4020891100ae2494004862107021b0c48582af003624a40278389031624542df82b9065207b415e83050d221a1c13f88a280af01040fb404781b60322020c07900120104157862107020ae406e804f0d86006c0c583290712011c4a188c512a224b44aa85bf03da0a4402b855b021e07d40948b6880af0a4411180b106f6090c0808676809b2dac3228b7e808f011c0268057127624c449e80b100b70af4164405780ae0af40b085bf0d22114202bc95f0dca2582026c37712ce26244c282bd03b2015a023c8d3120e07ec45a404180b60ddc020830b008e01344b7897511c2255c2d6812d057a16fc0d682d4809b011c02081b50616234c0398906808f010418580090c26022c023896f126623844ab8249057a05944b84047811601040da80090c260c2c45a82a70492011c1a6804c81170ddc020830b0012088c045896f11c2255c2d684dd025a0e5415e82d505921a1434580a5050631d41f6896d097611a42b38244811706d41c780f68083010402dc0e31289010602080790012016c2b3809f011625bc49988e10b5a04b415382d70d1618f41e380a5025f04340448968811706d414f838f06ee22d4153808b04d5027e0ea88b5036a24ca02dc16b00e225bc4b686e511c1010602d807900120e6404f84e502ce04bc4b788e10b5a1374096804112e20a1c05283c70cbe2e2c37485730832104427c81a3017104be1498377036a0cf4224812e82cf0a7c4ba409f84c205ac04f816702b601c44b7896d11c2136c32f8b8b0dd215cc14e896880e300bc016402382f601c4011860c813f00b404f896f11c20a0c162416792ea00bc4c2407983ca059c00481af0702188413e83eb08260e5c2f580e706ee1b0c2df8be3044601e20b3c0e702de002410381ae822f06ec13140d591c20a0c26f81a880b7069c004c05b12ca059c4c7828512e6002420785bf0d7e24fc493829101aa019a080c67f076205a206ac965131e16fc49f839b0e2a1c5c349868102d1016e142897302ce263c004840f0d7e24fc1cd838108be0e7c1a580d50e2619e4161827303160a3c493890506f6088c02d81d7089a08fc0bb80b113050356033869f0b6a084c4c5405b920a261c26e82c3131e24fc1cd80d505d604742d380411316056c123806b012e25f2004c95302ce263c49381170202259415e83970b7e0cfc1bb87e509e2019c01487130e2a089c11286870d260b44183830500b60024482410192a60cfc08b828512e6103c0b3898f07020d240c586e3127e04040b88033033206840ad8495130e262c0c2c5ad015104060b581851576040407f8a7100062a5c1888b2f05ce08320c2c93f131e06ac576815b131616f459d859f03fa2cdc1338b0c80f30af4365807882cf0a144b989050746185c0b386ef0805059e142816712e505de208842482631394098416f8362234a0a5c149023a00ee01d819881df234c45a814b01dd05960c6863f04fd058e2b5823c81970b3c017809f0195041e06c8106819706d407388c5116a15a415680cb042a06120a8c06d15a60172065c8f90c26241c06588d30b7e019c38a8ba700da04be47f88ed024b0224254833481970b0c1a380ca81e302240b740cb870e15a415680cb0b6216bc04a859881970bac1a08417052a2dcc5bc841b16e9027e167802f036a027a054c5bd0bc2077204fc33d116a0dc42b482ad013e026c48382950e061a9c5c586e90ae6166a04fc33d06e215a41568613120e0a54381808b8d4e2e2c37485730b31015e26d812d061900be10182cf00ae00bc0da88d3013e0e2c1b985bf0115027e0d2890680e716fc1c8837109e2019c01487130e361a1c35783af063601ca026c29903b203c40f18b1c805f039c1678057036a071c1c78151114613c402688c511f2027c47f85bd018a114c24c8715174e11dc06d8583005d027e0f085b50117022c033404d82a21db445181c7071e0e9419e80cb11fe056c14c826b0d4e1aa43558669171619e434383e100ce16d42db88f903b20bd42d682d700860b4c097812501520d5c15d8241064e15740f581cf03a2088432c81c90dfa013404f40cb8532032a0a8c1d5120d015e02b82b2811719941354057859e015c0da88a311a6022c14f81650b7e09a43538b8b00cd015e0da82cf0116228c073890709e20dcc1c6826d11fe056c13586a71716) (ReplayFast.packedGroup 6 0x22b41cc84ff03ee13ac000824b002e01141bb80730086076402986771716006447280770282015a025c05100e5000600b804509fe07dc03981c30086012c280844703b22d8402e81b7115a0a44592859103de110400082e708c101762808ac3054e042c03f800102aa1a82021c1c3008601bc0db805100ba0064472405d915a005c02284ff03ee0ddc12581d900a619dc5c580770952015e0be803e80a70a44111825f0482029420f81050066000a028c2a7012201da021c04302be01ca021c1c300e6005c27f81f7008a0ddc22381d9036e239446e85ad067e014c46580510d0e010c16b828f023a042c03f80a10001014638980c500a1010e33c868700be010a029c55317420cea028c48b007d012e02284ff03ee111c06b4045838606dc45e403f836e070c46f403187260af42738331093617040188307097610ba01dc32d051500e605882bd06620b2200bc0170072135c26c81bd10c500e600b8039038211aa01cc1c3002e08dc01c805c803f140400f4035836e228447e8067119d005e01d8017038606dc46e803b002e00d40db81c3008a00fc03888ca808b00ec00b80728083070c471403580ca005e166807d0c2e0d2c00b85e7006900f60a78040807700f40e181b711ca0e7427f81af070a13ac02588dd008a01940ba80c50e261c5438c86d5174e0fbc03686050a06232c0a482c3068e00ec028811d010e092a022c1c3036e238c01ec03d059a005c171821a807b011401c81b711f6011435f80570072022c236834b070a06dc275807500a600f40ee8715174e1814036814911aa0b0c179811300f2046201ec4e500a61afc02b846d06960e140db8411007a235c161845f080204641398177085611340348103041a01e40894075836e126c35f8057073211b427584ff121223d40ba80c50e261c5438c86d5174e0fbc30285030292021c08e8074808b022c1a58385036e13ac0e08815018a1c545d3880d102a11b4302806d0292201c08982f30586151463785d305d609d428b8044811706dc0e082cd00220b8c35f881280eb0d2c03a4013870a0d2c009408398d21022029c5130a2a058a015c46d0bae21e427f84af043e2e1a00bc011037a005c015846d09fe06dc0ef886b093616f410482af0c4211c4257805280f315146374017805606dc0de846d09fe185c0a184af043e005c1408b08802b0df409e401180ca004400a806b0072049a035c1bd036e219200ac011036e2402008c06500b603a40088039043207040db80e904ba0df43108801102a117c033880680230214074834b06fa00440db801501d20d2c452890900ce23540ad82f3073e01ac04b807680cf154c2df8078802b08d40744011808e0aa400a801107790056041821880230d8c1b28011002a019c12d4085838206dc409407f8216042403f80b881070aa4049400d801a067a032c1c300ca13fc0dc8077024a03a202cc00700b101ce0e1806f836e238a032c1b711bd018e2d484550b760b04042405d89b2135c47d405b80ae06dc454405790b6015c02d8039036e0704401405b836e22da02bc1c3036e22b2029c5d7170d01360f6804c80a3159c13785a700ad012e24e88dc8083170c03184b3009500c615e8393065e02d2017c2c705420d3a016c14f051a017200ac0bb01c1002601680090552005403981b1120900b600a816b035d005600480510ad201040048051055a0e1c07380150c4200e411783c2802b00240288569027e0052013c4530dbe01b200ac00901ce016c016893312de00544ab80270176255c4998067007a25c2013c00900a225bc1568569070e05cc12d81db007a25c401880650461005600480e7005a016c1a3801500a6002405b802f09e201444b7806f12e216f424c8453018a1c545d3847707d2009c06c80fd01660662013c2b1088204cc2bc857d004d01d60ce8199011212b2037c5690062009406c83f708320ac42bc857d01810056004805100b6039c2b482ad068e051c016896f12da0e1c0b9825b01da105c00a8971093207e40cb84ac802b0d941a3815b0062091c00a81f30461016e00480510ad204fc03a802d00b601ba03ac00901ce00b44a288e112de01bc0528053056e25c44b480890952066c0a2811504b101be00480e7005a0144156812e805b032c016405382ae054c012405180120b3c15480e700a2024c1a5805280a30b3c0738051069600241548b9d06c6079c1c38047002209dc0a3806712ca24fc4c5803d130d019e018806700fe0092033c0b7006205640378075004900461c385ef02da0bac1768253027208ac008806580fe041a028c009070e0b3c07380470552014411483a101b6084411c8065021501460048387059e039c023802f127e25940fd8952805f00bc0048051055a019c4ba80738c420ae413c813680cf026c004405b814a23844ab896f0616016c4a2405180120b3c154801b131d011e154818a808302fc098402f801200bc0da8009075a0b3c48388f30c26032c0c184bf0a4500be05f8050801301041c2802f001209bc2d785b10b4e159c04c80dd035e059c03388e1008e25ba033c1b5001200bc06e8041070a02640b381af04de16bc2d8807300ce23fa039c041070a00bc00488f9072209bc2d385bd09321a7c38a863b068217a2023c4f1073a1374023897100cf00c41438095083202e202bc4ed008f)) (q (ReplayFast.packedGroup 6 0x77c01b80108033007401740118022004e004800e802307fc1bf82ab0236093c361802b00520a5c03685bf0099003e00881b9073e077c1a4800f001b0e0412a400780760004008802f005a0034003811f0021003608f800d00260064022804f065a013c01f8045057a0b240204019801a006400980df018e18841c08359053601bc54a4019801a037c0638013023e18841c0806506b201a403789b50366014400c8030801b037c08f8621001a0b8c1a58093018e004c03281b300a2033c0f68339151a1bb4552402d805e004406e811e8027037c0214011807600bc0048bff00921884006800901ba2ffc023801100260d2c06380350012016c02c81ed00fa017419c8aa50c8a2aa2008c009008e0374029805b009600b401c8010809300240dc4043804600d4021403b82d600240ef40378c4200be004802e806b00d402980b1005900d605780ab0075009e6038c14804702b4057803e8043002462282e50011006e2618192802b06ec000400f9026009c07a80730ffe015c5f680150dea03ec41985a70036207c165800e80372fb402b802110ae17ac03987ff0dea20cc00d802701ea00541bc85b9104e0cb41ba82170046099401a401b80362fb2013c0730ffe015c3788bec802b2fac02b883901f620e402b801509e6204c0d885090ffd006e3118056802b015c311807910ae03d42de85a7073a13c4024801510661944425801b003e1b745d386e10daa1c54031848700ea12642298049002a20cc03c885709e217ac39686ef10260e8426e8827172e009c23180d101a615d40958123022200da03cc04917d620e402b85e500eb1ffc039c1b1102500fe01f80730c3e2292039c4b1007d0196035806480e306cc018406f836600fc0ec803080db06cc028406b854a0a8c0174069836600fa033c1b300750196004802900b1017e53580f315110076004801d0371012646381b5128e131c02440018002039a02ec00105b9016e000883080b3000441240578002214a029c001108d014600088d2809f0004488404b800220aa024c00112a5011e000881c808b000448a404380022482020c001124900fe00088a2807b0004470403b800223ca018c001118900b60008810805700041ef402980020ea2004c00100110096000846f0011005e255850c80232124000c1c3036e0002003c621001900060e08007002218840de80170fe60004006c00d003b0d2c10e4007800e204a008c4ff0022202200dc84b02a220ca006c19105560d94006401986ee0062003c0070435005e003821b000e03a40358007002e0abc027839f003618840de802a802f13fc008c1af000f06dc0008011013601dc0008011055a022408680bb016e009401d81c3003a00b400b8007005100b600080591179001e00380c2803b004403b808900020ab404880cd007a043405d80b7004a00ec0e184eb0062005c00e88b91206235c0f6802c803b0074459836b11a100761ce849b0d3e1c5434982c7067e0074467403191ca22b446f849b067e00c2016c2bd065a00b201ec2ad0452160c06d8633074a0a22008c00100820aa400d801709d62354484803f116e00441b588c68023006c4848011007a23ea01fc2a90036242400b88d50aa61c5434985bf072a09c40f38329118e0af418281eb01b6084201dc45702b900960cb8081004900d615e803a805b0e54016402f810a2fa200fc4ed0c09005e1bf804680230b34008400d870e0c0a000c001001a007a000c01700020e040178621055e046c00d82e309d600340db8895114e0dac44c4017801a005a017c00d036e229200bc017036e225a00fc1c1036e2002006c1c1001a007c0db880c803f0704006802f0002127400f402f801a021200fc1b70476005c000801f0c420e0440a820f0402201c1a4835903b20cfc59e401f836e2012006c001006a0abc0178495002e01dc0448091021a00341a480831826007a006c089001a0d7201ac1b711f61274017c001002e0e0401782af05c61884639818b06b200d40db808f117222ac10588b0806b016c0db88bb00ce2322017c001070200d400b803f074602f430b85e706b2073401781b711aa095c45b403f807e06dc01a8001121223ec2d6820111aa0d240ad80f111dd00d6000838100860abc171862118e6062c15c8329002e01140db803511ee240c10588d0806b007401a88b0803b16b400e88d7015222aa022c1b70051010e0008017036e00bc48081b7070223ec2d6801d11aa0d2403e86e3121222dc19f80a8807f005c017c1b7118d00a646488c1118600f445d401d8b5a0cc4017401984460a44011400f86ee07643624001836e116c0e1800f0082226c00b88bd0002184c06d8179115a0d6c1d381211196006401f400f838623940e1889b0002036c456822309d6005c45e83770052232c1ce85eb001e236c06681d905220cfc00e85730086140403b8045007e1a7c054871302fe19e420f825e808b12a40ad80f88087005c0e188bd067e226c0ec800101b622b40018049006601dc202840b07e2125401f8031830a2372007c1c300020104018889b01b622b400b88bd088e0764148800e8063070c44d800101b622b411188e505220334275801d0ae601042b3828701fe1662011c2bd065a0bf2007c56703120264007861306b6147401180ff165500660a780308003116c0e1804b036e) (q (ReplayFast.packedGroup 4 0x6cc0014005800e0014006802d03760072003c00909c6168c00484a500ed0016016800d000e0094002400783760032002c005001a0534016839d0d3e1c545d3801f000d003601080008017300c0144007836206ec46e400583622392001c009001e000c0df803c8007001c004800f00060e0400881df046600bc0c5400381ca0abc0018637001d000e06e800d055600d401182af018e0a9401c8003089a00145338a6901d6106c530805f00161b6a002c2ab000600c40194003801a00e400282ab006a008c15780c714c6000c31282a5055e018400b808c8007001415582af018e18e4001400d80ca08ec1558035000a008c15781df00d200ac00c82230bd601c41bb825f0cee0d0c036839f06920032002c077006a0abc15282ab018e008c01b8625007200ec013800500c2006c1ff850c8037189400d8bf8800b13d41028a6500360b9c00240278c4a0a94157803f040a29941738026807f018422083ff00a900ee01b8625002e01da01cc62500f601dc00b8000806f0aac00c806e806b0bfc03340118022047a018c2ff0033037c00c40298362202200cc1df001e00a401a81b9003200c400340358696047a014c00f04c206e41a5802880630e7c238800d056900a6032848d005100be03582b4805b131c004401d8362237a008c0df00d2) (ReplayFast.packedGroup 1 0x4800d000a001c001800b0001001e00a80038012000c00380768007061c001400d84f6000a004c4f50005001e25580038026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18690 : (runProg 6 (evenMask 217) (s18690,get4 s18690 0) p18690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s18690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4753 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z991 20),Z6350,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1859,(R Z3234 u64 64)⟩,⟨⟨Z174,(R Z5008 u56 56),Z174,Z174⟩,⟨Z1191,Z6816,Z1191,Z1191⟩,Z2223,Z3540⟩,⟨⟨Z385,(R (R Z5179 u56 56) u78 78),Z385,Z385⟩,⟨Z1380,Z7332,Z1380,Z1380⟩,(R u16 Z2453 16),Z3854⟩,⟨⟨(R u16 Z584 16),(R (R Z5785 u36 36) u56 56),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7741 u104 104),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2822,Z4326⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4816 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1010 20),Z6422,(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z1943,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z5095 u78 78) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1231,Z6957,Z1231,Z1231⟩,(R u60 Z2261 60),Z3594⟩,⟨⟨Z465,Z5476,Z465,Z465⟩,⟨Z1409,Z7503,Z1409,Z1409⟩,(R u113 Z2514 113),Z4006⟩,⟨⟨(R Z617 u80 80),Z5990,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1581 93),(R u113 Z2921 113),Z4450⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4864 u36 36) u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1117,(R Z6502 u104 104),Z1117,Z1117⟩,(R (R u103 Z2026 103) u104 104),Z3351⟩,⟨⟨(R Z294 u78 78),(R (R Z5120 u78 78) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1267 29),(R Z7087 u104 104),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2314 109),Z3644⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z5588 u36 36),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z7523 u104 104),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u113 Z2614 113),Z4080⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z6070 u104 104),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,(R Z1655 u80 80),(R u60 Z3009 60),(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4911 u36 36) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z6713,Z1148,Z1148⟩,Z2156,Z3452⟩,⟨⟨Z354,(R Z5143 u78 78),Z354,Z354⟩,⟨Z1346,Z7208,Z1346,Z1346⟩,(R u109 Z2357 109),Z3722⟩,⟨⟨(R Z560 u79 79),(R Z5688 u106 106),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1487 93),(R Z7551 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 Z2762 126),(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R Z930 u84 84),Z6178,(R Z930 u84 84),(R Z930 u84 84)⟩,(R Z1760 u106 106),(R u60 (R u52 Z3061 52) 60),Z4689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4757 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z995 20),Z6362,(R u20 Z995 20),(R u20 Z995 20)⟩,(R (R Z1869 u104 104) u116 116),(R Z3258 u125 125)⟩,⟨⟨Z185,(R Z5036 u106 106),Z185,Z185⟩,⟨Z1197,(R Z6858 u104 104),Z1197,Z1197⟩,Z2236,Z3566⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z5189 u56 56) u78 78),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1384,(R Z7382 u64 64),Z1384,Z1384⟩,(R Z2484 u80 80),Z3866⟩,⟨⟨Z595,(R Z5846 u106 106),Z595,Z595⟩,Z1553,(R u103 Z2833 103),Z4345⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z6447 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1973 u104 104),Z3317⟩,⟨⟨Z257,(R Z5102 u78 78),Z257,Z257⟩,⟨Z1241,Z6990,Z1241,Z1241⟩,Z2277,Z3615⟩,⟨⟨Z476,Z5502,Z476,Z476⟩,⟨Z1413,Z7510,Z1413,Z1413⟩,(R u113 Z2518 113),Z4030⟩,⟨⟨(R Z696 u13 13),Z6018,(R Z696 u13 13),(R Z696 u13 13)⟩,(R u93 Z1594 93),(R u60 Z2949 60),Z4470⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4884 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z6542,Z1127,Z1127⟩,(R (R (R Z2051 u36 36) u39 39) u56 56),Z3375⟩,⟨⟨(R Z298 u78 78),(R Z5126 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),Z7093,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2319 109),Z3651⟩,⟨⟨Z512,(R Z5611 u36 36),Z512,Z512⟩,⟨Z1445,(R Z7531 u104 104),Z1445,Z1445⟩,(R Z2626 u116 116),Z4102⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6094,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u49 (R u1 Z1669 1) 49),Z3041,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4917 u56 56) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1169,(R Z6723 u104 104),Z1169,Z1169⟩,Z2161,Z3460⟩,⟨⟨(R u16 Z361 16),(R (R (R Z5150 u36 36) u78 78) u106 106),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1354,Z7307,Z1354,Z1354⟩,(R u45 Z2385 45),Z3737⟩,⟨⟨(R Z564 u79 79),(R Z5712 u36 36),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1493 93),Z7576,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u126 Z2775 126),(R Z4165 u78 78)⟩,⟨⟨Z934,Z6206,Z934,Z934⟩,Z1765,(R (R u60 Z3075 60) u64 64),(R Z4695 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4763 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1001 20),Z6374,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u109 (R u103 Z1899 103) 109),(R Z3263 u125 125)⟩,⟨⟨(R Z192 u84 84),(R Z5047 u56 56),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1202 20),Z6918,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2240,Z3574⟩,⟨⟨(R u1 Z408 1),Z5438,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z7492,Z1390,Z1390⟩,(R (R (R u49 Z2505 49) u50 50) u51 51),Z3881⟩,⟨⟨Z605,Z5954,Z605,Z605⟩,(R u29 Z1557 29),Z2875,Z4374⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4844,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,(R Z6462 u104 104),Z1091,Z1091⟩,(R u103 Z2015 103),Z3321⟩,⟨⟨Z267,(R (R Z5108 u78 78) u106 106),Z267,Z267⟩,⟨(R Z1248 u84 84),(R Z7036 u64 64),(R Z1248 u84 84),(R Z1248 u84 84)⟩,(R (R Z2292 u106 106) u124 124),Z3620⟩,⟨⟨Z480,Z5527,Z480,Z480⟩,⟨(R u60 Z1417 60),(R Z7514 u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2554 113),(R Z4050 u78 78)⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z6038,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,Z1637,(R u126 Z2990 126),Z4496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4893,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,Z6562,Z1137,Z1137⟩,(R (R Z2056 u36 36) u56 56),Z3386⟩,⟨⟨(R u15 Z314 15),(R Z5132 u78 78),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1328,Z7126,Z1328,Z1328⟩,(R u109 Z2326 109),Z3691⟩,⟨⟨Z536,Z5620,Z536,Z536⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z7538 u64 64),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2713 113),Z4119⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6114,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u113 (R u65 Z1695 65) 113),Z3045,(R Z4649 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4975 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1178,Z6795,Z1178,Z1178⟩,Z2198,Z3506⟩,⟨⟨(R u16 Z367 16),(R (R Z5156 u36 36) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1358,Z7311,Z1358,Z1358⟩,(R u45 (R u15 Z2398 15) 45),Z3763⟩,⟨⟨Z569,Z5738,Z569,Z569⟩,⟨(R u29 Z1501 29),(R Z7626 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2783,(R Z4171 u78 78)⟩,⟨⟨Z980,Z6238,Z980,Z980⟩,(R u103 Z1796 103),(R u126 Z3196 126),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u20 Z1005 20) 52),Z6402,(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,Z1925,Z3298⟩,⟨⟨(R u65 Z221 65),(R Z5090 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1212 20),Z6949,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u60 Z2245 60),Z3579⟩,⟨⟨(R u65 Z447 65),(R Z5467 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z7499,Z1395,Z1395⟩,(R u113 Z2509 113),Z3885⟩,⟨⟨(R Z612 u80 80),Z5974,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u29 (R u15 Z1567 15) 29),(R (R Z2889 u104 104) u116 116),Z4404⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4855 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z6486,Z1108,Z1108⟩,(R u103 Z2022 103),Z3328⟩,⟨⟨Z277,(R Z5114 u78 78),Z277,Z277⟩,⟨(R Z1253 u84 84),Z7083,(R Z1253 u84 84),(R Z1253 u84 84)⟩,(R u45 Z2306 45),Z3637⟩,⟨⟨Z488,(R (R Z5547 u36 36) u56 56),Z488,Z488⟩,⟨(R u60 (R u20 Z1422 20) 60),Z7519,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u113 Z2558 113),Z4066⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z6054,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,Z1645,(R u60 Z3002 60),Z4531⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4906 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R Z6622 u104 104),Z1144,Z1144⟩,(R Z2133 u106 106),Z3424⟩,⟨⟨(R u103 Z333 103),(R (R Z5138 u36 36) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1335,Z7203,Z1335,Z1335⟩,(R u45 Z2333 45),Z3713⟩,⟨⟨Z547,(R (R Z5665 u36 36) u106 106),Z547,Z547⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z7543 u104 104),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R Z2731 u125 125),(R Z4143 u78 78)⟩,⟨⟨(R u20 Z894 20),Z6130,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1712,(R Z3049 u124 124),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z5001,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1184,Z6806,Z1184,Z1184⟩,Z2211,Z3528⟩,⟨⟨(R u16 Z371 16),(R (R Z5173 u78 78) u106 106),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1369,Z7316,Z1369,Z1369⟩,(R u109 (R u103 Z2419 103) 109),Z3816⟩,⟨⟨(R u16 Z577 16),(R Z5774 u36 36),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1506 29),Z7638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u103 Z2816 103),(R Z4187 u78 78)⟩,⟨⟨(R Z985 u84 84),Z6258,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1815,(R u126 (R Z3206 u125 125) 126),Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4754 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z992 20),Z6354,(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R Z1865 u104 104) u116 116),(R Z3235 u64 64)⟩,⟨⟨Z178,(R Z5015 u36 36),Z178,Z178⟩,⟨Z1192,(R Z6817 u64 64),Z1192,Z1192⟩,Z2224,Z3542⟩,⟨⟨Z391,(R Z5182 u78 78),Z391,Z391⟩,⟨Z1381,Z7341,Z1381,Z1381⟩,(R Z2456 u64 64),Z3860⟩,⟨⟨Z589,(R Z5807 u56 56),Z589,Z589⟩,⟨(R u93 Z1531 93),Z7749,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u103 Z2823 103),Z4334⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z6430,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1969,(R u126 Z3306 126)⟩,⟨⟨Z244,(R Z5097 u78 78),Z244,Z244⟩,⟨Z1235,(R Z6958 u64 64),Z1235,Z1235⟩,(R Z2264 u36 36),Z3596⟩,⟨⟨Z466,(R Z5477 u56 56),Z466,Z466⟩,⟨Z1410,(R Z7504 u104 104),Z1410,Z1410⟩,(R u113 Z2515 113),Z4008⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5998 u104 104),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1583 93),(R u113 Z2927 113),Z4451⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4867 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z6506,Z1119,Z1119⟩,(R (R u103 Z2027 103) u104 104),Z3352⟩,⟨⟨(R Z295 u78 78),(R Z5121 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z7088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2315 109),Z3645⟩,⟨⟨(R Z509 u106 106),Z5593,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z7524,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u113 Z2615 113),Z4088⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z6074,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,(R Z1656 u80 80),Z3018,Z4550⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4914 u78 78) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z6717,Z1158,Z1158⟩,Z2157,Z3454⟩,⟨⟨(R u16 Z355 16),(R (R Z5144 u56 56) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1347,Z7212,Z1347,Z1347⟩,(R u126 (R u109 Z2358 109) 126),Z3729⟩,⟨⟨(R Z561 u79 79),Z5693,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1489 93),(R Z7560 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u126 Z2771 126),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨(R Z931 u84 84),Z6182,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1761,(R u60 (R u52 Z3066 52) 60),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4758 u36 36) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z996 20) 52),Z6366,(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,(R (R Z1870 u104 104) u116 116),(R Z3259 u125 125)⟩,⟨⟨(R Z188 u84 84),(R Z5037 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1198,Z6887,Z1198,Z1198⟩,Z2237,Z3569⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5426,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1385,Z7489,Z1385,Z1385⟩,(R (R Z2485 u80 80) u104 104),Z3868⟩,⟨⟨Z599,(R Z5853 u56 56),Z599,Z599⟩,(R u29 Z1554 29),Z2835,Z4352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z6450,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1974 u104 104),Z3318⟩,⟨⟨Z261,(R Z5103 u78 78),Z261,Z261⟩,⟨Z1242,Z6994,Z1242,Z1242⟩,Z2286,Z3617⟩,⟨⟨Z477,(R Z5511 u36 36),Z477,Z477⟩,⟨Z1414,(R Z7511 u64 64),Z1414,Z1414⟩,(R u113 Z2519 113),Z4032⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z6022,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,(R Z1604 u79 79),(R u60 Z2950 60),(R Z4486 u106 106)⟩⟩,⟨⟨⟨Z87,(R (R Z4885 u56 56) u106 106),Z87,Z87⟩,⟨Z1133,Z6550,Z1133,Z1133⟩,(R (R Z2052 u36 36) u39 39),Z3380⟩,⟨⟨(R Z299 u78 78),(R Z5127 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1304,(R Z7094 u64 64),Z1304,Z1304⟩,(R u109 Z2321 109),Z3665⟩,⟨⟨(R u15 Z518 15),(R Z5612 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1451,Z7532,Z1451,Z1451⟩,Z2681,Z4103⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u49 (R u1 Z1675 1) 49),Z3042,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4920 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,Z6726,Z1170,Z1170⟩,Z2162,Z3463⟩,⟨⟨(R u16 Z362 16),(R (R Z5151 u36 36) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1355,Z7308,Z1355,Z1355⟩,(R u45 (R u15 Z2386 15) 45),Z3739⟩,⟨⟨Z565,(R (R Z5713 u36 36) u56 56),Z565,Z565⟩,⟨(R u93 Z1494 93),(R Z7577 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u126 Z2777 126),(R Z4167 u78 78)⟩,⟨⟨Z936,Z6214,Z936,Z936⟩,(R (R Z1787 u36 36) u39 39),(R u45 (R u29 Z3121 29) 45),(R Z4696 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4764 u56 56) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z1002 20) 52),Z6382,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,(R u109 (R u103 Z1911 103) 109),(R u126 Z3292 126)⟩,⟨⟨(R Z193 u84 84),Z5050,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1203,Z6946,Z1203,Z1203⟩,Z2241,Z3575⟩,⟨⟨(R u65 Z434 65),(R Z5444 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z7493 u104 104),Z1392,Z1392⟩,(R u113 Z2506 113),Z3882⟩,⟨⟨Z606,Z5958,Z606,Z606⟩,(R u29 Z1564 29),Z2881,Z4378⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4845 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z6466,Z1095,Z1095⟩,(R u103 Z2016 103),Z3323⟩,⟨⟨Z268,(R Z5109 u78 78),Z268,Z268⟩,⟨(R Z1249 u84 84),Z7039,(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R Z2293 u124 124),Z3632⟩,⟨⟨Z481,Z5537,Z481,Z481⟩,⟨(R u20 Z1418 20),Z7515,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2555 113),(R Z4051 u78 78)⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z6046,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,Z1639,(R (R Z2996 u106 106) u124 124),Z4510⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4894 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R Z6599 u64 64),Z1140,Z1140⟩,(R u45 Z2084 45),Z3412⟩,⟨⟨(R u15 Z317 15),(R Z5133 u78 78),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1329,Z7155,Z1329,Z1329⟩,(R (R u109 Z2328 109) u125 125),Z3707⟩,⟨⟨Z541,(R Z5643 u56 56),Z541,Z541⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7539 u104 104),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2714 113),(R Z4130 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6118,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u113 (R u65 Z1701 65) 113),(R Z3046 u124 124),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R Z6798 u104 104),Z1180,Z1180⟩,Z2199,Z3510⟩,⟨⟨(R u16 Z368 16),(R Z5160 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1359,(R Z7312 u104 104),Z1359,Z1359⟩,(R u109 Z2409 109),Z3767⟩,⟨⟨(R u16 Z570 16),(R Z5743 u56 56),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),Z7633,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2787,(R Z4172 u78 78)⟩,⟨⟨Z982,Z6242,Z982,Z982⟩,(R u103 Z1797 103),(R u126 Z3197 126),(R Z4733 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4807,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z1007 20) 52),Z6406,(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,Z1936,Z3299⟩,⟨⟨(R u65 Z226 65),(R Z5091 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1213 20),Z6950,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u60 Z2248 60),Z3589⟩,⟨⟨Z455,(R Z5468 u36 36),Z455,Z455⟩,⟨Z1396,(R Z7500 u64 64),Z1396,Z1396⟩,(R u113 Z2510 113),Z3886⟩,⟨⟨(R Z613 u80 80),Z5978,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1568 29),(R Z2890 u104 104),(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4861 u36 36) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R Z6490 u64 64),Z1111,Z1111⟩,(R u103 Z2023 103),Z3333⟩,⟨⟨Z285,(R Z5115 u78 78),Z285,Z285⟩,⟨Z1254,Z7084,Z1254,Z1254⟩,(R u45 Z2307 45),Z3639⟩,⟨⟨Z499,Z5554,Z499,Z499⟩,⟨(R u20 Z1424 20),Z7520,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R Z2574 u116 116),Z4071⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z6058,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,Z1650,(R u60 Z3003 60),Z4534⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4907 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,Z6634,Z1145,Z1145⟩,Z2150,Z3427⟩,⟨⟨(R u103 Z336 103),(R Z5139 u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1337,Z7204,Z1337,Z1337⟩,(R u45 Z2334 45),Z3715⟩,⟨⟨Z548,(R Z5667 u36 36),Z548,Z548⟩,⟨(R u93 Z1484 93),(R Z7544 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2734,(R Z4146 u78 78)⟩,⟨⟨Z926,Z6142,Z926,Z926⟩,Z1730,(R Z3050 u124 124),(R Z4670 u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5002 u36 36),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1186,Z6807,Z1186,Z1186⟩,Z2212,Z3530⟩,⟨⟨(R u16 Z373 16),(R (R (R Z5174 u56 56) u78 78) u106 106),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1370,Z7318,Z1370,Z1370⟩,(R u109 Z2420 109),Z3823⟩,⟨⟨(R u16 Z578 16),(R (R Z5775 u36 36) u56 56),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1508 29),Z7641,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2818,Z4314⟩,⟨⟨(R Z986 u84 84),Z6266,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1846,(R u126 (R Z3207 u125 125) 126),Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4755 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u20 Z993 20) 52),Z6355,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,(R (R Z1867 u104 104) u116 116),Z3237⟩,⟨⟨Z180,(R Z5016 u36 36),Z180,Z180⟩,⟨Z1193,Z6818,Z1193,Z1193⟩,Z2225,Z3563⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5183 u56 56) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1382,Z7351,Z1382,Z1382⟩,(R Z2482 u104 104),Z3861⟩,⟨⟨Z593,Z5810,Z593,Z593⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7798 u104 104),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u103 Z2830 103),Z4336⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),Z6438,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R Z1971 u104 104),Z3310⟩,⟨⟨Z247,(R (R Z5098 u56 56) u78 78),Z247,Z247⟩,⟨Z1236,Z6960,Z1236,Z1236⟩,Z2273,Z3613⟩,⟨⟨Z469,(R Z5489 u106 106),Z469,Z469⟩,⟨Z1411,Z7505,Z1411,Z1411⟩,(R u113 Z2516 113),(R Z4012 u36 36)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6002,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1590 93),(R Z2942 u125 125),Z4452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4870,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z6534,Z1124,Z1124⟩,(R (R u103 Z2028 103) u104 104),Z3359⟩,⟨⟨Z296,(R Z5122 u78 78),Z296,Z296⟩,⟨(R u93 Z1286 93),Z7090,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2317 109),Z3647⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5603,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1440,Z7528,Z1440,Z1440⟩,(R u113 Z2616 113),(R Z4095 u106 106)⟩,⟨⟨(R u16 Z789 16),Z6082,(R u16 Z789 16),(R u16 Z789 16)⟩,(R Z1657 u80 80),Z3037,Z4551⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4915 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,Z6718,Z1164,Z1164⟩,Z2158,Z3456⟩,⟨⟨Z357,(R Z5147 u78 78),Z357,Z357⟩,⟨Z1348,Z7224,Z1348,Z1348⟩,(R u126 (R u109 Z2363 109) 126),Z3733⟩,⟨⟨Z562,(R Z5698 u56 56),Z562,Z562⟩,⟨(R u93 Z1490 93),Z7567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2773,(R Z4156 u78 78)⟩,⟨⟨(R Z932 u84 84),Z6186,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1762 u106 106),(R u60 (R u52 Z3067 52) 60),(R Z4693 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4761 u78 78) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z998 20) 52),(R Z6370 u104 104),(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,Z1871,(R Z3260 u125 125)⟩,⟨⟨(R Z190 u84 84),Z5042,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1199,Z6890,Z1199,Z1199⟩,Z2238,Z3570⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z5433 u36 36),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1388,Z7490,Z1388,Z1388⟩,(R (R Z2486 u80 80) u104 104),Z3875⟩,⟨⟨Z600,Z5856,Z600,Z600⟩,(R u29 Z1555 29),Z2868,Z4366⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4839 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z6454,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1975,Z3319⟩,⟨⟨Z262,(R Z5104 u78 78),Z262,Z262⟩,⟨Z1243,(R Z7009 u104 104),Z1243,Z1243⟩,(R (R Z2289 u106 106) u124 124),Z3618⟩,⟨⟨Z478,Z5516,Z478,Z478⟩,⟨(R u20 Z1415 20),Z7512,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2521 113),(R Z4033 u56 56)⟩,⟨⟨(R u15 Z741 15),(R Z6026 u64 64),(R u15 Z741 15),(R u15 Z741 15)⟩,Z1606,(R u60 Z2962 60),Z4494⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4889,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,Z6554,Z1134,Z1134⟩,(R (R (R Z2053 u36 36) u39 39) u56 56),Z3382⟩,⟨⟨Z300,(R (R Z5128 u36 36) u78 78),Z300,Z300⟩,⟨Z1307,Z7121,Z1307,Z1307⟩,(R u109 Z2322 109),Z3689⟩,⟨⟨(R u15 Z519 15),(R (R Z5613 u36 36) u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1461 u84 84) u124 124),Z7536,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u49 Z2682 49),Z4104⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6102,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u49 (R u1 Z1678 1) 49),Z3043,Z4604⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4961,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z6793,Z1172,Z1172⟩,Z2189,Z3465⟩,⟨⟨(R u16 Z364 16),(R (R Z5152 u36 36) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1356,Z7309,Z1356,Z1356⟩,(R u45 Z2394 45),Z3756⟩,⟨⟨(R u16 Z566 16),Z5720,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1496 93),Z7586,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u126 Z2778 126),(R Z4169 u78 78)⟩,⟨⟨(R u20 Z941 20),Z6218,(R u20 Z941 20),(R u20 Z941 20)⟩,(R (R (R Z1788 u36 36) u39 39) u51 51),(R u45 (R u29 Z3124 29) 45),Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4767 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1003 20),Z6394,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u109 (R u103 Z1912 103) 109),(R u126 Z3293 126)⟩,⟨⟨(R u1 Z195 1),(R Z5088 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1206 20),Z6947,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2242,Z3577⟩,⟨⟨(R u65 Z441 65),Z5449,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z7494,Z1393,Z1393⟩,(R u113 Z2507 113),Z3883⟩,⟨⟨Z607,Z5962,Z607,Z607⟩,(R u29 (R u15 Z1565 15) 29),(R (R Z2887 u104 104) u116 116),(R Z4394 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4853,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,Z6474,Z1096,Z1096⟩,(R u103 Z2019 103),Z3325⟩,⟨⟨Z269,(R Z5110 u78 78),Z269,Z269⟩,⟨(R Z1250 u84 84),Z7054,(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R u45 Z2297 45),Z3633⟩,⟨⟨Z483,(R Z5545 u36 36),Z483,Z483⟩,⟨(R u60 Z1420 60),Z7517,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2556 113),(R Z4052 u78 78)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z6047,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,Z1641,Z2999,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4897,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1142,(R Z6610 u104 104),Z1142,Z1142⟩,(R u45 Z2089 45),Z3413⟩,⟨⟨(R Z323 u39 39),(R (R Z5134 u56 56) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,Z7156,Z1330,Z1330⟩,Z2329,Z3708⟩,⟨⟨Z542,Z5646,Z542,Z542⟩,⟨(R u29 Z1473 29),(R Z7541 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2719 113),(R Z4138 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6122,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3047 u124 124),(R Z4654 u106 106)⟩⟩,⟨⟨⟨Z139,Z4997,Z139,Z139⟩,⟨Z1181,Z6799,Z1181,Z1181⟩,Z2209,Z3512⟩,⟨⟨Z369,(R (R Z5161 u56 56) u78 78),Z369,Z369⟩,⟨Z1360,Z7313,Z1360,Z1360⟩,(R u109 (R u103 Z2410 103) 109),Z3773⟩,⟨⟨(R u16 Z572 16),Z5746,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1503 29),(R Z7635 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2802,(R (R Z4174 u56 56) u78 78)⟩,⟨⟨(R Z983 u84 84),Z6246,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u103 Z1808 103),(R u126 Z3202 126),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z1008 20) 52),Z6410,(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,Z1937,Z3300⟩,⟨⟨(R u65 Z227 65),(R (R Z5092 u36 36) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,(R Z6951 u104 104),Z1229,Z1229⟩,(R u60 Z2254 60),Z3591⟩,⟨⟨Z459,(R (R Z5469 u36 36) u56 56),Z459,Z459⟩,⟨Z1406,Z7501,Z1406,Z1406⟩,(R u113 Z2512 113),(R Z3978 u78 78)⟩,⟨⟨(R Z614 u80 80),Z5982,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u29 (R u15 Z1569 15) 29),(R (R Z2891 u104 104) u116 116),Z4418⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4862 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z6494,Z1114,Z1114⟩,(R (R u103 Z2024 103) u104 104),Z3337⟩,⟨⟨Z286,(R Z5116 u78 78),Z286,Z286⟩,⟨(R u29 Z1255 29),Z7085,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 (R Z2312 u13 13) 45),Z3641⟩,⟨⟨(R Z506 u78 78),(R Z5567 u106 106),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1426 60),(R Z7521 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2612 113),Z4075⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z6062,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,(R Z1653 u80 80),(R u60 Z3005 60),Z4535⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4909 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z6642,Z1146,Z1146⟩,Z2151,Z3437⟩,⟨⟨(R Z347 u79 79),(R (R Z5141 u78 78) u106 106),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1342,Z7205,Z1342,Z1342⟩,(R u45 Z2336 45),Z3718⟩,⟨⟨Z554,(R (R Z5668 u36 36) u56 56),Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R Z7545 u64 64) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2744,(R Z4147 u78 78)⟩,⟨⟨Z927,Z6150,Z927,Z927⟩,(R (R Z1735 u36 36) u50 50),(R u60 (R u52 Z3054 52) 60),(R Z4671 u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5006,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1187,(R Z6810 u104 104),Z1187,Z1187⟩,Z2215,Z3533⟩,⟨⟨Z380,(R (R Z5177 u78 78) u106 106),Z380,Z380⟩,⟨Z1374,Z7320,Z1374,Z1374⟩,(R u109 (R u103 Z2422 103) 109),Z3830⟩,⟨⟨Z580,(R (R Z5779 u36 36) u56 56),Z580,Z580⟩,⟨(R u93 Z1527 93),Z7671,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u103 Z2819 103),Z4318⟩,⟨⟨Z988,Z6286,Z988,Z988⟩,Z1848,(R u126 (R Z3208 u125 125) 126),Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4756 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z994 20),Z6358,(R u20 Z994 20),(R u20 Z994 20)⟩,(R Z1868 u116 116),Z3242⟩,⟨⟨Z182,(R (R Z5017 u36 36) u56 56),Z182,Z182⟩,⟨Z1195,(R Z6821 u104 104),Z1195,Z1195⟩,Z2235,Z3564⟩,⟨⟨(R Z402 u104 104),(R Z5186 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1383,Z7381,Z1383,Z1383⟩,(R (R Z2483 u80 80) u104 104),Z3864⟩,⟨⟨Z594,(R (R Z5843 u56 56) u106 106),Z594,Z594⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7832 u64 64),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u103 Z2832 103),(R Z4342 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4822 u56 56),Z35,Z35⟩,⟨(R u29 Z1051 29),(R Z6446 u64 64),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R Z1972 u104 104),(R Z3315 u124 124)⟩,⟨⟨Z256,(R Z5101 u78 78),Z256,Z256⟩,⟨Z1237,(R Z6970 u64 64),Z1237,Z1237⟩,Z2275,Z3614⟩,⟨⟨Z472,(R Z5499 u56 56),Z472,Z472⟩,⟨Z1412,Z7509,Z1412,Z1412⟩,(R u113 Z2517 113),Z4016⟩,⟨⟨(R u16 Z682 16),Z6010,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u93 Z1592 93),Z2946,Z4466⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4871,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z6538 u104 104),Z1125,Z1125⟩,(R u103 Z2029 103),Z3373⟩,⟨⟨(R Z297 u78 78),(R (R Z5123 u56 56) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),Z7092,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2318 109),Z3649⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z5604 u56 56),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1442,Z7529,Z1442,Z1442⟩,(R u113 Z2617 113),Z4099⟩,⟨⟨(R u16 Z796 16),Z6086,(R u16 Z796 16),(R u16 Z796 16)⟩,(R Z1658 u80 80),Z3038,(R Z4554 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4916 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6721,Z1167,Z1167⟩,Z2159,Z3458⟩,⟨⟨(R u16 Z358 16),(R (R Z5148 u36 36) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1349,Z7235,Z1349,Z1349⟩,(R u45 Z2383 45),Z3735⟩,⟨⟨(R Z563 u79 79),Z5701,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1491 93),(R Z7570 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u126 Z2774 126),(R (R Z4163 u78 78) u106 106)⟩,⟨⟨(R Z933 u84 84),Z6190,(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z1763 u106 106),(R u60 (R u52 Z3072 52) 60),(R Z4694 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4762 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z999 20) 52),(R Z6371 u104 104),(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,(R Z1894 u39 39),(R Z3261 u125 125)⟩,⟨⟨(R Z191 u84 84),(R Z5043 u56 56),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1201,Z6903,Z1201,Z1201⟩,Z2239,Z3572⟩,⟨⟨Z406,Z5434,Z406,Z406⟩,⟨Z1389,Z7491,Z1389,Z1389⟩,(R (R Z2487 u80 80) u104 104),Z3880⟩,⟨⟨Z601,(R Z5865 u56 56),Z601,Z601⟩,(R u29 (R u15 Z1556 15) 29),Z2870,Z4370⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z6458,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1976 u104 104),Z3320⟩,⟨⟨Z263,(R (R Z5105 u36 36) u78 78),Z263,Z263⟩,⟨Z1247,Z7017,Z1247,Z1247⟩,(R (R Z2291 u106 106) u124 124),Z3619⟩,⟨⟨Z479,(R Z5522 u36 36),Z479,Z479⟩,⟨Z1416,Z7513,Z1416,Z1416⟩,(R u113 Z2553 113),(R Z4034 u56 56)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z6030,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,(R Z1628 u64 64),(R u126 Z2979 126),Z4495⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4890 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,Z6558,Z1135,Z1135⟩,(R (R (R Z2055 u36 36) u39 39) u56 56),Z3385⟩,⟨⟨(R u15 Z308 15),(R (R Z5131 u78 78) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1316,Z7125,Z1316,Z1316⟩,(R u109 Z2324 109),Z3690⟩,⟨⟨(R u15 Z531 15),(R Z5616 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1463 u84 84) u124 124),Z7537,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2708 113),Z4118⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6106,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u49 (R u1 Z1679 1) 49),Z3044,(R Z4606 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4974,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,Z6794,Z1177,Z1177⟩,Z2197,Z3505⟩,⟨⟨Z366,(R (R (R Z5153 u36 36) u56 56) u78 78),Z366,Z366⟩,⟨Z1357,Z7310,Z1357,Z1357⟩,(R u45 (R u15 Z2395 15) 45),Z3762⟩,⟨⟨Z567,(R Z5733 u106 106),Z567,Z567⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7611 u64 64) u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u126 Z2780 126),(R Z4170 u78 78)⟩,⟨⟨(R Z962 u51 51),Z6226,(R Z962 u51 51),(R Z962 u51 51)⟩,(R (R Z1789 u36 36) u51 51),(R u126 Z3195 126),Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4803 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z1004 20) 52),(R Z6399 u64 64),(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,Z1924,(R u126 Z3294 126)⟩,⟨⟨(R u1 Z206 1),(R Z5089 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1207 20),Z6948,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2243,Z3578⟩,⟨⟨(R u65 Z446 65),Z5459,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z7498,Z1394,Z1394⟩,(R u113 Z2508 113),Z3884⟩,⟨⟨Z611,Z5966,Z611,Z611⟩,(R u29 Z1566 29),(R Z2888 u116 116),Z4402⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z6482,Z1107,Z1107⟩,(R u103 Z2021 103),Z3327⟩,⟨⟨Z276,(R (R Z5111 u56 56) u78 78),Z276,Z276⟩,⟨(R Z1252 u84 84),Z7082,(R Z1252 u84 84),(R Z1252 u84 84)⟩,(R u45 Z2299 45),Z3635⟩,⟨⟨Z485,(R Z5546 u36 36),Z485,Z485⟩,⟨(R u20 Z1421 20),Z7518,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2557 113),Z4062⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z6050,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,Z1643,(R u60 Z3000 60),(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4900 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,(R Z6618 u104 104),Z1143,Z1143⟩,(R u109 Z2122 109),Z3417⟩,⟨⟨(R u103 Z330 103),(R Z5137 u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1333,Z7174,Z1333,Z1333⟩,(R u45 Z2330 45),Z3710⟩,⟨⟨Z546,Z5658,Z546,Z546⟩,⟨(R u29 Z1477 29),(R Z7542 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2720 113),(R Z4139 u78 78)⟩,⟨⟨Z883,Z6126,Z883,Z883⟩,(R u113 (R u65 Z1705 65) 113),(R Z3048 u124 124),(R Z4655 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4998 u56 56),Z141,Z141⟩,⟨Z1182,(R Z6805 u64 64),Z1182,Z1182⟩,Z2210,Z3527⟩,⟨⟨(R u16 Z370 16),(R (R Z5172 u78 78) u106 106),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1368,Z7315,Z1368,Z1368⟩,(R u109 Z2411 109),Z3774⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5770 u36 36) u56 56) u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1505 29),Z7636,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2815,(R (R Z4175 u56 56) u78 78)⟩,⟨⟨(R Z984 u84 84),Z6250,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u103 Z1809 103),(R u126 (R Z3205 u125 125) 126),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4809 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z1009 20) 52),(R Z6418 u104 104),(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,Z1940,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z232 65),(R Z5093 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1230,Z6952,Z1230,Z1230⟩,(R u60 Z2258 60),Z3593⟩,⟨⟨Z463,(R Z5474 u106 106),Z463,Z463⟩,⟨Z1407,Z7502,Z1407,Z1407⟩,(R u113 Z2513 113),(R Z3980 u78 78)⟩,⟨⟨(R Z616 u80 80),Z5986,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1580 93),Z2916,Z4426⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4863 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,Z6498,Z1116,Z1116⟩,(R (R u103 Z2025 103) u104 104),Z3339⟩,⟨⟨Z289,(R (R Z5117 u36 36) u78 78),Z289,Z289⟩,⟨(R u29 Z1261 29),Z7086,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2313 109),Z3642⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5577 u56 56),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z7522,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u113 Z2613 113),Z4078⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z6066,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,Z1654,(R u60 Z3006 60),Z4536⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4910 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,(R Z6651 u64 64),Z1147,Z1147⟩,Z2152,Z3451⟩,⟨⟨Z353,(R Z5142 u78 78),Z353,Z353⟩,⟨Z1345,(R Z7207 u104 104),Z1345,Z1345⟩,(R u45 Z2338 45),Z3719⟩,⟨⟨(R Z559 u79 79),Z5675,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1486 93),Z7550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2757 u50 50) u56 56),(R Z4148 u78 78)⟩,⟨⟨Z929,Z6158,Z929,Z929⟩,(R (R Z1736 u36 36) u50 50),(R u60 (R u52 Z3060 52) 60),Z4676⟩⟩,⟨⟨⟨Z172,Z5007,Z172,Z172⟩,⟨Z1190,Z6811,Z1190,Z1190⟩,Z2222,Z3536⟩,⟨⟨Z382,(R Z5178 u78 78),Z382,Z382⟩,⟨Z1377,Z7330,Z1377,Z1377⟩,Z2435,Z3840⟩,⟨⟨(R u16 Z583 16),(R Z5782 u36 36),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1528 93),(R Z7687 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u103 Z2821 103),Z4322⟩,⟨⟨(R u20 Z990 20),(R Z6291 u64 64),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1853,(R u126 (R Z3209 u125 125) 126),(R Z4747 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18690 ok18690)
