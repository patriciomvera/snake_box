import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 1071953477867782158) (lf 57349)) (node (lf 61026049810471) (lf 139646433230915) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1116991675311751214) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 1144052860461236348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9740205138888510980100) (lf 3539327) (lf 936831191771381782) (lf 9740205138888510980100)) (node (lf 31339772698647) (lf 1135007169977434128) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 900818886352961588) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 137999716089892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 1062946280223637542) (lf 1237015)) (node (lf 16980091061) (lf 1080962874132037672) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 8855392018564662329398) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 1130538762238869612) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 131948912074816) (lf 1044936275599753272) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 7527082324569524437036) (lf 13490495625) (lf 13490495625)) (node (lf 62129722662957) (lf 9371909869724328706120) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391789) (lf 8560027917512914272268) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3178857) (lf 738672804676943892) (lf 1335431)) (node (lf 105015105872015) (lf 6442778640) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309199059) (lf 95663954591790) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347121) (lf 1130538755527983112) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 909820592747806859) (lf 112161125400592) (lf 96768029818916) (lf 909820592747806859)) (node (lf 135802102669479) (lf 136352864206864) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 7822338320538517733428) (lf 6510321749) (lf 6510321749)) (node (lf 140754200477880) (lf 138001864065092) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1515657) (lf 95663954616366) (lf 140748629147686) (lf 1515657)) (node (lf 1613893) (lf 918844280247222312) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 918844280247222336) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 7674584199774221926408) (lf 3178761) (lf 3178761))) (node (node (lf 31338833158153) (lf 1144024264971190307) (lf 1153049061109858372) (lf 31338833158153)) (node (lf 1925323) (lf 9297978762848117375020) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 963882476886474828) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277113) (lf 1153022669072302092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 114361021104148) (lf 78582687194285503361908741)) (node (lf 12282405043) (lf 1144008871808172048) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 9298077843139431333934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 137998239694862) (lf 16577880275) (lf 16577880275))) (node (node (lf 25839664226315) (lf 139648916504592) (lf 882795692824231972) (lf 25839664226315)) (node (lf 35737953542185) (lf 117654187327504) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401323098192) (lf 136351522226228) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050138345532) (lf 138001058267192) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 1062957276011003972) (lf 1351843)) (node (lf 117111478853765) (lf 116554675683368) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 116554675683392) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 140749300629512) (lf 3277077) (lf 3277077))) (node (node (lf 15772016811) (lf 1135019267223158860) (lf 1108015258624950360) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 918828888426643500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007367613317292) (lf 8855401042256591503444) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227973) (lf 7231799294908138962958) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3309943) (lf 6789140491931134230550) (lf 11208302727)) (node (lf 64325524299797) (lf 918833285130780688) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650899) (lf 1144009971320225838) (lf 16577650899) (lf 16577650899)) (node (lf 69826975260727) (lf 137998776336406) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225023080250834952) (lf 16643547176) (lf 90167738826788) (lf 1225023080250834952)) (node (lf 1564851) (lf 918828887084204072) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 1135007169977516086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 138002668879952) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414894044026257412) (lf 136351656992822) (lf 127555160932456) (lf 88255274414894044026257412)) (node (lf 126458200129670) (lf 1144052852273938472) (lf 126458200129670) (lf 126458200129670)) (node (lf 1080992019110461640) (lf 1144046255204073536) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195173) (lf 74774576037896) (lf 3195173) (lf 3195173))) (node (node (lf 103915728511141) (lf 136353803845699) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712331) (lf 1080958476085887020) (lf 1712331) (lf 1712331)) (node (lf 132507192058031) (lf 1144031961552781398) (lf 132507192058031) (lf 132507192058031)) (node (lf 3293521) (lf 6789149494732342476814) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 828740402667782158) (lf 155655)) (node (lf 1360147563759878182) (lf 1144046257687216240) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 62127843385361) (lf 7527091332868290822190) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 1130485978969063432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9740205152083120300036) (lf 10939072528) (lf 140747555635222) (lf 9740205152083120300036)) (node (lf 65424633258007) (lf 116553870213136) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 98962489475124) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 1130504672680280102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838921751) (lf 95661806960675) (lf 7674674288259443916838) (lf 5838921751)) (node (lf 12819292335) (lf 100062001020968) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 963870382258569270) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 140754334629998) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 138546787123235) (lf 1153049060304551992) (lf 127005875364007)) (node (lf 128107132035269) (lf 8855247897879028072492) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429645) (lf 1144024264971386952) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408175) (lf 6789149493632830849036) (lf 3408175) (lf 3408175)))) (node (node (node (lf 729663413244969092) (lf 3309929) (lf 882795691481792532) (lf 729663413244969092)) (node (lf 8781505959783715651726) (lf 783720896249823248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309182611) (lf 1144009971319963694) (lf 16309182611) (lf 16309182611)) (node (lf 132506789224625) (lf 1130511268005314572) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217707533) (lf 117653515821072) (lf 96768030048292) (lf 42334217707533)) (node (lf 135802505322663) (lf 963882476215304208) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 9298077846437966217268) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 138004279984232) (lf 2056315) (lf 2056315))) (node (node (lf 1810621) (lf 1135002771931029550) (lf 140748629377062) (lf 1810621)) (node (lf 46734412128261) (lf 1080973869248479272) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 1080973869248479296) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 1153011673687425032) (lf 3326217) (lf 3326217))) (node (node (lf 10920724715757726105608) (lf 954875276826345539) (lf 1044949469739286608) (lf 10920724715757726105608)) (node (lf 44535388921869) (lf 954857684640202796) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 9371909871923351961676) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506491) (lf 1153051256375050252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 17181310996) (lf 11074117765)) (node (lf 16308953267) (lf 900815587817930768) (lf 16308953267) (lf 16308953267)) (node (lf 120960574963908) (lf 8855392014166615818286) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329415253) (lf 137999849668628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154239495) (lf 98966985670696) (lf 9076680879959936892964) (lf 3154239495)) (node (lf 16711622839) (lf 1144031961552699408) (lf 16711622839) (lf 16711622839)) (node (lf 193520556769360) (lf 9298239976024551850036) (lf 193520556769360) (lf 193520556769360)) (node (lf 1153060609606910140) (lf 1130517868833275972) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1062963873080770640) (lf 1351717)) (node (lf 954875284611965060) (lf 1144030862041055272) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13282128667113555558440) (lf 1144030862041055296) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211543) (lf 8707691939896383438856) (lf 3211543) (lf 3211543))) (node (node (lf 59926403964965) (lf 963886874261880899) (lf 9076861061328427384936) (lf 59926403964965)) (node (lf 130306155323589) (lf 9371864818334892130348) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 136353669709908) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457353) (lf 8781325797102559870990) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171591) (lf 3219847) (lf 8560027923010472411158) (lf 1171591)) (node (lf 93091568025198314593337364) (lf 1080962874132037648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1135043457217167406) (lf 135804653068439) (lf 135804653068439)) (node (lf 13798732086116386258998) (lf 1130538756467507222) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 5570224147) (lf 94562295316515) (lf 1044925281288912932) (lf 5570224147)) (node (lf 2056371) (lf 1135001672419213352) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 900819987475267638) (lf 1876131) (lf 1876131)) (node (lf 9445881521099197104318) (lf 138004547862616) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229436549) (lf 109955995164736) (lf 140753327489132) (lf 125906229436549)) (node (lf 44535120437257) (lf 7379481350381815316524) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 7822338331533634011208) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 1153049057083326472) (lf 3162407) (lf 3162407))) (node (node (lf 130304812916909) (lf 1144031964036055126) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730767) (lf 1117024660526858284) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 1135043459901522006) (lf 17114718443) (lf 17114718443)) (node (lf 3408215) (lf 8560036925811680657422) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 936826793724870670) (lf 548883)) (node (lf 97318524510351) (lf 1144052854756982908) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 8855256906177794457646) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 1130504670667014152) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1138699) (lf 95668450738192) (lf 7674593222366639472676) (lf 1138699)) (node (lf 11437512781245968695318) (lf 16643522576) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827027) (lf 1144013269854847028) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 1130531060959739942) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 918829986595848227) (lf 1153029267886997542) (lf 12282159239)) (node (lf 175926223011896) (lf 109955995140136) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241477) (lf 136351656443958) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 140754334695542) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981061849222) (lf 139648916504640) (lf 1153052358839484472) (lf 1035927981061849222)) (node (lf 1044949476249731208) (lf 819749694476828716) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110016824881924623630630956) (lf 1144050658216755272) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195187) (lf 882802293383659532) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 1062939679260966932) (lf 2483101701)) (node (lf 11879694508) (lf 900814488306286608) (lf 11879694508) (lf 11879694508)) (node (lf 46734814781461) (lf 1117002670428192814) (lf 46734814781461) (lf 46734814781461)) (node (lf 8892402629997261095088) (lf 1130533258238197772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11610988683) (lf 6442999824) (lf 7674674287159932289060) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 1135019264605519888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810645) (lf 1117009267900710964) (lf 1810645) (lf 1810645)) (node (lf 2089211) (lf 138005219508342) (lf 2089211) (lf 2089211))) (node (node (lf 2342934) (lf 900818892459933748) (lf 1044936280431722552) (lf 2342934)) (node (lf 97926090784102505085681668) (lf 954875276826345512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 954875276826345536) (lf 15638257831) (lf 15638257831)) (node (lf 3244303) (lf 1153012773199069192) (lf 3244303) (lf 3244303))) (node (node (lf 3020251147) (lf 112156629106723) (lf 1107999865461997648) (lf 3020251147)) (node (lf 59928820162573) (lf 136350985093164) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1144026463994642508) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408193) (lf 96766552866830) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3228021) (lf 140749836845076) (lf 1105927)) (node (lf 31339638579237) (lf 95663954444304) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 963865984212058158) (lf 1761367) (lf 1761367)) (node (lf 64328208916533) (lf 138002668584980) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 95667109314694) (lf 109955995164712) (lf 8707800041680603316260) (lf 95667109314694)) (node (lf 499755) (lf 139646433230864) (lf 499755) (lf 499755)) (node (lf 827459) (lf 9372080995515052818484) (lf 827459) (lf 827459)) (node (lf 2089087) (lf 1130534361507938372) (lf 2089087) (lf 2089087))) (node (node (lf 29139809902597) (lf 918834384642531382) (lf 140751448440912) (lf 29139809902597)) (node (lf 1761481) (lf 1135024762163740712) (lf 1761481) (lf 1761481)) (node (lf 132506789404873) (lf 1135024762163740736) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326231) (lf 882780299661443080) (lf 3326231) (lf 3326231))) (node (node (lf 11068532865973856059428) (lf 1135023665269669972) (lf 1153056760375722092) (lf 11068532865973856059428)) (node (lf 121509793800333) (lf 1117009267363840044) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 9298239993616737894484) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3342667) (lf 6789140487533087719438) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 3473789) (lf 792724803948953622) (lf 1122313)) (node (lf 846777897163571364) (lf 100059853537296) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106603593) (lf 7379517383576880857140) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775538359) (lf 1130504672546062372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 115460667523219) (lf 963864889196724268) (lf 9076870031144286797860) (lf 115460667523219)) (node (lf 4362575925) (lf 954858784151683112) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 9371846809433940754486) (lf 1990891) (lf 1990891)) (node (lf 141304358969585) (lf 17181925464) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1026919682161262724) (lf 116553870237760) (lf 882806687940509752) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 783720899605282860) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 9298077857433082495048) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 140746616111112) (lf 3309863) (lf 3309863))) (node (node (lf 130303739076749) (lf 131948912312387) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826959) (lf 9372080991117006307372) (lf 1826959) (lf 1826959)) (node (lf 140203773452463) (lf 1135039055815114848) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211609) (lf 9076545759876487626766) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1107963581578280974) (lf 1204357)) (node (lf 105015240155279) (lf 109955994943504) (lf 105015240155279) (lf 105015240155279)) (node (lf 131955422757064) (lf 900815587818078254) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347177) (lf 1130531058946473992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 10939269136) (lf 1153012775078117412) (lf 9597722763)) (node (lf 135802102669491) (lf 954873077803057168) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 8855337974269622157364) (lf 2056403) (lf 2056403)) (node (lf 141303956299961) (lf 1130538757541249062) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 963870385950048390) (lf 954858784151855150) (lf 8781587019075087368230) (lf 963870385950048390)) (node (lf 21475369016) (lf 131948912050216) (lf 21475369016) (lf 21475369016)) (node (lf 15369543845) (lf 9372026953419035902006) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 1153003977105915912) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241189) (lf 109957605818435) (lf 1153035866970128452) (lf 57727112241189)) (node (lf 12175328511995280900106) (lf 7896026213243641315372) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873101) (lf 8855392030659290234956) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424567) (lf 140749300662284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 96768163627028) (lf 4630618117)) (node (lf 16107577516) (lf 94564442800144) (lf 16107577516) (lf 16107577516)) (node (lf 64327403610181) (lf 7896125293534955274286) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1130517865209397262) (lf 1990771) (lf 1990771))) (node (node (lf 13758734477) (lf 16644333584) (lf 828752499174735908) (lf 13758734477)) (node (lf 1515577) (lf 1080980466318344208) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 8855401024664405458996) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 138001058037816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 303139) (lf 954862082686738484) (lf 140749837828152) (lf 303139)) (node (lf 117111747322053) (lf 136353132675112) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023655) (lf 136353132675136) (lf 2023655) (lf 2023655)) (node (lf 3457297) (lf 96766150770696) (lf 3457297) (lf 3457297))) (node (node (lf 11745468587) (lf 1080976071694614604) (lf 9076861048134287851600) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1117002670293975084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 1135043459230433356) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 1107963581577723918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543626759) (lf 3162487) (lf 1108015258624950292) (lf 1543626759)) (node (lf 64324987412501) (lf 1144009971319816208) (lf 64324987412501) (lf 64324987412501)) (node (lf 1540295949653041234) (lf 9371909855430677545006) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 13724904574675183108148) (lf 16845275156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361882121) (lf 6442999848) (lf 1153035864822644772) (lf 44531361882121)) (node (lf 1564861) (lf 138555109113872) (lf 1564861) (lf 1564861)) (node (lf 843843) (lf 963870381587300406) (lf 843843) (lf 843843)) (node (lf 141304358953199) (lf 138002668650576) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88253503491431971867082756) (lf 100062001020963) (lf 11812110424) (lf 88253503491431971867082756)) (node (lf 14430052487) (lf 139646433230888) (lf 14430052487) (lf 14430052487)) (node (lf 136904835899593) (lf 138546787385408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473695) (lf 8560226073697495678984) (lf 3473695) (lf 3473695))) (node (node (lf 97318390292645) (lf 117658683703382) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 8855401020266358947884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194347) (lf 9372081013107238862932) (lf 16175194347) (lf 16175194347)) (node (lf 3490125) (lf 8560027918612425900046) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 96767090524182) (lf 22541129293829)) (node (lf 103366442524836) (lf 963870381587218448) (lf 103366442524836) (lf 103366442524836)) (node (lf 1549287205854937160) (lf 819754094670823476) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905775440087) (lf 137999715860516) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1243039678052057092) (lf 94564442988588) (lf 882802295128490022) (lf 1243039678052057092)) (node (lf 8389107765) (lf 900818886352863272) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1117004869988352054) (lf 1876069) (lf 1876069)) (node (lf 141304291885296) (lf 1130538761970434152) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 56628540153895) (lf 10939531328) (lf 936849883469054008) (lf 56628540153895)) (node (lf 12101532535098593321028) (lf 9371729710346070769708) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68727060930667) (lf 9371900862525073948744) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195179) (lf 6789140486433576091660) (lf 3195179) (lf 3195179))) (node (node (lf 8707709976289488486540) (lf 138549404860512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 7822230230848925761582) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1144052852273938528) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 936845489046421518) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 140749300678670) (lf 90117)) (node (lf 61026049810447) (lf 136355548889155) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418129) (lf 9297969756748374245422) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171752) (lf 1130480481410842632) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79791760605864921497911300) (lf 10939293712) (lf 1153035863883120662) (lf 79791760605864921497911300)) (node (lf 65424767508519) (lf 1144014369366392848) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 918833285130879028) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 1130538757407031332) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3691175955) (lf 1144008874291871788) (lf 96768164266022) (lf 3691175955)) (node (lf 1548461) (lf 900819985864507432) (lf 1548461) (lf 1548461)) (node (lf 7852630117) (lf 1117009268034928694) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 140754334613612) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 16643522595) (lf 101162855104568) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 7822230229749414133804) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930637) (lf 1080973869248675912) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457325) (lf 8707601870102859120652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3211625) (lf 747687700647411732) (lf 1204363)) (node (lf 7010555477762724118670) (lf 131948911853584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 1080959575597252654) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 140754333794312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 112155286855696) (lf 1044931881579905060) (lf 1155085)) (node (lf 100617327796375) (lf 1135017065582231568) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 918833286473154612) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339384) (lf 138002669371472) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12349259912) (lf 1080959579020197934) (lf 1153049059096592422) (lf 12349259912)) (node (lf 46734412161093) (lf 954873077803057192) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 954873077803057216) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 738665111585325064) (lf 3211529) (lf 3211529))) (node (node (lf 57728185999397) (lf 1144024264971190339) (lf 9076861041537218084932) (lf 57728185999397)) (node (lf 1663115) (lf 9371765739143089799212) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 8855401037858544992332) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359035) (lf 8707908114877520871436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 11811880980) (lf 9463472261)) (node (lf 12148170899) (lf 810743593928343568) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 9371864819434403758126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 1130538755930636302) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 139646432993296) (lf 8560172045895129923620) (lf 1140973575)) (node (lf 1405154423445291048) (lf 1080981565829988368) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1585320401323098192) (lf 1135006070466150452) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 114852565098911132447113276) (lf 1130538758749208632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368227) (lf 136351522775092) (lf 140750643134532) (lf 1368227)) (node (lf 125908377247941) (lf 1080980466318344232) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040712) (lf 1080980466318344256) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293461) (lf 7231952413996934955016) (lf 3293461) (lf 3293461))) (node (node (lf 8633859947400709554314) (lf 1135019264605519939) (lf 140753326932056) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 8855355984270085161004) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1117010369559838804) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 7674521152677973508110) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3342711) (lf 7231862349700968775702) (lf 1122439)) (node (lf 64324987297813) (lf 954862082686615568) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 1117024660661076014) (lf 14430134423) (lf 14430134423)) (node (lf 69826975162455) (lf 1130531059885998102) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1204243) (lf 138549404860456) (lf 1107975676206186532) (lf 1204243)) (node (lf 1564843) (lf 954857684640038952) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1144014369366474806) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 1130538760359821392) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 1135007172595253302) (lf 140753059053672) (lf 99517413499013)) (node (lf 1646665) (lf 6641611587432091074604) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 138555109113920) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260709) (lf 140746615881736) (lf 3260709) (lf 3260709))) (node (node (lf 97318390243469) (lf 1135024762163740707) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827025) (lf 136350985355308) (lf 1827025) (lf 1827025)) (node (lf 17114734831) (lf 1117024663345430614) (lf 17114734831) (lf 17114734831)) (node (lf 3391829) (lf 7231871352502177021966) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286727) (lf 3440993) (lf 828740404546830350) (lf 286727)) (node (lf 1360147563759878158) (lf 1144046255204073539) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 62128917192721) (lf 7822239238048180518958) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 1130493675550572552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490004103) (lf 94568939094032) (lf 792724804888477732) (lf 13490004103)) (node (lf 65424633159703) (lf 117653516058640) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1080962874132135988) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363734) (lf 1130511269750145062) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10256777044238822162438) (lf 95668450885678) (lf 8560118003799113007142) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 1080963973643681832) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 8855401025763917086774) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 138005219033204) (lf 3285391) (lf 3285391))) (node (node (lf 127005338427527) (lf 138549404860480) (lf 1062950674914705464) (lf 127005338427527)) (node (lf 114912455598217) (lf 1116991675177533484) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429613) (lf 1117024662405906504) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440943) (lf 7231871351402665394188) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3342697) (lf 936838887815544852) (lf 1089541)) (node (lf 8781505959783715618958) (lf 810742494416699408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1089988771796639890) (lf 7527172397661583638574) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419117745) (lf 1130517865075179532) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 42334217674757) (lf 117658683621392) (lf 1107982276363206692) (lf 42334217674757)) (node (lf 135801968320663) (lf 112156629106704) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 9371864822732938641460) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 138004548419692) (lf 1024123) (lf 1024123))) (node (node (lf 14765490316) (lf 819754099167117364) (lf 882806693846089784) (lf 14765490316)) (node (lf 55530505150469) (lf 136352864206888) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040927463) (lf 136352864206912) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 792724803009429512) (lf 3195149) (lf 3195149))) (node (node (lf 10920940896786378440740) (lf 963882476215304227) (lf 1062963868517204048) (lf 10920940896786378440740)) (node (lf 59928551710789) (lf 963864884029161516) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 1080976068271931468) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 675618010907705358) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 882806686598234132) (lf 13221601413)) (node (lf 16308920467) (lf 918829986595848208) (lf 16308920467) (lf 16308920467)) (node (lf 14765695186) (lf 1117009267498057774) (lf 14765695186) (lf 14765695186)) (node (lf 68727329415221) (lf 16845766676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961448974183116652550) (lf 100066497314856) (lf 1153029267752779812) (lf 9961448974183116652550)) (node (lf 16711622837) (lf 131948912312336) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 9372026952319524274228) (lf 843877) (lf 843877)) (node (lf 1153060609606779068) (lf 138001863344196) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 29140078370853) (lf 100059853537315) (lf 1071971072335528016) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 117654187327528) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282160193960348811304) (lf 117654187327552) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227927) (lf 828737106011947016) (lf 3227927) (lf 3227927))) (node (node (lf 59926403964941) (lf 116554675683395) (lf 9076870070726705397868) (lf 59926403964941)) (node (lf 114912724033677) (lf 7896161321232462676012) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 1135023662652194900) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162443) (lf 9076473702282449567758) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 8781388851895389683734) (lf 11208417415)) (node (lf 101716973740197) (lf 136351521865744) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650839) (lf 1144050656471924782) (lf 16577650839) (lf 16577650839)) (node (lf 13798700558169410289718) (lf 140754333909014) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 94568939257900) (lf 9076843009546522525732) (lf 12013723795)) (node (lf 2056363) (lf 1144008871808172072) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 8855337975369133785142) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 138004682096728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810742502000967812) (lf 112155286831139) (lf 140753461706862) (lf 810742502000967812)) (node (lf 57730333745221) (lf 7527055302971760164908) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 918844281589432392) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 9076861008551869251592) (lf 3211559) (lf 3211559))) (node (node (lf 130304007577741) (lf 1144031961552699459) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958091) (lf 9298239971626505338924) (lf 1958091) (lf 1958091)) (node (lf 140203773485231) (lf 1144050659156279382) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424599) (lf 8707610878401625505806) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 8560226076996030562318) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 1144052852273938499) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948557) (lf 1116992774823395374) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363537) (lf 1130511267736879112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1006739467) (lf 98966985670672) (lf 747687704002871332) (lf 1006739467)) (node (lf 11437512781245968597014) (lf 138546787123216) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827019) (lf 7527172400960118521908) (lf 1827019) (lf 1827019)) (node (lf 9372063017957162926262) (lf 1130533259983028262) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429642887) (lf 918829992434565166) (lf 936839987864404006) (lf 14429642887)) (node (lf 175926223011896) (lf 112155286831144) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241445) (lf 1135007169977778230) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 792710509358055432) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 139646432993344) (lf 140749837336632) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7379517379178834346028) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 9372081006510169096264) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391797) (lf 936845488912203788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3260781) (lf 1071946878649925652) (lf 4630585349)) (node (lf 131953275027628) (lf 918828887084204048) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135158293) (lf 9298059828740921819182) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445818464107209818288) (lf 137998105477132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758472331) (lf 131952334995472) (lf 828752497295687716) (lf 13758472331)) (node (lf 9076626847213796245654) (lf 1144026463994478608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 9298113875234985246772) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 17181925552) (lf 2056435) (lf 2056435))) (node (node (lf 2342926) (lf 918833290969448500) (lf 1062950678941237304) (lf 2342926)) (node (lf 97926681079912863791333380) (lf 963882476215304232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 963882476215304256) (lf 16577847527) (lf 16577847527)) (node (lf 3260687) (lf 828759097586679816) (lf 3260687) (lf 3260687))) (node (node (lf 7181017131) (lf 112161125564492) (lf 140751447720016) (lf 7181017131)) (node (lf 59929625468997) (lf 1135001672419377196) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307497500845) (lf 1117024662674341964) (lf 130307497500845) (lf 130307497500845)) (node (lf 3440961) (lf 936826793187508238) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 107758045659156) (lf 1006706695)) (node (lf 64325255864371) (lf 1080959575597105168) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 8855401021365870575662) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936101522781798484) (lf 16845045780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9346855575561) (lf 116559171977256) (lf 8781587017975575740452) (lf 9346855575561)) (node (lf 1007677) (lf 136355548889104) (lf 1007677) (lf 1007677)) (node (lf 827427) (lf 900819985864589366) (lf 827427) (lf 827427)) (node (lf 210015244730486) (lf 138001863573572) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 29140078338053) (lf 954863182198366262) (lf 127555160834136) (lf 29140078338053)) (node (lf 1892553) (lf 131948912312360) (lf 1892553) (lf 1892553)) (node (lf 136904835915977) (lf 1144031961552699456) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 8560172030501967134728) (lf 3359007) (lf 3359007))) (node (node (lf 11068532857727317475340) (lf 1135023662652096579) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 9298113870836938735660) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541573166) (lf 9372026969911710318676) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3375437) (lf 7231862345302922264590) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541129293831) (lf 3506557) (lf 7674593214670058078230) (lf 22541129293831)) (node (lf 103366442524850) (lf 900819985864507408) (lf 103366442524850) (lf 103366442524850)) (node (lf 53332287348809) (lf 7527091336166825705524) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672231) (lf 1130511269615927332) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46732801122323) (lf 963864884029186092) (lf 1153052357497307172) (lf 46732801122323)) (node (lf 4362575917) (lf 95663954444328) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 7822338321638029361206) (lf 1925283) (lf 1925283)) (node (lf 141304224751857) (lf 1130533264412213352) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113556504708) (lf 117653516058659) (lf 8560172056890246201400) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 8855220876281263800364) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 9371864833728054919240) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 792711609138135052) (lf 3326247) (lf 3326247))) (node (node (lf 6936768500368374268044) (lf 16643784739) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1958031) (lf 810743594733699118) (lf 1958031) (lf 1958031)) (node (lf 16040911023) (lf 1144046255204073568) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 1153012773601722382) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 9076842997451894620174) (lf 1335429)) (node (lf 131404458762415) (lf 112155286634512) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 918829986595995694) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1130533257969762312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476770955) (lf 4496818192) (lf 828759099465728036) (lf 11476770955)) (node (lf 105015777091751) (lf 963880277192015888) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056395) (lf 1117002670830846004) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 140754334040102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237129) (lf 963865983540641827) (lf 936839989743452198) (lf 1237129)) (node (lf 565315) (lf 16643522600) (lf 565315) (lf 565315)) (node (lf 1062977070777794724) (lf 1135043457754038326) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3482023) (lf 6125057697579801018376) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174537) (lf 136352864206915) (lf 1044942872669519940) (lf 31338833174537)) (node (lf 1679563) (lf 819749696624312364) (lf 1679563) (lf 1679563)) (node (lf 132507057873069) (lf 1117009269511323724) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473719) (lf 7231952416195958210572) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 882796790993436692) (lf 2483200005)) (node (lf 1466419) (lf 1080958476085461008) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 918829987938271278) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 137998239465486) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828891447050372) (lf 16643547152) (lf 9076626836764408348708) (lf 918828891447050372)) (node (lf 35737953558581) (lf 136353669611536) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 9298122882434240004148) (lf 17114587351) (lf 17114587351)) (node (lf 68727329366077) (lf 1130531062167699512) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 98962489376803) (lf 936856486444400708) (lf 319523)) (node (lf 125907840344261) (lf 1135019264605519912) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1135019264605519936) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 1044931879700856840) (lf 3522833) (lf 3522833))) (node (node (lf 11611234443) (lf 1080976068271767619) (lf 140751447949392) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 9298059827641410191404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 1144050658485190732) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3547567) (lf 6051207674188580175886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3211639) (lf 17180819476) (lf 2617368583)) (node (lf 31339638464533) (lf 819754091852234768) (lf 31339638464533) (lf 31339638464533)) (node (lf 1540279456911474710) (lf 1080959575597514798) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 13724936101521842143284) (lf 17181925396) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1224988445433233416) (lf 131948911853603) (lf 1044925280483475492) (lf 1224988445433233416)) (node (lf 1548467) (lf 139654620758032) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 100062001102902) (lf 942187) (lf 942187)) (node (lf 141304358953151) (lf 1130531063778312272) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414894044227608610) (lf 100066497658934) (lf 135251742343256) (lf 88255274414894044227608610)) (node (lf 1892567) (lf 1135039055815114792) (lf 1892567) (lf 1892567)) (node (lf 136905372803273) (lf 139646433230912) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 936823497069035528) (lf 3490079) (lf 3490079))) (node (node (lf 97318390292621) (lf 117654187327555) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1117010366875484204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 1080981565830070358) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539277) (lf 9076536752677232869390) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40133315338245) (lf 3408255) (lf 140749300744214) (lf 40133315338245)) (node (lf 1499191) (lf 100062001020944) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977352) (lf 8855256909476329340980) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 136905775440055) (lf 1130531060825522212) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1243039680132456466) (lf 1080958476085461027) (lf 936845490657034278) (lf 1243039680132456466)) (node (lf 8389107757) (lf 918833285130780712) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 9298077847537477845046) (lf 7315726437) (lf 7315726437)) (node (lf 141304291852528) (lf 140754334580840) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 30239724199943) (lf 6442999872) (lf 8560226100085774745656) (lf 30239724199943)) (node (lf 12101460473106039078920) (lf 6715425585324827770924) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68726792478797) (lf 963880277863219272) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309867) (lf 7231862344203410636812) (lf 3309867) (lf 3309867))) (node (node (lf 8707709974640019669132) (lf 138546787385411) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 7896017207143898185774) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1135043461646352496) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 96766553423886) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7231952417295469838350) (lf 155653)) (node (lf 61026049777679) (lf 1135039058432458864) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 9371756733043346669614) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 1130481580922486792) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9740205152082650513412) (lf 112161125400643) (lf 140747555405846) (lf 9740205152082650513412)) (node (lf 65424767508503) (lf 109955995140112) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 954862082686713908) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 140754334023716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5838659603) (lf 810743593928343587) (lf 1107982276497424422) (lf 5838659603)) (node (lf 16980091053) (lf 918834384642424872) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 9298113876334496874550) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 138004682145902) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 16644333632) (lf 140749837107256) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 7896017206044386557996) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 136352864403528) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506477) (lf 9076536751577721241612) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3228009) (lf 96768029392916) (lf 1335435)) (node (lf 8781505959783715651750) (lf 16643325968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 136351119310894) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314385) (lf 137998104690700) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 24740152582149) (lf 116559171977232) (lf 1062946280089419812) (lf 24740152582149)) (node (lf 135801968418983) (lf 1144024264971190288) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 8855355988668131672116) (lf 8389402717) (lf 8389402717)) (node (lf 1153058410315186360) (lf 11812167768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1548429) (lf 136351120121902) (lf 9076861025044543668262) (lf 1548429)) (node (lf 46734143692805) (lf 963880277192015912) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986864231) (lf 963880277192015936) (lf 7986864231) (lf 7986864231)) (node (lf 3260681) (lf 8560027915313891016712) (lf 3260681) (lf 3260681))) (node (node (lf 57727112224777) (lf 954875276826345507) (lf 1153051260133146692) (lf 57727112224777)) (node (lf 1679437) (lf 900814488306450476) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1117010369022967884) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391803) (lf 1062926485658894348) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 130853695766548) (lf 11074084997)) (node (lf 16308936883) (lf 819750793317302288) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 7896161322331974303790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 140754333843470) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 94568939094056) (lf 8781532974780047196196) (lf 3154255887)) (node (lf 12416639157) (lf 136353803845648) (lf 12416639157) (lf 12416639157)) (node (lf 193520556802136) (lf 1144013269855109172) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304224653533) (lf 140754334187576) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1400995) (lf 136351521988660) (lf 114361021169744) (lf 1400995)) (node (lf 117111747289221) (lf 136353669611560) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040680) (lf 136353669611584) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 828737104132898824) (lf 3326229) (lf 3326229))) (node (node (lf 1417261) (lf 1144026466477916236) (lf 17180819544) (lf 1417261)) (node (lf 112713566560397) (lf 1117004869317263404) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 9371909876321398472788) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293509) (lf 675618015336906766) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 7674584207470803320854) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 963869282075574288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577716439) (lf 9298239972726016966702) (lf 16577716439) (lf 16577716439)) (node (lf 69826975162423) (lf 1130533258909286422) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1543675923) (lf 139648916504616) (lf 140748494929956) (lf 1543675923)) (node (lf 2056383) (lf 94564442800168) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 7822320307239519846454) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106302) (lf 140754334384208) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 1135007169977540662) (lf 129754184188012) (lf 125906229502117)) (node (lf 48933703852101) (lf 6715398563727063498796) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621465800) (lf 139654620758080) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309861) (lf 8707908112678497615880) (lf 3309861) (lf 3309861))) (node (node (lf 130304007577765) (lf 1135024764781297750) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958097) (lf 1135001672419639340) (lf 1958097) (lf 1958097)) (node (lf 140203907735727) (lf 9298239994716249522262) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424597) (lf 7674593210272011567118) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3473761) (lf 1153022669206519822) (lf 548871)) (node (lf 1360147563759845390) (lf 138555109113923) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12396716473473078755400) (lf 7896026214343152943150) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107185) (lf 1130494775062216712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13490004101) (lf 94562496643088) (lf 6789149506826970382372) (lf 13490004101)) (node (lf 11437233557518980268054) (lf 6442975248) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1810635) (lf 136351521964084) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 1130517866820010022) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159251) (lf 95662008434734) (lf 1153022670817132582) (lf 12282159251)) (node (lf 17114325167) (lf 136351656099880) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 9298122883533751631926) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 17180876916) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981531652258) (lf 138546787147840) (lf 9076861034940148318264) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 9297969755648862617644) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 9298239987019668127816) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457327) (lf 8707610877302113878028) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3178861) (lf 90165859352596) (lf 872488965)) (node (lf 8781505959233624260750) (lf 819749693805658128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 7822320302841473335342) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 137998105247756) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9887652990688889487364) (lf 117653516083216) (lf 140749300858916) (lf 9887652990688889487364)) (node (lf 7010591510958326464662) (lf 1080976068271767568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 954862083492184116) (lf 14832804045) (lf 14832804045)) (node (lf 1040507) (lf 138004682637422) (lf 1040507) (lf 1040507))) (node (node (lf 19193315342) (lf 98966985769012) (lf 936849889374634040) (lf 19193315342)) (node (lf 55531042021381) (lf 1135017065582231592) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577798375) (lf 1135017065582231616) (lf 16577798375) (lf 16577798375)) (node (lf 3162383) (lf 6789149491433807593480) (lf 3162383) (lf 3162383))) (node (node (lf 1400875) (lf 963882481382768716) (lf 1071971067906162768) (lf 1400875)) (node (lf 59928820162629) (lf 94564442964012) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 136353132838988) (lf 132507057627309) (lf 132507057627309)) (node (lf 3350935) (lf 738668406630416398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3178869) (lf 936849882931986452) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 954858784151683088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120960574963908) (lf 9298113871936450363438) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329300533) (lf 138001057775636) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745222795) (lf 10939269160) (lf 936838888352776228) (lf 11745222795)) (node (lf 136351858475188) (lf 16643784720) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 1135043457619820596) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 1130531062973005892) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 24741763391493) (lf 100066497396790) (lf 114361021399120) (lf 24741763391493)) (node (lf 1026937276696404100) (lf 1080981565829988392) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282160193960214593576) (lf 1080981565829988416) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277079) (lf 1153022668803866632) (lf 3277079) (lf 3277079))) (node (node (lf 59926403915789) (lf 1080980466318344259) (lf 1108015258625015916) (lf 59926403915789)) (node (lf 130306155323533) (lf 954857685445673004) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541573222) (lf 1144030862041153620) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3244363) (lf 6125057700878335901710) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 3391869) (lf 9076536757075279380502) (lf 1237127)) (node (lf 103916265447589) (lf 1135006070465789968) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 9372080992216517935150) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672243) (lf 1130494776941264932) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14161207443) (lf 918828887084204067) (lf 9076861023945032040484) (lf 14161207443)) (node (lf 1126004373065187498) (lf 900815587817930792) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 1117002670965063734) (lf 1990887) (lf 1990887)) (node (lf 141304359002361) (lf 16845275224) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1026919682631049378) (lf 112161125400640) (lf 17181311092) (lf 1026919682631049378)) (node (lf 48933166948361) (lf 7822203208151649861676) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 8855355999663247949896) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 1153051256106614792) (lf 3227943) (lf 3227943))) (node (node (lf 103915460010125) (lf 131948912312355) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663119) (lf 9372026947921477763116) (lf 1663119) (lf 1663119)) (node (lf 16040943791) (lf 9372081014206750490710) (lf 16040943791) (lf 16040943791)) (node (lf 3539287) (lf 8781397854696597929998) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 8781587005880947834894) (lf 1106053)) (node (lf 97318524477583) (lf 98959536488464) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 9297978763947629002798) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363505) (lf 1130517864806744072) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2885804043) (lf 100066497314832) (lf 8560036937906308562980) (lf 2885804043)) (node (lf 11437512780695877238806) (lf 139646432968720) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056415) (lf 7822320306140008218676) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 1130534359494672422) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429905047) (lf 918829986596020270) (lf 8560226090190170095654) (lf 14429905047)) (node (lf 175926223011896) (lf 116553870213160) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676933) (lf 1144014369366736950) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 792711608869699592) (lf 3416479) (lf 3416479))) (node (node (lf 31338833174565) (lf 954873077803057219) (lf 936856480538820676) (lf 31338833174565)) (node (lf 7181279307) (lf 7527091331768779194412) (lf 7181279307) (lf 7181279307)) (node (lf 110016824868412175078228012) (lf 7896161338824648720460) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359031) (lf 96766419206156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1107975676205760532) (lf 1409392645)) (node (lf 131953275027628) (lf 954857684640038928) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327672078421) (lf 9371846805035894243374) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445818464106941382832) (lf 1130494775464869902) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11610988677) (lf 131948912074768) (lf 8560118002699601379364) (lf 11610988677)) (node (lf 9076653869361651826838) (lf 963886874261880848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 9371900851529957670964) (lf 1810637) (lf 1810637)) (node (lf 2056427) (lf 1130511270958104632) (lf 2056427) (lf 2056427))) (node (node (lf 19193315342) (lf 918833285130903604) (lf 1071957878195994680) (lf 19193315342)) (node (lf 97926681115941660810297348) (lf 112156629106728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 112156629106752) (lf 1958119) (lf 1958119)) (node (lf 3375377) (lf 882802293115224072) (lf 3375377) (lf 3375377))) (node (node (lf 7181033515) (lf 112156629106755) (lf 1044949470544724048) (lf 7181033515)) (node (lf 59928551661581) (lf 1144008871808335916) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 9298239989218691383372) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473729) (lf 1071934784021889038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3309941) (lf 140751447654420) (lf 1543577607)) (node (lf 29140480991253) (lf 136351119163408) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 1117010367009701934) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781798452) (lf 138004279394324) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361898509) (lf 117658683621416) (lf 936838890231824420) (lf 44531361898509)) (node (lf 417835) (lf 1135039055815114768) (lf 417835) (lf 417835)) (node (lf 876647) (lf 918834384642506806) (lf 876647) (lf 876647)) (node (lf 210015244730478) (lf 1130538759554515012) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 55528894341157) (lf 963870381587218467) (lf 129754184122456) (lf 55528894341157)) (node (lf 1646727) (lf 16643784744) (lf 1646727) (lf 1646727)) (node (lf 136905372803301) (lf 131948912312384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408159) (lf 1153029265873731592) (lf 3408159) (lf 3408159))) (node (node (lf 11068532865973856059404) (lf 1144030862041055299) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132676) (lf 9371900847131911159852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541540398) (lf 1135043459767304276) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3391821) (lf 7674584203072756809742) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133315338247) (lf 3539325) (lf 936845489583292438) (lf 40133315338247)) (node (lf 101167217918116) (lf 918834384642424848) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332287332425) (lf 7822239241346715402292) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204444672215) (lf 936838890701586468) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46732801122309) (lf 94564442800163) (lf 140748495159332) (lf 46732801122309)) (node (lf 8389140541) (lf 1135002771930857512) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 918834385984782390) (lf 1990819) (lf 1990819)) (node (lf 1157564759124410608) (lf 1130534363923857512) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1368103) (lf 117658683621440) (lf 882806689819557944) (lf 1368103)) (node (lf 57729796874249) (lf 1116988376642601004) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 8855392028460266979400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457321) (lf 738667307118788620) (lf 3457321) (lf 3457321))) (node (node (lf 8707709976289488486564) (lf 16644333664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159822) (lf 7379508373079091216430) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718383) (lf 138555109113952) (lf 17114718383) (lf 17114718383)) (node (lf 3293529) (lf 828759097989333006) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 9076861011850404134926) (lf 1138823)) (node (lf 131403519221903) (lf 116553870016528) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 954858784151830574) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 1130534357481406472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624254603) (lf 109962102112272) (lf 882802294994272292) (lf 13624254603)) (node (lf 135802505339063) (lf 109957605818384) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967398977738) (lf 9298059832039456702516) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141303956185273) (lf 101166881923128) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1515671) (lf 95663954444323) (lf 9076734924254977064998) (lf 1515671)) (node (lf 614467) (lf 138546787123240) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1144050657008795702) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 792723703497785352) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999399) (lf 1135017068199903304) (lf 107759924871236) (lf 57728185999399)) (node (lf 15772262603) (lf 8855256905078282829868) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9298113888429124780108) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178809) (lf 828739303156154380) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 936839987327189012) (lf 4630683653)) (node (lf 3691421747) (lf 136350984929296) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 8855355985369596788782) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 1130531059349127182) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 138549404860432) (lf 1153022670682914852) (lf 1171471)) (node (lf 31339772813353) (lf 1135023662652096528) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089183) (lf 9371909858729212428340) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347516) (lf 1130533261190987832) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 352291) (lf 98966986031156) (lf 107763951403076) (lf 352291)) (node (lf 112713432342661) (lf 1144026463994478632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892519) (lf 1144026463994478656) (lf 1892519) (lf 1892519)) (node (lf 3178773) (lf 1062946278210371592) (lf 3178773) (lf 3178773))) (node (node (lf 15772000427) (lf 136353133387852) (lf 1153056758496673872) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 7822338316140471222316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 9372081008709192351820) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178821) (lf 6124994650483552600078) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 6125057705276382412822) (lf 2617434119)) (node (lf 64325255864357) (lf 98960341893136) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788950) (lf 136351119573038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 1130494776001740822) (lf 2023543) (lf 2023543))) (node (node (lf 1225023080250851340) (lf 131952334995496) (lf 1062939679261392932) (lf 1225023080250851340)) (node (lf 1548459) (lf 1144052852273938448) (lf 1548459) (lf 1548459)) (node (lf 876579) (lf 1080963973643763766) (lf 876579) (lf 876579)) (node (lf 141304358887615) (lf 1130533262801600592) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274378863047984037892) (lf 100062001127478) (lf 17181311064) (lf 88255274378863047984037892)) (node (lf 1761415) (lf 138555109113896) (lf 1761415) (lf 1761415)) (node (lf 9150666052579048063176) (lf 136355548889152) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522847) (lf 1153035862943596552) (lf 3522847) (lf 3522847))) (node (node (lf 95119232770189) (lf 1080981565829988387) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 9298122878036193493036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 136353803927638) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178833) (lf 1153011674090078222) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 1153022669743390742) (lf 40134926016521)) (node (lf 31339772796967) (lf 1080963973643681808) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346960968) (lf 9297978767246163886132) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136905775308983) (lf 1130533259848810532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10182981059645083369476) (lf 136350985904172) (lf 96768164036646) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 954862082686615592) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 9371864823832450269238) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634800) (lf 1130534364192292972) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 88858040197222780681601030) (lf 131948912050211) (lf 936849885348102200) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 810742495222071340) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478765) (lf 8855401035659521736776) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326251) (lf 7674584201973245181964) (lf 3326251) (lf 3326251))) (node (node (lf 8707709976289488437388) (lf 139646433230883) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388905489) (lf 810743596881182766) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 1144050660901109872) (lf 62129856946257) (lf 62129856946257)) (node (lf 3440987) (lf 1044931880103510030) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 7674674275065304383502) (lf 286725)) (node (lf 1360112928808026126) (lf 1135039055815114819) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53331750363153) (lf 819750793988456494) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792527921232) (lf 137997836255240) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9740205152083120300038) (lf 131952334995523) (lf 9076861016248450646038) (lf 9740205152083120300038)) (node (lf 65424633258023) (lf 112155286831120) (lf 65424633258023) (lf 65424633258023)) (node (lf 1558312547454173258) (lf 963869282075672628) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 140204310192311) (lf 138000521805862) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5838659591) (lf 810743601377476654) (lf 140749300875302) (lf 5838659591)) (node (lf 2072765) (lf 954863182198259752) (lf 2072765) (lf 2072765)) (node (lf 7315693605) (lf 9371900852629469298742) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1130538762373087342) (lf 3227907) (lf 3227907))) (node (node (lf 100617059360903) (lf 16643547200) (lf 8707908139066776682552) (lf 100617059360903)) (node (lf 15638012041) (lf 810742497369554988) (lf 15638012041) (lf 15638012041)) (node (lf 62129722466349) (lf 1135017065582428232) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 1153011673955860492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3260777) (lf 828752495148040212) (lf 1335443)) (node (lf 8781442908838841073806) (lf 138546786926608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1135002771931004974) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 138000521592844) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 42332338626565) (lf 116553870237712) (lf 1071953479344177188) (lf 42332338626565)) (node (lf 105015642742935) (lf 954875276826345488) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 1117004869854134324) (lf 6241820749) (lf 6241820749)) (node (lf 140754200363192) (lf 16845766744) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1810573) (lf 1135002774548742190) (lf 1153051258119880742) (lf 1810573)) (node (lf 55531042086981) (lf 109957605818408) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 109957605818432) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 8707601867903835865096) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999369) (lf 954875282128011340) (lf 140750642643012) (lf 57728185999369)) (node (lf 59928820162635) (lf 918828887084367916) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823917) (lf 9298122895628379537484) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473723) (lf 9076861010750892507148) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 11812110356) (lf 13221568645)) (node (lf 12282388627) (lf 95661806960656) (lf 12282388627) (lf 12282388627)) (node (lf 120960574963908) (lf 954858784957300782) (lf 120960574963908) (lf 120960574963908)) (node (lf 1126035163082014898) (lf 137999715434516) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3154239499) (lf 95668450738216) (lf 882795694703280164) (lf 3154239499)) (node (lf 136901614297269) (lf 1135024762163740688) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556802128) (lf 1117024661063729204) (lf 193520556802128) (lf 193520556802128)) (node (lf 1153060609606910172) (lf 936856482887630916) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1044949474571255888) (lf 1466531)) (node (lf 1026937276964864197) (lf 1135023662652096552) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 108807456308923179341512744) (lf 1135023662652096576) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162391) (lf 8560117987306438590472) (lf 3162391) (lf 3162391))) (node (node (lf 24741897609229) (lf 1144026463994478659) (lf 140753998102616) (lf 24741897609229)) (node (lf 121510062301381) (lf 9298077842039919706156) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 1080980466318442580) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342661) (lf 8559964868217642598414) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 738672808166719510) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 98962489376784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038103) (lf 9372026949020989390894) (lf 14967038103) (lf 14967038103)) (node (lf 69826975031351) (lf 1130534358420930582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3422740499) (lf 819749701120606252) (lf 8707908128071660404772) (lf 3422740499)) (node (lf 1466539) (lf 136350984929320) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 7896107283534492270646) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 138004279394392) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692565637) (lf 1144014371850010678) (lf 1108015262517346412) (lf 125905692565637)) (node (lf 57729796874309) (lf 783720897457799212) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 1144052852273938496) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326245) (lf 1044909888126124040) (lf 3326245) (lf 3326245))) (node (node (lf 103915728511117) (lf 1135024762163740739) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712271) (lf 1144008871808598060) (lf 1712271) (lf 1712271)) (node (lf 16175194287) (lf 9372026971011221946454) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 747675609374965774) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 7674728318260832927758) (lf 286739)) (node (lf 97318524510375) (lf 139654620758083) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226405969936) (lf 819750796135940142) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363561) (lf 138000521560072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 109960357789828) (lf 95660598910992) (lf 7231871364596804927524) (lf 109960357789828)) (node (lf 11437512781245968695334) (lf 131948912050192) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2056413) (lf 1135006070465888308) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968232630) (lf 137999850078246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429642899) (lf 900815587817930787) (lf 7674728331454972461094) (lf 14429642899)) (node (lf 139650796011694) (lf 1135007169977434152) (lf 139650796011694) (lf 139650796011694)) (node (lf 15906709733) (lf 1080963973644025910) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 17181925492) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583015338118) (lf 139646432968739) (lf 1153051259327840312) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 9371756731943835041836) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016824881924623630630988) (lf 9372026963314640552008) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506479) (lf 828759097855115276) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1044925280483049492) (lf 1409359877)) (node (lf 132503030849709) (lf 94562295316496) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327403610195) (lf 900815589428756526) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445818464107210014896) (lf 1130531059214909452) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 81000834017446539126980612) (lf 10939531280) (lf 7231952429390097743908) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 136353132675088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 8855392017465150701620) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 16845766772) (lf 2072827) (lf 2072827))) (node (node (lf 19193315342) (lf 98960543318068) (lf 101166881636408) (lf 19193315342)) (node (lf 97926681115943860034904130) (lf 1144024264971190312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908967) (lf 1144024264971190336) (lf 1908967) (lf 1908967)) (node (lf 3211535) (lf 8560036922513145774088) (lf 3211535) (lf 3211535))) (node (node (lf 3154485291) (lf 963882476215304259) (lf 114356994637904) (lf 3154485291)) (node (lf 44535388872717) (lf 1080958476085624876) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1135019264605683788) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375425) (lf 747675606019375118) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882795696314450053) (lf 3195253) (lf 101160975794196) (lf 882795696314450053)) (node (lf 1482805) (lf 963865983540641808) (lf 1482805) (lf 1482805)) (node (lf 14765695172) (lf 9371900848231422787630) (lf 14765695172) (lf 14765695172)) (node (lf 68727329169461) (lf 138001863180308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 109962102112296) (lf 8560226089090658467876) (lf 11745222791)) (node (lf 499763) (lf 138546787385360) (lf 499763) (lf 499763)) (node (lf 942181) (lf 1144050656874577972) (lf 942181) (lf 942181)) (node (lf 1139548160517701820) (lf 1130533261996294212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 55528357437477) (lf 918834390481076278) (lf 1107999869354557520) (lf 55528357437477)) (node (lf 1026937276964839556) (lf 136353803845672) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136905372803303) (lf 136353803845696) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293463) (lf 7674728314962298044424) (lf 3293463) (lf 3293463))) (node (node (lf 11068316684945203691532) (lf 136353669611587) (lf 140753326997612) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 8855392013067104190508) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 1117024663211212884) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3293515) (lf 792723703900438542) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1153011674626949142) (lf 1368199)) (node (lf 846777897163571364) (lf 1144013269854748688) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332287348821) (lf 819754092523339828) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775538391) (lf 138000521789476) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161436819) (lf 954857684640227372) (lf 1153051257985663012) (lf 14161436819)) (node (lf 1548349) (lf 918829986595848232) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 9298059833138968330294) (lf 1892515) (lf 1892515)) (node (lf 141304359002353) (lf 138005219033176) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1026915284114751620) (lf 112155286855744) (lf 7674728341350577111096) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1117004871196311624) (lf 7449960491) (lf 7449960491)) (node (lf 3260711) (lf 1153052355618258952) (lf 3260711) (lf 3260711))) (node (node (lf 130304812884133) (lf 131952334995552) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958111) (lf 1135043457082949676) (lf 1958111) (lf 1958111)) (node (lf 17114718439) (lf 136355548889184) (lf 17114718439) (lf 17114718439)) (node (lf 3178841) (lf 747675611254013966) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1071934784022446094) (lf 1138821)) (node (lf 131403519221927) (lf 100059182333968) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579145) (lf 9371765740242601426990) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 137997836812296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5033287691) (lf 100060054863888) (lf 9076545771971115532324) (lf 5033287691)) (node (lf 101717107957927) (lf 918844280247222288) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 900818887963639860) (lf 1728715) (lf 1728715)) (node (lf 141303956300009) (lf 137999850307622) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118209782145171) (lf 954858784151683107) (lf 8707800042780114944038) (lf 118209782145171)) (node (lf 21475369020) (lf 6442975272) (lf 21475369020) (lf 21475369020)) (node (lf 15906676901) (lf 9298239977124063477814) (lf 15906676901) (lf 15906676901)) (node (lf 3424517) (lf 96766150213640) (lf 3424517) (lf 3424517))) (node (node (lf 22542605918217) (lf 963880277192015939) (lf 8560226106682844512324) (lf 22542605918217)) (node (lf 5167996939) (lf 7822239236948668891180) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 954875277631717452) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 96766419435532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 140748494503956) (lf 2483134469)) (node (lf 16107577518) (lf 963864884028997648) (lf 16107577518) (lf 16107577518)) (node (lf 51133264076821) (lf 7822338317239982850094) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818463007429755056) (lf 1130511268139532302) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758472325) (lf 16643285008) (lf 8707691955289546227748) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 116554675683344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 963869282746941492) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 1130517868027969592) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 954862087988478004) (lf 101166881865784) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 1080976068271767592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1080976068271767616) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 936845488643768328) (lf 3408145) (lf 3408145))) (node (node (lf 90068884478223274941366282) (lf 1080976068271767587) (lf 1153049061915164752) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 900814489917128748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 9372026965513663807564) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506497) (lf 78073110364174) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3342709) (lf 17180590100) (lf 2617319431)) (node (lf 64324987412517) (lf 1135002771930857488) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 9298122879135705120814) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936101522781667380) (lf 138004547862548) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 44531361898505) (lf 10939531304) (lf 9076734923155465437220) (lf 44531361898505)) (node (lf 1414197357230571562) (lf 1144046255204073488) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 942183) (lf 954863182198341686) (lf 942183) (lf 942183)) (node (lf 1720444884832141422) (lf 140754334285892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528357404677) (lf 963870386754863158) (lf 130853695766616) (lf 55528357404677)) (node (lf 15503909065) (lf 138546787385384) (lf 15503909065) (lf 15503909065)) (node (lf 132506789388489) (lf 16643784768) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440927) (lf 936823495189987336) (lf 3440927) (lf 3440927))) (node (node (lf 11068532865973856010252) (lf 117654187327523) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8117504253868195217548) (lf 963864884700430380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 1144050659022061652) (lf 140203907735787) (lf 140203907735787)) (node (lf 3457357) (lf 738668410120208398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134925950983) (lf 3359103) (lf 96767090294806) (lf 40134925950983)) (node (lf 103366241173668) (lf 954863182198259728) (lf 103366241173668) (lf 103366241173668)) (node (lf 1549291054346977364) (lf 7896026217641687826484) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140204444672183) (lf 1130517866685792292) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243022085866012676) (lf 94568939520044) (lf 828759099599945766) (lf 1243022085866012676)) (node (lf 4094074925) (lf 819754091852234792) (lf 4094074925) (lf 4094074925)) (node (lf 1089999768121016482) (lf 8855355989767643299894) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 141304291885304) (lf 138004279492712) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 30239724216359) (lf 117653516083264) (lf 1153029269094957112) (lf 30239724216359)) (node (lf 57730333745161) (lf 9297942734051098345516) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1117009269242888264) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 6125057699778824273932) (lf 3162411) (lf 3162411))) (node (node (lf 8707655931444491223180) (lf 16643784771) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 7527082325669036064814) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 139654620758112) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342681) (lf 882802293517877262) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 9076870019049658892302) (lf 1204359)) (node (lf 96218744414351) (lf 117653515862032) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 963865983540789294) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347153) (lf 137997837041672) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476787339) (lf 109955995164688) (lf 936845490522816548) (lf 11476787339)) (node (lf 101717107859607) (lf 1080973869248479248) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 9371846808334429126708) (lf 1810525) (lf 1810525)) (node (lf 140754200477928) (lf 138001058758712) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12416376969) (lf 95668451147822) (lf 1153035864956862502) (lf 12416376969)) (node (lf 680003) (lf 139646432968744) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9372080996614564446262) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 6789140484234552836104) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241161) (lf 1135017065582231619) (lf 140750642413636) (lf 57727112241161)) (node (lf 13758980235) (lf 1116992774689177644) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 9371900864724097204300) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211577) (lf 828739305035202572) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 101166881374228) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 1135001672419213328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1117004869451481134) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 1130533258372415502) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973579) (lf 138546787147792) (lf 7674728330355460833316) (lf 1140973579)) (node (lf 35737953558569) (lf 1144030862041055248) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555800657) (lf 1080962874132398132) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675216444) (lf 1130534360702631992) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 417827) (lf 98962489499700) (lf 1044942877501489220) (lf 417827)) (node (lf 125908377215173) (lf 963886874261880872) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 963886874261880896) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 96766151000072) (lf 3195157) (lf 3195157))) (node (node (lf 11745452171) (lf 136353132675139) (lf 127551134302296) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 7896125292435443646508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 963886874932985940) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195205) (lf 792716007318929422) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 3277175) (lf 792723704437309462) (lf 9597689991)) (node (lf 64325255864341) (lf 900818886352863248) (lf 64325255864341) (lf 64325255864341)) (node (lf 1540295949585891350) (lf 1135002771931267118) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 69826975260759) (lf 138000521674774) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023080250851336) (lf 131948912074792) (lf 1071946878650351652) (lf 1225023080250851336)) (node (lf 2056381) (lf 900814488306286632) (lf 2056381) (lf 2056381)) (node (lf 942147) (lf 136351656181814) (lf 942147) (lf 942147)) (node (lf 141304358756543) (lf 1130534362313244752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414891845003001860) (lf 1080963977066709046) (lf 1062977067220303976) (lf 88255274414891845003001860)) (node (lf 1892487) (lf 139654620758056) (lf 1892487) (lf 1892487)) (node (lf 1117024664621465828) (lf 1135039055815114816) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 1044909887320686600) (lf 3178789) (lf 3178789))) (node (node (lf 130303739125925) (lf 1080981565829988419) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 9371909854331165917228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 1135024762163822678) (lf 16175194343) (lf 16175194343)) (node (lf 3244369) (lf 792724803412082702) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 1153029266813255702) (lf 9740061023700435124228)) (node (lf 31339772796951) (lf 136351656099856) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 9371765743541136310324) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 1130534359360454692) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1243039680132456452) (lf 1135001675037114412) (lf 1044931881714122790) (lf 1243039680132456452)) (node (lf 1548469) (lf 98962489376808) (lf 1548469) (lf 1548469)) (node (lf 7047258181) (lf 954863183003811894) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 138004547928172) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952419553314) (lf 131952334995520) (lf 1153035866164822072) (lf 88859811120685952419553314)) (node (lf 15638012101) (lf 7379508371979579588652) (lf 15638012101) (lf 15638012101)) (node (lf 62129722662989) (lf 1117010368754532424) (lf 62129722662989) (lf 62129722662989)) (node (lf 3375405) (lf 738667310608580620) (lf 3375405) (lf 3375405))) (node (node (lf 1433647) (lf 139648916504672) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855247898978539700270) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 9372081028500401651824) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473755) (lf 1062946278613024782) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p41105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45141b0843b072238ec84f85130012093c181816c8013002400083e305853ec63b380d924a51d9e29e814300a2063c3b38fb100a6014493282a307ce14f408a8361082a0df471b9257060608e27dac14303211d9e29e814300a21d9c0c74e3b8a1a0034000843b04b60cd491882c28ecf14f40288ff706c20e0c20a83e507c23ec41f3925b05460aac190807300ea028c029807100a20034000810d1f72400427f87670a42152480b8fb5104610ec38287bf06691d9e3b38fb71c763f5c7ff9256a003083c0a18e3d0142495c014804f1fff078411c4fb78a4a003400084ff0a92208c38287bf066a10ec21c8fb69f73406c80c901f24b23ee27fbcfb106a2045492f46eb8d621baa7d8c53d078e01cc03a805300a20f9c7d88ff706fa0d8408a8b029f63014c03a80730a7a01447d8900106c13ec61a88fb09fd720fc3d043c781b20f1c13d805500ae014c0288feb20ea41cc7e192329fd709ec02a805700a649947de47018282013401443cf84b60f3a1f1c0fd0e7e1e7a1e7c00b0002147c280926a878f3ffc13d80d900e601d402b805300a20f3c91983c7221e3f94068811d002e008c81e910922260464228846b06a23fc41a685110d462caa1e3c27b246649241f38fe31c6a0f8c1f0837d04f6047493a83610a7214bc1e3849d01da04621e3c3c70c5649ca1e7d26f1ffe09ec06c805700a601447f590fb1fca3a3410c821107da0fc4930805701b2014c9378fff1fd63f9403a807303fe443c81e811d2212444c87d821d22320fc41f68e8d08a211ac2318351223a12747f883cf222e1c0488a8511096a0d1a1e7c515079e0d1a90ac515079e0d3a7f8c42d242a097c88d4feb83fe01cc03a805700a6014491683e71fc60df41f083e507c63fb493a83610a7214bc7f88fe90e023fac1e48623083149d61be8e35023a11ac231849d078e18ac31492738d4a2caa938c4ad093949be13d9264a42b002400092148e7f21a439f483790ce20da42ac70f10a949b61f083e308c612721e3c3c7083149ae2a4815f24d31d8441148158a3201341a547018a4a003400584fb0bf615ac2a488210e02205441b84e10cc2173a931c8050f89484e31482369fff484c13d80d900aa015c0288fff24c648cc839526381b201d402b805300a248cc7f29113207a0344011811908a2486a7ffc27b24263ffa7dec3e71f793ffe7ff9262a4a312dc24e521b887600240009250a42b03f490a84788ec321a43b04fff80e601d402b805300a248cc1f383e51fce3ebc7f6843b1ffe3fa431483832435499e2288478a4c7015c0298051249348cc916c3e71fbd484e13d80d900aa015c0298051245a496c7e183e724923ef23b3c51f09fe002c00092130a9202a4415815d0e271c4c3b3525ba45a496c93180d900e601d402b805300a2002400092651fca40f4889821d087644647ff91150a5e0d842289250a4cb0144924526381b2015c029805106a249247f28e8d043208441f883ed24c3046407580ed05da04a424e525ba45a496c92fc07300ea015c029805107ce0f949248faf1fce3fb421d8fff1fd218a490dc52f06c2114490d83a5083149760508028a4b748b4051807300ea015c029805107c20f9c1f283e306a20e0c08c80eb01da4934247812924ae3ebc7f38fe91fda496621d8ffea4af084c10782eca45b0364916925380ae014492490faa45b495c7d85219a45a0cd27ffc00d0002494a7d8c07500ae014c02883e71fbe3fec7d8853d08760d84228921b074a0ed420c8fff2432186c7fe525780e601d40299001801a00041f383e507063fec7d88ffd200210ec929c4ff0a3e494a92ac4ff24a7152443b8334a4a311e43f888690e7e03e23f9c83f0fe5493e12f8cb0a43313fc006800124320cd2926c49d243f0b7c0954753a43e1d4a7e1cfc3042a41ca925c5350a7a0892924c143244949061f39240a47b48f43a952478b8608a2922c12b091e0bb238fc7530e3e490e40384c69f7f0f9c7df524187ca08a291fc143032548f643c8806a47706e41145239895a112291bd221098d48d635884bd0bea1ba2919c1430a7a064a918c7bf10d21e7a909c51f242548be27f85050c0d113e258844ea45b03f43e1922b907e1d02418c85d1061485690a873ea4531abc366522790d21efa912c53d0321488e418885d0f811f9e43c87e68f0321bc3c05221a3ce202290fc87910d51fae37786f11ac51c6638c87eaa43b1f144028764a43700340008331243311e490bc7bf242b21a43f851d789c2475c3de46e58d621b92909c00d000213fc199854910ef1efc4348822909315c42dc4845908a18122b3c1b9044915962b284e30acd211643b887910891c6e38d8848a423476c435520f856e4836173822ca41705140a382eca41306e40fc52078ed2219c3de52058d5e0c142da86cea4071c6c39c80dca40347dc18947778e021ddc0db4bbb85ea0bcc5dd51ff8f621e4e4378792908f211c30351fd8b0a07528fdc24123f306e417e82eca3ef479c3d851f585fa08dc0fc51f390ce1da28f8c0a301b947be44087b986261c7638e87b8a3db1c0440a84e08f1b212c3c6478790f21e1a8f5c41f089547a630286c1108f211c8f3c86f10d9479618b91e3826647863d791df90f21d4a8eec87f0eb720443ad51db90f221da8ecc82123af219c40a51d5862e474e43b88790f5d) (ReplayFast.packedGroup 6 0x15c866852f010e1c8c3938869100a1efc3b892b7259a0a04141906521ae11ac96052cd8276060c965c5292552435a95bc057010e1c8c43487bf256d4b262359064a58f042c072902aa58b1a7486c52c3887a40aa334c669255d39d61d085748cd34334297866920ca4b0c85f837f1ce94b0e01992bb0112410682087be9ceb04541b0466984f6433402a80870e461ca443487ad0f7e1fdc43192b72586435c22a847908f6128473a90d50c7619ac33485251f6d4b0e297867d25830d8486a837f217e4afe019929aa56f433495b92bda17e4aee18d803325730cd421d902aa56f0dfc55052b58a4a1742959c5310c4e157a958c5310e854abe2988fb4a0eb41d404352ad8ad6434a955c2c9169d4aa634b90d8a54f085c1e352a586ee433294fc0850e521eb44158548a507148c1409283207a4a7a951c1e703b60bb2950c4f10bed4a7e27d8548a53b00bc815529b8636142494cc4390669406e1c0901aa52f01bc94ac38125214a4e20f846ca523011c047528f88760cd2946c03301094a2e1459282a51320a40429287900a1c9a15ac53900c60d82159c2b305c20ad2942c04324a53ffe09c8ffea50704ec93f473190ba1cc2940c13b033606048398084a4ff148c02e8182a4fb04ec07282810306042c3a6c76f04f320fc3a6427584f20b6c13a527b8d5a1b4c93cd1dd026148960379224a4ef12f42f186e2a46b0c3491a527585ea0bc41798b8ca4e719dc00545c1828201240b545bd8b8213942de526f8d5612ac0548fc90b1a0754935c8710f07212c3c15265835e082a930c51902e5497e2b885f6a4b7138c27285f6a4b346b48d485fb2355057609c8037039a057292ac09901a1494e04c80baa4931ac435786f68d27482c176864304991a3e34784ed0d2548c60a1922d8a76064a3d5c2d70f761eaa43ec29110fa1e664328798a3d3139c214834f23b312c4225514b8842191a8a3c869109d06ee0a281bb005144761418182a237008427b421b8436446636e85f6a22f087411b51158ec6214e41f8852a21f09041765109828614dc27b5075830641ce8f98720a08321a4391503da3e620823f0c8050fc1407e760825b1cb11f9643287e4a037011c1a6501989ee1acc320849ca02f14ac2af501585ae1ebc43c87a290db04e490e81608e2b21b438a88090989404e17a86bca0230c6c199500f8272057235ec6ab0d79401e35582f90d79400618d84ff06ce0cca7ffc25b0a0200ec0af4ff789fe0dac2a44ff185861e763b488670f393fb60dc809f01a13fa620080dc9fcf12042624fe3895a0ce41eb4fcb8d6212ec34386e69f930bec2c686c09f8f0bd42528fc5898e120618b83c1901e20443db43bb877612041e04fc3894211d42604fc18d5e12bc3674fbf8956160c8f4445d88ba1c643ab46cd89661b327dec3a10d6a12f42f486e905c615d2365c6af0d951c16391870380261c1438143c3813a0f0c05d4fb98d6219b437384910c8d3ede26386d51f63476c4034faf861a1baa7d5c511068d38ee289856099cb14040ae474382860a7c0c8470f85921a92005c30b0dc9002600480d900aa015c0298051001641d48398fc30e17050c29e818e879f1c3c3a1400b8012015402b80531f7a002c004805500a60f9c1f28fc8801701440a1853d0016063a03ac62907061592005c3cf042a0024039807500aa014c932870b1f8a0a841648fcb1f562cac292838306fa3f1c7e0843b00151c2e00483e180e2048a1e7c00900aa014c7df43c7828614c40c7421f813e087c06841ef8cd6133c2a4400b801a000492a400983de0f1c06c807300ea015c029870b07c23f94889811d221240f474680a300a233941f683f300164454297836106fe443c71d843b212200240a08513049e05c40b68017003207640f081e501a204642ba821909ee03ae12482ec80170fcc88c8e8d00a20f3c92c9091221e05040268519001603443808219042203ac7d882ec80170fcc88c9259221e0f3c8488519009a05041f6809f1f5e002c1a98815069a3ece25683da9f5f1464026814103ca05cc1278faf0011002e88c8e8d222e15d40054ce5a2260474884903d08a204541a88ff119ca3ebe21e911a87c307bc029805707ce3f9c08e8faf00e601d402883e107ca3fb47d98fe924b23f8c1be8361165614e43514fb3870638e6297836087c307bc029805707ce3f9c7d7870b00e601d4228846724363f8c1f092748ecf0904157470b83de036402b80531fbe0f9c87d422185ea0c5a0f7d26503de1d9c29e8143078e0364039807500a21c2c0c78053053e401c8088fb31c7214f4028811506c20a8c0a1821724ae4054110837f201e38ec21d8fd50012144c0f0824f02d90886029807120260e441108fd50a3201347d8c1e102dd1c2e29e814300a20f8e10a818e801713dc31c800a854f1d843cf400b8a3e0034005856b0bf613ec27091d90a9508861e78fb283df1d9c29e8143078e0364039807500a63fe4110913b24ca0a7c15582a70546453c8968ea300a20454086904106c20fcc1f8837f22961bac8a38525079e427c28c804d0e02027c17683e31f6217e4318854b03de209c0b9870b049e1e841614fb18df245421f1c301060a05ca110c53d028601440c780d900a61d9c7fc8ea30a7a050c1e3807300ea01c410f82211f620a7c151912d05da0c8402881152082)) (q (ReplayFast.packedGroup 6 0x20ba7f8d291217d20ee95490ce8f8b0e6c24e47a38a1210fc32c476f83360a0c7f880888ed3032c396c8670e5918e642e883a854701cc1b192d1219d0a7693e902a853321e43d182d6801f15ac335885b10c621a43d688170ea21384007810a80e7433c039805100de01b40318069212241947908fd502760a8c14c869b219a435c86a828b0a52115431d866b10be218c41f87ad0ede1c943a8818502160014062808085330a8c0348fd500c63c84036906500de42442978051219a427c96e90bf25ee0d6414c90d70516115494c831b09f21d1c815429986360a6430e90d10a0a4aec3e287bf10d220143b58839103a18e214cce770abe139c90d869101a60a6414e8f7d254608e2151c06f2122018c790806d20ca0144858876925960a8a3b4d0912162066c832909f0546149c8698611219a1da485f803325c202123b4c52f25850a8e0cd82810276060c1518768a5df039421d803d01f94bb621e8478a5ab1eb43a846098a1e15c430485baa55f0c04137521b8a2242fc96a90d480e7433c0398f210242046c297838706c2114483290cd2162023c9578047217e40ac90d92c8a49f433485f902b087642c486a8275089e493a957c27b05024aba94ed02b2162435413a929ca5bf050c91252db811218ec33592e30ee54b6633e82b2a55f4abc84852cfa0564b26072843b021611e43a887ad0fed4ae61738222a53b097c64d52198a620e3496d4747807a10ec072833502161ef4334c8670e8d01ce86786690a5e01cc27c90d50a06142486890bf06fe486484f522382860aac912511d850a19aa269c4d3099639d61408182906b012c96c47ef83fe1742151c8670e421c9a039c073258a20d473b90b10336424484f81430a624bcc1e381911efa1fbc151812524ad21661cd83f48fdf20d4858909f0336424495390d300e64bcc7be8e7521ae149429881430322433413d906508aa435431d866b10b6216443488670f7e1fbc88e4e75878e084c2988143032239dc1528e752546187411c52198c3a158241ad09f106a015c02992ef2121022609d8088906b4a7404287290f5a1fdc39188690f7e433488e90d48e830a0c14092c921ad0cce3df843b10d201e63f8847c80e74bb403980790e823df406992f3213e3f54848813b033642c429792dd217e433418d921904f620d486b8529244607fc10e818521a61dac95c88690abe1efc30e8333076a4342911c31b046e187486883b50666488c96f483582764b3c95d90d10f8a0ed440288350ee24b7c0ff821d030a149c86952df846e08c42fc8611038a434c933c56b0b251d06976807900e64b7c848819b2162427c3a09266a5730c6c28790d521a218ec94d91d78ad6475a933d0cd2122435c29492dd217e0c6c09d921904f6499c0ff81850ed621a495c521986360b34127811d219a40ac83280e508764862933d267046d1d0697692dd217e0c6c29792df2122427c0cd90b100f201cc73b92cf21a2433495d87c50f86201441f881d0ee221043a092fb1faa18e411c90d508724bf4166824f023a40ac9789064a5fb0a6414e92a28c7304ec2fc861121a6149c102856b0c7206142e7827b0da21a3297dd0cd25ba42fc09d925503fe08748698527030a09ec166824f023a40ac83280e5087603f297cc0e502154bc607280fca5bf4bb403c8e77028614c40c781910612427c953820f21a64b7485f90cd25f24b7c15192f0a5bf435c29292dea5e34bc417652dfa0ca435c22a827b25be1f1440288610cd618ec86a52f98a62050c0c7820f032239dc15492f183ce499c11c52eda5da015c02992f121214bde9338564a5db4a7497652f5a5d6427a1e8c51100960dfc1a5834d07a200a4211849ca5e7034c978d09f25df4bac7ea52ed810a4b7485f831b0e4621a486692b98f7e4ae2975c215078d4b9e02b8084a5b30f4c1a552cd80aa02121e2c3d1078a1272961c51125994ade230849ca0eb12e424e4727a53a0212334d0cf0cd21c9c95b92e725b24342393c4d309964adc97590d70e4e42449618057050641d2393d2e721a21c9c29884f90ac20dfc85f850921a94bae95492b6a5d319b427b52e78a06435295bc52f25ce13e495b42a9854a0aa417652e7a1a21414959d2dd217d19a686792b30cd14b961bf8560a5b34b6496152d580aa4b5296cc50f0336424484f81430a62063c30e82150ac23f5402990cd06fe4b62971c7ad10c54b4e434881709c14b3e287852d256d4ace95992d3259d215642a87c4a5af219c42c52d3a19a14bc0a1818f213e08547ea805325ae42fc1bf851125a54b8639188690f7e4b7e94d90d4a5a714bc93385609ceb14bc73b869b2162066c848909f028606440c792a70cfa19c410783610ab239d427b52b3a19a4b7485f80332566424402b92d321a94ace866852f25654b76297837f25b714442b152b38286063c84f82151faa014c959851125b342fc96bd0d525ab00cc969d29b20820202959d2b321b14b462b29267213d4b3e848819b25874b1485852ad8006032a94cc55f24cf189c86c463989ce18e42af84e10c224ab288ec52f223a0dfc85f831b00664a6288ec3612586499a044c5292239021e043800101114b361bf855ca5830a840c852bd863600cc19a52b78abe1c9e30c90d88cd3433c86686692122015c39390b1010e4b1439188690f7e2cac1bf92bc8e4f) (q (ReplayFast.packedGroup 6 0x1ab436946bf8d561afa360c6ab0d811b5635686d483df0dac0f7475d8f761d7239dc7bb0e751ea640887a88fb3204440747ad90221f62384c7ad0e111c463d687108e531eb4394477d900a1df2386c8050e191fd640287f48e9f20143a747d790961f5a3e4c84b0f911dd642587748e73212c39c404190ca01023d3c86f0f4d1de643787788fab21bc3ea47cb90f21f2a3cac8790f291ff641f885e8f4b21743d247df90ba1f7a11fc869047d1c5e43487168e5721a4395479190ce1e4237fc8670dfd138640f84e08ff7207427047f9903613823e8c81909c1121e40184868f9f1ff424347cd8ffe121a3e5c7f9090d1ea640084868f4f1fec24343998fa20e623d2c7cd07311e463e583988efb1f3c1cc42d78f520b5a3bdc7a705ad1de63d282d6847f1e4411f41b78ef606da38bc779036d1c263be81b680831c5c02040138e12004a383c70700251bfe37f80128e1b1c3400947118e22004a832c14124c1141e359914a82bb141c0ae502b8d6249da366c6af0d993ffe0d18ffe8e8701ac3a14e3b8a6238ea10fc067043d191e3598646838705140e146e38d621b8a373c6b10dcd1ba635886e8831f050c0c7418d828606320b9c14102e505c60a0817082db05040b6416f828205ba2bac6b50ae91b2635786c88d8f1abc363424d828e09320b5c14102d51b3e35786ce9fef12f4867484f8a72213a7f8c06b25613f5603392ea9f970c2c7e54f2180de48ca73bc4b324090f8e1e5834a853b1cb43de419386d63c82039c193023601ca0c1c52302761c9c0c1407383260a74832807300b23f5429e909f03fb01840a183e283ef07dc16e81fc905712341fa407380e643320f4c061011d01ce039829d0326018486a81e906c60dac7f847f78bce18c214ed0d5053911f694d921708f91efe2fd85428ee7121c16b92a510011d3602e813b25f21d3493f429da0ca424402e80730a4642c40f4819d06c6433414e87bf032507a68669065032601cc85881e9212204ec291819d050249fc3b987ad0fee20ac7fb8549217e13e41c0901b085a11e43dfc45108aa0ad486b41e98326018c0a1853d213e48940c78217042a07a41b084b907ea125c236867d253907a684f81430326489413d90cd20ca0e0485f902b00e613fc0a1853d0326018c0c7821721a6147c1079225219a39dc15481e90a861efc41141e980e617e42fd90d103d208e2815d0d708aa4b3a3dfc8690f7e40ac0f7c03d03dd20d628a8834a3f70c248fd52a590221ea273ac19d1ce94a3e068823124aa08dc04f862103f548b61cd83daa43340f42a350d58242064a7bec4bb1f5d3c8601e8ff710ee07ba3a8c10b0cd64b8c3a84827833a0224393d03d0a91064e0398f210326069c85892a72056064c7908073034e42c40cf909100de1f8c86b90cd2532419422a83770286489413d92f90e4e1d4214bc1ff019506460a18191031e0a5c92b47e3828648620c9cf2100e64a940c947a188822024155c86f0fc507be18d84ff251d064e1558451213e3c8403987a100a2015c02a8053212241947ea81430a7a11ac10a90d7032609ec0f787ad0e52021c00492551ef91e868668f210556114481592ad0e521c9e3d687f725da4352155c2ab023a41943d090911e42015439347a1a19a4aac155cf210556424402b872780e6148c96142aba056048c29e806d0286427c790872700a63f5410a819304f601cc15590d70a4242c49608827107e1e84161825f21a91c9e790872705561ca43d6807321ae148441592ba855701cc0918f21213e0aac916821521a63f5428f805325874b0c39352c583d608e2961c7290f5a20ac960c0732577152427e90d483df14840f752b7887e0cd618d8334a56704ec0c14e758276148c73a522d842e0aae0358143055648b20f7c82b10c607ba94cc14325314aae0a192250542435c22a92aaa55b00bc04252a9819a00a2953c057254e050c84852a780ae0154848906525330a7c91252198a764b02867c5f51f5d0a8e820808480e7433c03992c50545436623292b687e30fc424e484f80da11ac1b0483ba55a01fa40bc5250e8b15ac3a0c5d109c220e4434881680e7433c297807306c642c43a2909102764864031836108a21d0486690d909f2144428790bf21aa434418d84391076435c31d92990a5219ac42d8869102e1efc42784e1066e15ec32952998056023a86cd0cf0a5e01cc1b190d9213e189c2b0527d80ba49f2927c4ad089520ee41d90cf253214449275299a19e14bc03983630ac54a5e2e884db0cd548663a2909121623c8402b819b243201b4832929721ae14a4866845505394a5e86792a9253148667908745212242c4867852f00e60d8c1b084510e82435490c90d708d6048a90cc19b00ae14a496d4745a162433c297807306c6050c037836124324a9c0c8867d21ae435431d902b04be4a5c81590d5219a42fc3d18857022a1eb4832874525dd20f642f883f10794a9e867806f25664a9c84f52b39e424aec959827b25bd4ace86b90d30a4a435431d90cf00e601bc297836306c2114433588630f5a1d44959846320ca015496352b3a19e14bc039836300de0d84866836d217e12e495990cf00de4bd295dd0cf2552486686792992432493a94ccf2125324332959c3f5091a0e6c2258faaa533433c039836d2565003e292800ea437097c3b7482f90d2) (ReplayFast.packedGroup 6 0x426c82f902503de1f0c91592ef04be42a20bec8770a9502460908090818303c401440918182018440c836300e602440be905d21b61f74816831b09fe14f428f85ff007a046c2a1818f20ce20840ff805901ca20dc2e880bf09ba1bfa0bec091023601cc06a80c100c220641b183810a7a4b7c0c7827b041e05f473d9069205e3e04861805925921d3c85d417d8182018429e92df031e083c0ff8073107e20641b1874b09fe05f402c906b2042147c2ff909282fb09ec030883f06c601cc7bf84ff04f6018441f836300e619a4266851f0bfe150c411922703de05f4723874e8cd313fc878906d206a147c2ff83330cd2150a7bfc4ff06363dfc83590d320653dfe29084ff0bfe150c4118821244e20dc96b81ef0ba2408426d8f7b88aa19aa109c8230a850246060902901220164871809100b240a40608061107e20641b18073023641b4834906b0a760e0496f874b0a3e084c0c740918182018440c836300e63dec82e90db0fba13fc29e851f0bfe150c046818f1046208481681ff244e1cb401e900110ca032c7bf809121d53dee08d88191ef641a41c090c306c63f327bdc11b20523dea109c2a504253dee06080610a7a4b7c0c7874b10320e0441f836300e63dec15284cd0a3e084a266d06b21ae40ca109c30903fe13fc2ff84cd0a86103c41183ad244e07bc10990311c8e40dc95190ce9ef70304030883f21e2147c7bd50298182018441f881906c601cc831902900b2046c834906b0a421d2c2ff84ff0a86208c91381ef2041418e030836320ba436c3ee853d031e07fc86e90e4a053046c06092df0cba018429e818f06120ac412381ff04f6050c40c808d00520244065873304f240a4834902f21764be2814c65d0a423dee40c808d0182018441f814306c601cc29e92df0e96063c27f81ff06120ac412380290122032c397872d244e20840f785430bfe40ca109c17d04251f76850883f21bd1d2e06080610a7a20641c08073213a39cc41f92df031e431413d81ff041e147c2ff821301aa3dec08d9063205201643a590c90e9f0494154474b88aa4be43a5874f0c72218494b4213841e084c8578e73023643a486382a8899b147c3ee87df106e20942e884cd0a85431e81482ff218e113c21e825f14c543a683190af21920ac422a8241143e29941608a8aa1b70e1c86d50e3a1c6488c83350dd8bfe147c27f854310462084913883710ca17447bf856b21ba07ac867c621047119a620084ff10462084913866920020cbc002846f0215424e0f7908f90ee150a830c3ad20013dde7bb840ea0bb0e0486040c190320e1c06050278c22405a198c43b0661408e1cd83d49fa30c2c1764f7589f618042a140c18182425440c8381211e424c811803d03de10ec3e1922b0236417407280f8818320641c080c11fb23f5c7e98f7502423f427bac523033a064c7d64e7580ba39d2060c121018105f60f7817c818320641c080c11eea433c1b1811b204e41a47e6d02f087600f40728fcd253643a2813c81901820e048678f7502360674830902721af039401e81ef08763f363e1922b01f10cce19981ee9eeb430c0ce90ae818304840604ce58636039421d86ff0f7a0cc2060c05b10320e041b180c121b642cc86b82810236419a0bec8651ee9030640c805b02760e041b1811b23d23f3485a90c320d20c6c140902f01ca00f421d920502fa134c0608ce5066948163b580bf0e0547a602d8fcd218640bc21d844f14393f3629191e9104247cc2918fcd1cea418c0c99020a3fb041437f50d7a1ae43028f4c54909fa13fc8634fcda16a148c7e6514ba42e0cba875c3a5075a02ec0f590dca1af13fc0c1429d81960a7419840ab81561c0a86ac4fd0a91219601c8864a1a3142419a50bba1b6115487550aba14211548555097808e14441a54fdb8086023a7e6d0af204e42d40c990b29aff08b417382ac90332064021886f80c6023a425c84b21352066858811b00e621bc6bf90bf10313e161cd83d69ef3018441f4f778fbe1f0240cc073216221bc08d8063056a207c09082b3103201647bb90c121b6438c8498fcd21653dde02c90971fb603547bd8f791f0a3f347bb5097a1d6425414590d09fb73f6c85790272176423418d84ff0516434a7edcfdb211e408c84b831b09fe0a14869c4550e8d3f6e1408a72903341a4830906320da417427f805b10313f3627f881890df018c71c886f21820d9c86d4d7f9fae3eec03182b5103e3f6c7e6828b08aa339c6bf82c90565434622a8ce68a9b112c1a4454b8a9a132c2a544d182760a0473a819d03061dac2688702a19f42cc86d819d212543366bf810919d942fe0318e38a163018c948509f873e0282848c27900253f26184920e9f7f0ebc8084ce58dfe1ef243cc87710cd21be1b88365218521a68ef813090cf13fc2a34865875e400242fc5150695217632384f69097428c0ce908a907f085c29b818e904f48ac009481f8a7a0d8240ec0572501206e3558fbe9033148c413476f80ae1dba408c19d2505203e17d926e900b00648f4480385f647f2400c0572435134e02e84d28437185410d47ff827233923ddc6ab1f911b0e35586c282b704e40ad4161827205820acc13902b1057e09c815e865f0c6c197433186360cc219bc31b066d061609d818482fb04ec0be4181827606020bfc13b02fd1b5e35686d68da7)))) (q (q (ReplayFast.packedGroup 6 0x35c0574769a2ce0a5e3b4829723451da62888278852f01d47b5836d238109b68b381ed239200ac00a80751ed609b4892819721da01348d1829720b11cce08e9086852f01d47b5829701b2034c8dc833187ce407214bc0751ed6015c04087230e42489c3968297203a0f9c8dc83af0662470214bc0751ed6015c0498205019509b603a8f6b1faa0f1c80e81ff00a6024c06980810ed21c820f6c02b00ea3dac0d290ed009a01248d190591f4e13fc03a8f6b06de42ec80e805301a602be0408723244e4adc8e6407780ea3dac78081ed1f4e02bc03b90ed052e47240cf81a7224a46341369166852f01dc876851322ce09e68e0836300ea3dac1b991b90a5e409203bc0751ed601dc03e83631f4e3c040d28197034247248929167231a050c2988fd51fe24074843809300de4b7c0c8818f1c7209ec16e81ff08a212e4065873304f2042c23680e3092e4972057c0751ed600b47809093203a014c06980810e461c84395872d015e47240cf81a7034a44948c6916721da09b6037853d03220784136816a815f01d47b580d30126014c05790ed032e44940378297078d02be29780751ed600b4289816f038a02bc1d290c323460ebc8dc83830ac218a48b350c386fe0d2a849c0751ed600b485d91c92126459c8dc8fd501b2449402b819b010246343919227239a430c862c69d23a1430e96e91a32536470285dc06900ea3dac0cf912522ce0854385509380ea3dac78091671faa44940cb819b21da4634289817102de07840ec826b05da086490941ed80ea3dac78081ed21da06940cb81a1239244948b3918d0a62424c0f390b180de0642849c0751ed607b48769167034a4724848c23920eb189c8e8506d8c5208e20f6c0751ed641d48c681ed224a067c836507580ea3dac0d3906da2ce472414dc1e320b907b6780916703da078c0b785c109c61394135819124ae00740c681c305360bb20f6c26d03d941ae1d78b20a0d3017414092b2a0cf090418482b0a0c71224236505f821e03c282ec51302dd40de20f9074a06b12b491650338f8e1c4c0af503188760cd203ac07522cd07b60f6816a904f14441f144d18a1a403c90e8334899b14c42898fb5031e05c48fd816e83fb14640b8407583fa407482c84d1224a0184266836320623eec04791a3008a010c8768fa70272024c8e0836b23924b7c40f8075022a0b24843918d00b2096c4135031a372470426684d1224a01841b8836523923f4c8d15029871e409631485609f77011c1c5808e9eef14640b744cd89a244947bc91cb00c241642668fa70086023c1c08387070a468c8e091c92372147c2ff84ff21251336268912525be09ec030905903fa40740498035099a0e1440f808f08a2011c0228115234643b4843831b0272016407290910215133626891251ef2472c82c81fd203a46e406a84cd07020e1c8d191c1239207bc1d785ff1eed1336030881f0972046c266846c9f5b078c0b744d1823613448e491c11f764164031852f070e3f4c1b0808f234612e4022843b08da43b420f8b23024206548c644d19f5a148c8e08fbb03fa407402d9059204a43b40229029231a064c8d1851902de078c7d38093006a046c84380e509a140a60fe901d20b23eec81290ed008a148c8e0805b0276473421e84fd032615248d188230a32451c0b7817103c6093c7d38659012600d426f870301ca047c84350258a46016c01d8501204a1ffc0e29029104247cc0c0902f83fe08c2814c5470bf208e2812c5230ebe1d848f988230302151c0ff90218bf208da7ecc04502d53eee1b191c11f7647241b590b123453eee8e0836303fa407402d813b20b23f648d18063011e011402190ed1f4e473413180931f76209e01e831b01ca209c9774fd980c63f4a7e6c4b910b13e0630a91d0843b018c7e641fd9f0208747ec91c9033a449429e81fc9fb30e1c10e805f011e01148768121231a068c0ca91c91faa449240cd22b0ec5087602f91c120b220648e48fd3234600f410e804521da1434090918d04b6057c3b1922b25de3eea10ec05f011e0d8c10e4fd3808e0e3404748199032470482c81932346017c94a421d80be08748e48fcd870e023a10ec21d1033147429181fd2249087610e8fcd103246e27e6c05f1fa50876021805f011e08741c091a290cf0854068421da04a43b402f8043011e0d8c8108fd9237208744338fcd224a14740fe502580be010c047836320423f648dc809903c602ec0b784e3067607f48d18867224940867ec80990086017c810808f21da078c05d816f067612d4811502183463e027ecc05f1faf010c7e9c385011d3f3601f85010a8e208c91387612022403c1d281c525093eee08d9086843b459c02f85ff2396087492a48678a463f347dd88669f9b208c91391c103de416240ccfa710323eee2fc85ff2396445c8b34fad833a3e06090918c9eff148c0cf81808f2f1e5c14843df80ae067c95643d987b212341ef4331807a0cc243ccac5159a11bc55d481990f22192214c4290c8603c23eec63b253619ac3fe87c28e9f201c2624091812220641c08fd3070e3f647eb811b1f5a435c7dd409181220e1c40c429d81260ebc14e474b898a1e9c4044507848209ba048c1210121083e12485068123024485088190702024410790a28cd3070427b420f8236083a26ec491099b125c1fa420fa13a) (q (ReplayFast.packedGroup 6 0x41661608312a063172436a502189260f6a80ec51506993fc63d488729fd7480435f4fe98cba04041594fbf86263e9e8fb86c09f031cac1db4f6b82ea0a3a780c7990ead38ee29b818c919f476c36a4867848e108c0784845832e43fa41dc35b09ed209e0bb828e903b019c014481b8b921eb240cc40310351e6e3c6879a8fd316ac91447e590e61f6426047ad908a1b523bdc6d323ba04ca3b8c6671bc51db617381f488831f9422047698cce1b4a399c23d05311cae3d688728e4b040432e82b08e43144c0b644cb81520f7e06281331fd20a9e39c8758852f01140b7426d870e42fa0acc27904ba0a9a004c03f04f2487494d400380060fcc00440ed883a1dca056c52300ae3dfc959823d04161e343bd407f887e434203ac2990efe0752004d05900ea3dac14b918d001244940cd802f203a014c13684cb01da46e406b807f0e461c843b091f30302459c0ff83df046a0714056815921d90f7e7c08002815b01d47b59059005e00248928297231a066c80e805301ae01fc391872b038a078c7d38093015903b613684cb20b201d47b58297231a0024892819b005e407402983df22ce03b4042881d0e4607fc3958761046a07140ac872521d91cc63d7831682b3096c0ac40ed87be09b427c800306c603b48e4852b0ac11c960f18fa70126034c056426d84da46e41f2800287bf000c30b916684db416403a8f6b052e46340049125033600bc80e80530006035c03f9287105209b42fc91670c22472429183750a8d09b603a8f6b04da0a5c8c68009224a01d47b5819b20b200bc80e805301ae01fc39183df2392000c2959227238240c48d185d38a224b921efc0751ed641640178009224a0a5c8c6819b203a014c06b807f250e20a429183750a910a5e03a8f6b20b20024892901d00a60a5c8e4819f0a46459c8e0837707be1c8494391f310523dfc0ff87252042151a26ac5190ba50a5e004912500ea3dac26a90ed032e00bc80e8053052e1da40424297a2ce0a5c00186110e46489c8e080751ed600bc39984f90a221cc2399c0030a5615841bf91cd2536468a26ac0030a26459c30884d48e6340c48d144d5a18a405a071c7e908b1021e0258348801300248b340778a3201341a7402d80620212004c003042e14dc037818e8007000c26a80e31f4e01dc03a8f6b005a0024043402d89aa01d47b580e31f4e00b403b80848007000c8e491cb250e20a426a851f00ee152400191c90e4b13f48e645d3809a0d32076c07501da3daa26ac0751ed6000c07691c881c7000c8e480751ed6038c076c3772381038e8b380751ed6038c029901d0132015c892805110cd038e00191c901c643b428084d52396147c03b8075253e3daa071c4d500ee01d47b580e3203a014c04285d322cd038e024814100d2026401480e320b2135403b80751ed63c041f383ed22ce078c92984b507aa0f1c83280ed049e421c02a808501ee48ac39245d380924a1c41485d28e5b08147bf44d580ea13547b545d586fa0f8a2e9d1cb0006472428f807703c605bc27c854889ab00bc82c40038006459a1f1c04b07c50fc628890c2878f0fb41f8427984ba0f1a0f6c5d309aa175207ec50d2021000e03b800303da03f413c85110a5e41d42b043c78a16057a13cd1b91f4e01d47b591a307b20da483541eda38201d47b581ed04f2468c288852f07a109e603a8f6b00063e9c01683c700ee0a8c03a8f6b00063e9c016929b239903f607e90ed04f20d8c03a8f6b00063e9c01683c700ee03640418723244e1cb41bf91a28e5b14347df40fd8a5e144c07e91b90c52158407e8279870646e207ec279234601d47b580031f4e01dc1fb80fc84f309e428980031f4e01dc03a8f6b0a5e0f448dc80d90e610f4631483890ac109e6289827886630e742ba429b8a5e15820f3c241056103f61ec80d9075e286a001c0751ed6000c0158031053643b2001c0030c520f1c03b91cb00ea3dac07e91250a4e0cc4390808506c614bc1f38561203a144c10290ed03ce0602198d1cb0a4e000c1e3807723e60604102833081fb03f48c680030c520f1c03b80751ed60f4404287251fd60e0c96f8e3b04f643b4161825d23990f4629883631c76158487684f925be473413d825d02be0a9e15382c2878f01d47b5805700a644947ea901c83db09e41b681ec81fb4164001862904721ccc0f190ed038a01d47b5802f238201dc07291cd0a1610f4131900f103203f20f3c0751ed600c43b89287010a0d8c8e0836d2346012c4134003a37201dc03a8f6b03ce0f448928fd5203a014c06b8ff12382021c3918721244e1cb403783c703fe032c00191cd2536468c398c37f14310f4603b91cb00ea3dac02b852707a2407406b820503021db43b88731250e20ea1e8d1cb0a4e01d47b5918d00ee02647f883d100d20dfc83643d1a31a233c04c80751ed63c040348e3909720fb41e8906da34600cc06881ff10393fc603a8f6b04db0dcc8e041e79e0242440f3826d224a14c4858426d80ea3dac8dc826d2122078c8768031038a01dc02b808500ea3dac01887230ec2403c28591cc84db01d47b5836904f207b628891a28323149c02b80d7040a020c057d073030101de8e580751ed63c0403b8015005607b48e4876904da3e9c0258049234643b482c8197034214348929167231a14c47ea8191203a079c029906d2372) (ReplayFast.packedGroup 6 0x4db29bcc303017207e29bbc2c918f248d45fe8aff046e05dc7909106a6df17ac198536d86064d6a9b5cc89057240ac33b8c790cea32dc9b0c31126b31ebc8ef93648ad333146fb8df90ad24dac24f8d5b05ea4d642bb9360a6b337e42b4936b1ab64dbc9ac8be726da4dd617a87bb26e721d49b8c71d062d4d666ad855b05ea0c5c5ac87af0f2a4d443518d150cba0afc9ac536f9ab637e46f982f5062e1ec48f390d726db12d46d8536b859637da9b4c783239515a62b48df6a6cf0ae418c4fad80923eb29b2c1090261211e2c18403108e435a9b1c49707a94d7e17e935b817204aa86bc58321ad15a66fc8d5b05ea15a4165935b0aee4d7c9b0c6c110ea1c745ac931b26a234529afc4ab095236c49aa8dcca6bb01b4014535b9ab60b2c5ac855b13fe1a8c32e93511a2a4c6c15f87af0f621e548f3935917ce1eec6d8841705fe4ce413a82431eee4d6c08d8390a6b709d40958123008a02cc967535993fe4ce411d82e105ce0914147817502ee318499e822f0bb608929abc33b0a354d5619c844e8ad337e437c82cb0ad24d4e17f827525a204aa9a8c241267127f617381fa8ad3356c1b186a70aa615645ac86a10cba0bd450089fd13fe0c5c3d78795267208ec122824109ee345434a82bf051e11448c2817908f615a49a6918f23261fc46e68503269f1924969534d883e47629a5c14903a519ee338867b09ed4d2605481d4a68f0fdc9a2c07101c14d0e3c387ae8bb317642ef84f6a6830bfc095533f89720fd299ec2fd045e05942f0c1b903e9176e2ed85e109ed3ede3568fb6a1870ddc86152c98a464b2293bc2f524ed0cce1b583328f7f147c3df533b89fa4a9a97bc50b25ed437e18590dea383109c8e0533985fe09ca1e8c51107a11cb602b872c89a300fc268423f827e08fa0dbc13d036d1c2609e87088eef04f43bb4717827a1c5a3d2c31d0f490e6618e83988efb0c743be4791863a1e4299bc3010d914c4e25e93129faf018c7eb40fd807e03f2937c4b724dd41ae254906a8ba714bc2e9533586da4afa03fc03d00fd421e17d9086a5fb480480350978a2e4bf27bbc04d1eed0e361c69096903f01bc40f5065809a4192999d1df23b64cc636981310cba0404236532f89460ffc26352ab84824aaa996c87526571c7411053298ce219ec940532785e60c42992d1df23b604c414286d2a64714e42308360a643090c04c531fa3464c7637e92349c5b38b424e445d88ba04c298dc2bf06314c6609982a701bd4c5e05e8132a62b13147d8cfb10da520762448491089502661128229013220723b6c2fd0eda09c2989c5ef0ce61b8a988c6750d414c2e0339230a6034c046935303a6060fd2980ca8505b212f4985930108023484987c4b502554c362da86cca6170c3460c8a85018a04cc3ac873901ba028c8ef880705b2131c24f812aa6131c7c0995307882648b2980c30d18322a140628d2702661d6439c9301150a0c3420584011a523484982c5e3240a4c0e0349254a603028c06e8a84a5ff0c342f286e4a5d319cc974427d835e0c4416b827d040d4bf602481f102e53dfe02b8f7ea18713fc84792be8f7f13ec3df438784da12e41c385112036425c256841f0f8938e6288837f218601bc1a68e3925f712b41cd9036a5f33c547fe819f1fbd3f3e7e78fdf032e3c5297bc26302bd4bd61318afca43348640c047278e4e0602979c28103054bc61e485b6a5db019408c52eb8a1a00fc975500f807e143480752eba022487480752e58a2a1752971c4ff20214b861be92e0a46f48dc36052e187922052968c04925a14aee287869d2575436e02690daa5b7214c32c47a390aa1e8a960c61d0a624b02968c51703e205ba967c08b00510a6e30e850f0535436e0f290daa597065c04152c989f6067c2a352c7a3c20c52385c06f0e154b0e3c187b4a583143c2b052a589d200a21c5c515008e0e2c95252bb8c32157a95bc6ed0d954ac62f38224a55b213c09152ab858e09ca884c57122114a9e2908548a54b0f241a552a383420212950c71309c14a7e1418af6a53b21b4808529780aa4be294ac4af25230c04365528388ea2a82940c5990b4a13da93fca4d08ea292293bc4a51f7d49be37986c6a4c31bcc8e8c4b723a11ece3cc87b2a4bb107c2245257837e08a2923c5a30b2e13da912c4c901ba1cee39d8812a43701f40705217816e04aa909c497092611b2907c13303af48f426241d383ae0b440e95205882621628f4d12b225e0db479951d386d20d9c7b451a1a3323d541ba91a09fe31aac7f851d1860e1b2a8e6c4b70d8d472e1799090a39317d4113422b8cea12ec373422784560b8c11351c18972043c23651b98de219d481551a38cea3fda8c6c5e522cd3fc67f886c0a1bf1a1c86f4ced99360aec6765167861a1ba2892c31321e3474c36950ed8a760632875c1af101d43a621380f0a19f199c86750e380ce48ca86fc115056143761d180a08f5b0ffc3d650db8a2e05ba276c4ed2541435e25586c0a1a706bc03a50d18c8210aa867c1090dae477409a50c9817a491a863c2990efe074285dd0bb04154316856916902db145c0b650bf8cee1b9a85dc75b0f1d42c60a581d105aa099a849c5170d9d42460d781d4a10f163425586c28f7712ac3dd47db8e3a1f6a83ac6f10bca49ca839c70d0ff541b62d3859b09ed41ae17c864f0d7d))) (q (ReplayFast.packedGroup 6 0x40ca9ebc9ef09ed4f3e2c28bc0a70f36ac9ba8be08c6b09147dc44f189e248d437e86350b4216cc9c346358c6a06e49b793879fee19cc18686b103bd13c69e185f5270e48d437e8f7d061a1ac42db84f10ae612f42bb82f5279647e4121842b093a127c9e6d3730d814f2e17e84b102564f260f88274a70f4e1c9e1c16504e93df633a8f7ca77b376c86b8da0a70f17d491a86fd0d620c3417e920b270e06e49b151f7a1ae47dc98d5363874215d27b5c243005118d60b2855926ad09ae15f913883bf0bf48fc920b048a13da03cc5990ad201e40ef826b1ed608c47b58635175a30848758d35082e4f3c7b585e3175a30848758d35082e18c425e839b26060dfc1ec510f895a0ce49b184468c6b178c5d68c2121d634d420b86330462105c4bc86b10c6a154494084bd240a40ac32084b5078d18ce11886329ed73dac9e68b170bca2eb415c910f1a6a10a420b85e50c5a156c6ab510f861a1ac42c680a90f76203c4358871035a0b543ca87390f060bfc17681d30482336c7fb865d051e4ef40cb80bd01b53dae88793cb0bca0c345d682b91a6a1eec43587951fee19741628cdb101e06b416a8f6b0449443e2f28bad221e34d420b86310aa20c3417f84b5058a183409582e7016e417413b510f8bca0c3435882ff082a18c42a8880f035a443c306426b8ad2166403c81df04d64f2411893c9082a4f0c2f193d7279f18649e753d987364c0a9ebc4bd07361ba498182d9261d4f0e9e4841505ea0ae42f193c2a7a3028c09553c9a7924f2e9e593d0a7ab04ac9e9d2d104ed4f4620b93ce995b1a1465653cf896a0bfc090812b07a60e429e4d3c9279b188491a53c9861a179415c93c8a797186491a53c985fe15dc17a83190f621e048f386c1093e12ac5e0812b01464b440ea8277035a09049e3d2df044909ae2b4859900f2077c20a85e304d64f1c25a84bd07364c0c3fe53c78bc6105417a82b904624f0e9d683190f621e049dd426b8bc612f4358830d246a4f0c9028353278e189c108936f05fe09aa9e3c39b082a1fdc1bf93c5896a0f529e1d2350de24eda306c2250c1a08a2135d20b04d60bb29e0c5390d214efe3588faf093a14e432084610d2119a6905866905d94ef611d82e7051e05d4116426b84d609149ab84f6a77731745f18dad035e4e2a9dcc04920b94ede5f193751b59019e03387e2a76b02f49d9d2df044d18360338fb485272b949ba8b3483bf0bf40ef82930c1a10542f193ad1aad0a4e0ef82b9273a308458b80c5052610a63788d568527178c20a84bd12f23ef481586e90c5a197418585570aa2336c27b81770cfe352c08481331e020a4a0efc1df0851183630681e50c4212f49d586e883bf0bf425e84150bc64ecc1fa848d06a6077c170812b03e209da0efc2fd0d62482c836824505da077c13b53b3817a0ae49d8d1e306314ebe8ef8132a75b156c3788634a4770c3491d45a5848a0bb2214c2fd059610a42f184bd082a16942ab86270aa240ac7de86e905c20c2c9d683f5091a04ac0f18276a75b0bf405e827705ea0ae418887af23be050427b867f274d16962f18415097a0bf4162812126da0e449cf85a527570b8413b53a9895626ca2d2c6b10b4a1baa9d3cd111bba4e96084812ca747031462e53a1848a09da4fec9fd04ed4e7e0f18077271b12c409545a585fa169442ec2e704ed169629c82fd24160bb40fd8245048602d4058869106b200a2214d39d05fa178c9cf85a50aae154431284bd08520b8417186db03ea07e40a09303092e0e8442e4429897a0bf435886eb023a482c9c682e7037a13dc214827702c60d540dd538d85fa4e329cfc4150c654e7617e86b1061a08bc0dc81f504d647e29cdc04b069d01e603c93998596355a9cbc177220d4e5605180e0a71f0184919407985720d8c17a938f0aee0b2c37e939506321ec48f386c1095208e409090491e82457401780ff0e7e01e29cac57705ea0ae418c87b123ce1b04255936d1b594e3e16586fd271d4e4e19c83d4a71f4e3c11c91691bde4e462c28be2a71f0bd415c83190f62479c6f790d726b636b29c6c1f504d60bb29bdcb4115ca12a42c286c0a6b70bf4848c4b526b517c62f884f68b3315a48488599198132b634084f68b4b105431845999986322417a893d26f64e345fe8cad197e156c3789391170e06bc9c4877f2716328c2cc85a5271d4e46378855b127a166c2d3938fa5d21a92656c57719120bd4656538da70a15dc66182f5197e32b69bf8ca3062e1ec48f38caca70f4ba47fb537b99120bd49c3937aa71716349a45389a3be4daa9c3cc890ab61bc49c28bfd0d4a197433a8677196e31e457f8177057e0c443d7879502120a4a9c2c6f124694e0e0de8330a6f7322465f82f526fe328c9bd9373197e2e1c2c28c8905ea32b29bdd37f26f6328a9c0c6a70d421564974537f85ea4dcc86b537d8cee3fda848ccc30ad24244660536b818a04ca848cc8905ea4244378936aa1230ae464482f5197e0c643d891e721ae328c8488577195b1b04254935519594dde2088fe2a123322417a8cbf05720c643d891e721ae328c3da871b0f024ddc34c937d170e1614360849f095232b419c84470922125c1ee83d501460fdc848860517fa170c7d7537d99120bd465f82b906321ec48f390d726da328a9bdc4b501721ff6208922c8ff31ff43fc536d896a) (q (ReplayFast.packedGroup 6 0x170c05e9413897248129ffc4b51b59210e20682f527f631846078843256b21ac43a87b9a64a1ee2421d3fd026602fc17e9091187612ac0e285f905ea1aac360857b26720c5c11d87af0532476c38486d50da6210c95a53fd85ea4fda9fdc0c5274d4fe62ad86a2a7eb017c04753f380fa06a29f5c67727d510369f9840d05ea0c5c3d8878123ce4e9c17f93d921ae03145b88c3b0b0a12d409580a326974d2c13a53f3881a4eee9dd93a6a7b3031462d53bb85fa0bd418b87b123ce42440628c5b21ae30ea9d3c2f523c910362f1840c9fc305dc7f0539785fa0bb41378163037549ce2aa86a6a3f312f4374440da6a210322b4c6f124e510362068568a067480c3ac456985ea0c5c2b486f127e515a617f82f50f621e049dd84bd08260e6c25a93f8881b10342b486f1205515a69d182f5081a0c5c3d791df26720b8437584bb274d103617a840d0cea15a40628c0f18a24fd49b0480f86221e568f081308ad3103433686750ce61bc435b824f0da209fc17a856905fa4e2439a87af0f2a33a4584807d2632036c1fe80a3261e33d23cac2f506220bf415f88d720da12f47de86e909ee0b842d945998f2a1e1c0bb82bf282515a66078c5127ea04249fe8310881b317417a83170cba40cc68887af0f2a4ce411d882716a90a5611d829880f309fc2cc840d0ad201e414a91f9175a35542c2880f18424df69be931c901f06bc9c5875526d50a5640785f5101e3fdc66d880f061a35548fc8bad0b0a197498e8f7d1a96042409887550eae4e2c3cc81ad05aa0a540ba82390449203e8fc8bad1aaa161461081af27161e2440785c3018a082a9c5c2fb0f0207549c580a31a6a0bfc987480f984206bc4078d3505fe12d409584bd08224f628fcd351272e17d49cb8ff70d620c349d681b919b625e432e931f1a96042484181310eae1e64954822d02ea0a5411d91f8a553033c95453ad848647e29cbcc21018a4e5c9d685c31842336c58b82371c7605dc87b9105041a0a143c7875b02594eb666d8e3b27594e5e25e93fb19b6308406293ff19b6355c339818d272d4ffe32e86fd0cea352c08481330eb21d5c3c68799276e05dc58b53b7840e0b5414a53ad8db24e5e6108b17046e4e5a841c16304e913c688f9083050245fa214c7bb1a69103613f840d0ad213c4214923489e34eb46ab440d84fe25e42b484150bc6355c2ad86f120564c4c316866d20d909fe2cc856904fe13c425e84150bc610349d693b6a7e3031460753ad8bc6105411893aca76f0bfca05812b26061f861cd93b6881b09fc2b4859900f24d442f18415081a40cc2ad86f10c5a40ac2cd85a725d2256c15f88d6881b166403c827f05fa15a42f18415097a10342ad86f1275a18b437481e505c209ba206c4f10b3201e413f856926a2178c25e93f10bc610542fc836327fe18643138551226644d4896818d0ad643dc29385cd10821f8420683ad06fe44aa9ffc2fd0bc612f420a9417017a0fd424693ff02561bac170826f03c64b44318541785ea0c443d791df06a24e9aa0ac2e104e54ffe1a8853927fe4ce2a09c82705aa081aa08c0630245503e92a801524a5503689a90f704020a62a05c4b5276d50260fd862103e5500e17e85a702ca07ea9fcd303025513c613f856909e24fe47fb830d0bca500c5f193751b5a501e25e839b096a4efaa02c4890255500e11781b92803159c29d860ca7ff091434853fda3c204b29fcc07926a216629fbd1e1062d4fbe13a88499eee113a278c27f270a15a213fc0790b3215a4278827f0dfa21249f953918202048a424c6fd109208dc9bdd1392067344415f8b5490931bf46f78635046a4cb417a90d727220d8c2de884909f2145c19d850f206518d612082fd04e516ce0b2826e84ff13c403c85990ad209fc9f993fd0cea19cc33b86350b6608d417a83170f62479c86b8781031a4fdc9aa937b27de1614360849f0952311c17f812b0146472a9f7cb7127de2e6a2d9d3fd0db608dc9fe867705ea0c5c3d891e70cea19cc31a90d7031a4fdc17e86b124164fe42d985a125d118d617a83170f5e477c31a53fd897a4fee9a186eaa7e712f49f8c6e926870b8416c82728c6b316c6878ddb018a4e92301c5590d4509fe2b4859900f213c413f86dd0db2170c17a8635046a4fcc18b87b50e364d0c351853f0c0638ec2c28b7117364fbc5725343a68605d49f8534397c2316c0d782212686082231ac6dd0db2170c17a86b10c6a4fcc18b87b10f6a479c38d90d70d4614fc30182371c7615dc9fb93f9a7c24de29fbccf518764fbc59a53f595e60afc60753f384820ac415793e98a6e4e06035818e8dc306f4176463585fa170c62d82210f5e1e1c31a82371c764fc231ac241055e05d410481ad05d909fe13f84e909ca4e0213fc2f50d561b8411a884904fe45a42c28b71018a0fcc801427f8b862f8462d80c5035e082c3c4878f0f1a17a42f787790eb61ed49eb812d264e18d413f830b1a1d1b8635882fd0d4e154c35086e10cda4fa29f8cc5b1a1e2d4c9f7c17727db0afc87b53eb897a1b9a9f4d20b27bb17a427b44f18ad24c749ee85690b3201e47fb84f1047219dc339830d27c54f9e1219338a7cb0b9c16e8668a7c718349f0c2e705ba09ca9c8d39122d14f7e1228646a7bb17d42b447a38f4601fa9edc8f709ed40ce85691392286458c07e803f0346) (ReplayFast.packedGroup 6 0x27cc16593c30bea3fdc9748f8904ea0794a1e478b93e60b2c9a889f305960bfc3c584b723a209d409586cf0dda028c0f8857718c24e245f3478b93e609ac6fc8c5f0f1650ec5f251f5814602a409584b51b5d1e2e1358c5f05fe0b2c84893c3018a510c3c591f50b6e15c417f827527da07c4a0251f584d60bfc8488daf18be0314a21878b1be2100c68982cb23ea028ca1c80dca3eb0bfc09591f5091250fa3c5cd1316ae0afc3c5544384d6317c06282ff212236bc1658d130de237c4201943901be01c40918101025a477c3d7931b16ad4fb6689933904ea0b840f286eb16ae43b49f6543fa78627e468982e705c606f413792e903b21bac5ab8e3b27db09fc9f649f393e650be12082c5267150a68e582f328031e04a0049f393e637da1afc35f005127ce4f99235285127cea1782ff096e09aca1489f3284a1bec186943f0bea3fdca2287b10f02510c3678be30aee0bfc25b812b01460bcc0ea8239035a1832a21c53b2885511618b82f317c5510e8f180bd0472089aa20c4031b41501e2fa9406a87f0bfc25b812b016a0c349d681b905fe482c25b85f5013207ac367542f84d650a4a1789f393e648d46fb543d83824d8a90dc3fd243550a6a14943305fe12dc09580a31a2237bc62e93a3287203742018dad21222f8ca1dc2f3283150e639a873923be1e1c3da812d06320c5c14082d1040d50de17f84b7269704ac0518577269550d608083e0a86709ac6fa542984d637d44f991d0a713472c9c4877e8f17317c13f8b5728521ebc18882d1059e081c3c58799284e0a3aa18cff70c1a14ec112542fa63a37e2a16c65d1fed50ae11b9138a8531664a13c65d2055509635886af1bf147e62f191f8a83b1bbc91a537b897a48124f9cdf70dde37d2366c5a90d99210e41688370b9909fe5ab817718bd09ae12786b705ea09ac15c82cb04fe1b4437b83150f5e1ec48ef91e7108627cc11c936d1bde435c6d6484384fe09ac15c82f5062a1ebc8ed91df0d6e0b2c36886f7058a210c9bd8be326ea5074688541f8972107c998541d8ed236b46ee84b90bce04cca05c0bd24094dee15c82f5062a1ebc8ef82cb049e08bc4f9d049023a048483d8f4101ca015401780f70e7a04cc05f89f313ee1bfa421c26b05720b2c17a83150fc31ebc149d1df26d6317213fc6b7049e09fc13582cb05720bd414986fd06321ec48f387e1046e08e49b692351be6435c6d847e18aca458c0908f4122ba0ddc6c242938d6e093c13f826b058a0b2c15c82ff10860c643da87390fc2179c9bd8d8917ce345437b8b59052601f49ba80bd1b62481408e812109723c640848de0a6f70b14165941c8fc309ac15c86b7049e09fc42183190f6a1ce417f82cb281608c4095812101461f849bd93ff1b121bdc5ac807d1e814ffe25e85e326054dee1fb93a301b9420e025844890870b2c15c82f51086179c18a87af23be37dc186908290870ae418c87b50e720bfc16593a3108527be0628af290872d546c2829380fa036c06f80a307fa4ffc095426ba6a20bfc421829305ea1adc13586d10df20c5c3d787b123b61e048f389ef26f61614360941726954dee5f186d30cba1a824f7c2f5062e1ebc8ed938713de343c25a87690da604ac6ed865d016e02cc1ae91c10051103608c812284d71adc4218293081a08e49bd8f890df234541358b589f130c342fa8ff70ce64f8a149d351284a1034a0f884305ea1aac18b87af0f6a477c8ed877528524dd4a1382931ad633d415f807d0da604c4080828b0512048c0d4829925be018c0e38fdb1f11509e2f39426a853179c5cd8ae50ed20afc09986d317ae04c405e865d09720404145921325be0fd4113862b2219509620685e7283e210c17a83170f5e476ca129375284e1b4c67a866706a23682a13d339028e07b2a12cb9b0ed20d445eb541fa6a2507aa11c3fd28430c8c1dd541f881a210ca0f89ff17ce4dd46d885e703d94c8617082e7264107b617f84b5025602dc99c82e105ce090c95480ffa5be08b207dc1ed106e1cf2002c0ff000a03eaa0fd2350de250765f193751b5a506e91a86f10bca501a392c6d30e4a04c2a00c7b1062d4eee13780b1016a49360a38f6aa2f708bc0dc830d0bca500497f4843881a1adc42186d122f61be417e93bb048247ec1378499091e125424d8eb303c649329ddc2f5062e1ebc8ed91df05fa06e409986d5017a170c96f941504594e5615f895aa1931b548648132a2f7103442182f5062e1ebc8ed91df26720b84841916f8b861b52841c22f0372360e98b822890870bf417a86b7049e09fc4218d831b1237cc8488db1108e15045ac4d8385ea0c5c35b840d10860bf484886b123f6093c13f841905ea1ec43da91e70e724c749e18d8321ae33d459a8d6b057e150420492351fee1a5c8bd4d8388320bd46c18b531a1e36ac15f807d09560ff484180e10d820d2c1da916ea6f71bf49bd502189124082421c6b7049e09fc20681b9045e210c6c482fd212236c41fe84ab05ea0c5c17e87b10f6a479c39c86c10aee2d640fc807d2729210e11785e5247602f49d3440d85ea1adc20688430df24eec11a913927f6318418b87af264a4d4460753bb90864eeaa0cc31727121ebaa0bc49f27a1210e9a888428dc31ad437048439086103417a83170f5e477c8ed93fb18c22dc460793750ed230ec62886d50266))))) (q (q (q (ReplayFast.packedGroup 6 0x45bc35691df23b604cc14480bd053206b411452b7844e495c0c3802885131b4c14481308b4b1acc2d24f93809209d229bc229044614dc7da4f1586024ada789cf131e2a034c06b8f92a8d703841fe83511a4d50e637691d0a86b1e3c3ad8132a73312d417f921681bf037c0c7826b058a30845d68cdb162e06bc0628177040e1e3c3ad936a85af109c24e40df85ae037ca1a86ed273150d6a1a826b28d550d616b80df0de64e629c5c2f3062d4c16208881e90770fd41d0883aa17f26cc014503990ea40e438e831719b540e6435887523b61c743b483171a951c968ef91db0e49037e8e880de8e6f12dc9a040df84d6037a096c30b217d037e9828d55184240e4062818f175a35642c281af0da2093c03c938b1a4e1cdc3aa8409025a50d406f53059ab2063c5d68c21207243ac69a84b505fe04ac8f0c4bd260940e68f082d704d6308481c8c21031e2eb48e6857705fe1b3469a80a9035e03149b587550eb21e0439c878d03a6036c1038197162d47861358d5a85af063ca3791e1035e09ac99c8d5904761aac17d82d726d547865d68be505ea0c5c8f0943885af1d6c16b547b818a1dea153c2a701b551e625985a90d9d51de0ba82aea06b104c81a5475835e073aa39c677056151c62ad86a6a8df09ac610546d895a0f52876c5390d191c1638280849e5f43b46fc4f2d834643fa78dcf2d1e36068c79754638932123c224539984d6355a851c41d08b9063e135818e908b4e6485188451e754e66a31819f034a422a0c7d399031d20964188824a7db017c0308222831f4fb40c7546b984240e46ad546981a63ccaa33c2fd03e204aaa32cf41220e065c85654639e3a0664795544585fa058ca22545d8a6e17da9cbd0f7040a44d28fac30925bd063e13593992686063a81cd44b1aa93ff6212866f27bd16ce83681dfa6c613da0c7c26b2732077c1358979031e40e412081890b663ff2838c26b273140e696f81de886717d411641df84d64e64135818f03be159c2fa91dd1ab5077e81c818f0bda17cc21982e903bd40e60c781b9045a09ac4bc80cd019e51727fed1fb0d661ad427b41dfa786077a7fcc2410559063e1359399031d3f7e19191949ee747d47a043a990d6476c3b4418f875209ac7b9818f26a2308458b818d21c614c40628ffc9ee709ac1d48f7319b609041568b1702365184088810d272d3dce1358c2107520bf458b8177018a3f7c84890391ee6019402f939120e13dce17e8fed24aa07cc9c68d4100ee440c21f90f89e2b3c547b980d91ff116ce17e85b29ffb3c547fe8ff4a71f383c74f81a71d51063e9c780610482063a789cf151e26035479b4ffd834e3ff2a30ce9f1d0e066c707545f9fda49540fc545d85fa09d413981631ed542ee85d8f30875309ac6ab82cb0751516e0bb8d0ea6bf12c49af50178abe405c29686e4a63314b4346527980be023c00b80d0a48b10ac24e503b8ed2042493c43a987523c84120843385fa09bc0f181d92489063e0c7853b02360ac21d4c26b07524d4466d43a984d62c5c11b8c21075205dc062826b1aae4dac3ac87570f1a1e649c893b70cba516c31386a2875309ac58b8c2100e205dc13580c528aa1aac17e90911a6a12ac9b593c326321d543ac875d07fa479c39c878d1a4e036c1d48207011a028c1d883af090e0b449c686c31a820d3c219903aa8b74434798807d034e349c2ad9122a8b3443479881a12131515e1208677055d513605a944ca8ab09ac6ac545380ca3fb28eec1b90446159c05e85c323ba04ca876d44b1be138ee71d90ed0dc9514611482230a6e513e0308fb4a89b0bf40588f6b04dd3e567ca8f3901a63feaa25c5c926d647768ee86d4a89310e48bb54478aee181a99ecc3b02ee33d22d3c5a72679511605a81f29087210c2c854438bc615a2149c4b906161a1c1495437861647e2a05c0b9096a48b285dcf2903323da213fc27f1a25360e17a86be8f171a1c37542938bc61baa135c26b0f16502c14990bb05720b2c18c87af0f62477c3c08be305e60c0425b812b01461b448e886cf0df615dc310860b25a2075413b81ad05c2360a85dc26b060212dc09587e184ea4b4436742938fc20ae416582928fc3502c13584b706021e2c3f091d10d9e1bcca1b831705a20bcc5b8943917c203142e490baa86f1ebc3d891df0f0250dca1c47e1a8161f84a225439a6d62dc2a05c26b096e1e2c368940b059650e4a1fc6fb23a150e618094338b561b3aa05c26b27db0c049f64293852650163d78318a69306bc9a454018b561bcc99b53478b86502a8facf9901a6400a135c26b1bea0b2c9a8826b0f1650045f282ff23ea37d416582f3268e344a9a2d34502454d1e18b87af0f6a477c8ed87390ed2377c09986d30daa04c405e865d0b86040425c921302464d1c1fa5401a8660b2c9a894008753036c1d480dea80350cc135878b0da2500437c82ff212236bca008df10806344c1658b57057e4c6c8bf87af0832476c3b483511bbd50066898b5726361ebc8ef91db26d604cc36a8c5f017a170c11793b29f1312e440f49f39eee09d2299c5330d291e2e4f982cb0f163e241809389280a2f9c17984b70d9e5004a1b54059f120c044f982cb27db12dc13a812b03e21b3a9c4c6ed24693e26a17826b1bf21e2c91a826b271237e43c589f305961bc411c8f88a71309ac3c589f91bf2) (q (ReplayFast.packedGroup 6 0x1a6ca4bc121108905c60b8801f09ce093280bc513202d5256011801f01a1507e1608d56a77b03145fe52018b621b22862c14b213540e616691389e5f190c1264df3847a0a426d5c2f505762136900906a8397042443e414fa3a2053c6ad8df316b2037c66282c105e20c443d891e71bf2435c6d8936d047233145ac8be7029637cca4a8df8829f037c0a781cb197e21344f6c4b729a5213606f8cc30606322417a83170f62479c86b90911945072e8e881ca8e1f0d4c27b41cb829e072c0ff89ed0e1e0bc418b87af0f62477c8ed91e71b564db4a5c8f2f109a52ea797c76920d6435c9de941f1b2d36ae17883170f5e4db46d58b571b5e0b042018f2f059237d2797d1db0da6477c098917f08320d446ef8455230936ae17883170f62479c3d791df060641ac86b8d97026252ac25883dd0202061c09580b110ce42fa387c1ff13da3564a6b82f910d6477c8ed81310da61974387903919b60a2c96f835126da10646938409223d1c3e9b68d35108e14fc3878d5693db0c0c6aa89ed13e237c417883170f5e1ec48ed91e70da61b5429290911b5612ac36086bf0b1215ec325874083973cbc17c90c5292e0c5c3d891e726da435c0e55497a8963082862d4eb1aa9213609886d302661b543d5c1010cba02f42e186bda426063a1eec4b1060653620e5d44b1875053e06f87ab0472072c65f814f23a2330a0a7c0df170e4e2c3d891e70f5e476c1798aff127e24ec2c290c50d821af40a784a90da61b5431d85c50b8e47b4426865883971eac11c80df292e072c18394f7215a2d540a58be283970bc418b87b123ce08e435680df07ba072c5f154978f564744a4b54f986125242a4bc2f1062e1ec48f387af23b608e475986ad01be0f740e58ae517ca0b0486b906b22722f045e692fb17ae1da41648b9a83974e1c5ab814b218a525c0e5916d209209643bc5387a3ce161486286bd04c641221eec23901be2d4c5f08df102964e1c83590ad1b8e05b60b685c120ca0f723d5c0df1912037c58b82391aaa2eb40a590c50aee16148e68d58838f0bdc0e3825d04a21eaaa7bc16d0d9153d6102910684d30bc413454f3817a063aa78c455026153be17882f3170d53b60f58234a9d7037c65f8c5b29d30bc4a0c54e785e20c5aa72c2f50d813cbe7978c5ea9c7012c92954e18cde19e483654df896240daa6ec42701e20ba424e50198a724062a6dc1af05ee1de29bcc5ad26f11b0e17c86c2831f063c99f54d9816a04aaa6bc30305f2435c8488d34a9ab193c8c954a9817a52a2a3bd1e70d7a50d63c0877904ae07429e7c1af286a082a986c7550eb21de43c6823b28ee081a84fd09f1b5e2f942c38df0a13f427c2c193cea13f427c5f047b3860a4c32147c23d06221ecc14754d3860a1b2a963c2bb258d534618282eca99f145c2db54cd804a008406854cb861612f4a6185e90dd553262cf85b11959531e33a9292a98b19dc37554c3897a13dc65685ef0dd553063439292a97f1914213824ca97b0aec18854b19aae52c46884267847a099aa5dd3651bbd20ae244882aa193477c8ed90c8a97333d468790d71a2518de31b83e90c5d47fe11e82bb23fd52de17c90d6904b20942c954b58cfa1a9216ac4af0d95082616a823b041152ce12382b0a9630aec66054a7a3be476c09986d5017a529aa57d2e9294b12cca5254ad8736085c98283f4a957479418b80bd0f5e477c8ed81310da61b54a54c1010cba170c7e454a78b8608b2a52c5af0d8d1e2e185878aa94712cc36554a18a5e13da12ac255039d4fae18593eaa93f41ac6e64209855e05d4104549d85aa09440e7487d8cce21f43b447ab8f5621d435e549b809252662898170a92f3e642e090aca92b16148625491a3be476c39282e721913f8e91c84971fc5521608a84b925253c06296869483fb01340fe429182120a447808130a3ff0c448ff8266a8d351a463c82c119b551a615e82bf19111f86a258cbe8cb7031462f4657809209ba267c65b099e195a39bc4190be3170c99f426b9f1e51a47fa41ed8bd617c20c7c3510831037e0f68737096e0c0406f818f291e524413582390fc20b2c37d830d0bea1b3c968948504ed1f8625b83010fc109aea48826b03da524e3798d56a92347440f6548f84820b14139548da5a209d200ec01d002a02eaa45c3011f81522602181e887bb12b41ee84970899521e1dd872b0f7551ae035822ca82f179c9025391833a3cc20f6d42f03d9427e2c68daaa0e306fc059909e8853072435e41ed84d6355c0c7941720e208e413582cb00e24e440c780df02621d548f382cb1ab225e45d685e703da10a2a2ac51304e9505e1358d57031e41c406f9417270a08e2a0bc18f20e208e406f85e704d6356c165818f175a356417d897903da34d405487bb207221c439c946aa2df0b2c9f75071a0e245ba9dac5c3017a089a91cc339247145be9a8945526724ed49a182ff01be063c1358bad19b609d40a4916f0bea52128b7cd550b0a0bec6ad916f282d4ed69da9454a90b0b9ca1854838a761a429dac26b031e2eb499c824305ce051c9a180df0bce0bfc9da875523ce1eec69a84b52732026409551efa3de1b529dad3b5026552060df90dca8ff05140a18224a56f4aa495b547da4d61af2146cf010519505e17d877f10d6074ca0b86c0a8df145c2dc45f38bda17cc27b516fa3b6) (ReplayFast.packedGroup 6 0x5234318821d024601b49a18ae48d8f027c2f1843101f61bbc25e9205285e1bc4090923b1c763c8448886c709ca30ac1a88b53018a307a363c911057238ec18c87af0f6e477c3ec8133098e1b1c062840100ee4b744228aee922321e43f5c3510e7f4a0c55d46c781ae10040628f351e2e10ec61b44318bc6027ca1793b301f61bbc25e85e3013e481471d942f05fe1bc4218873f07ee1b1c2638fc510260bcc17a871d24211cfe90282ff07ea12341d1812b1f2602ea218c6ef097a178c9028e3b0572048421883f71ee61b1a218c4bd0bc6481437786f107ea12341d1812b0176012c01586c71c760c643d787b10f6e477c8f387d9098e1fac099813100b2031406b80bf0802101c79a8f171222339207dc09f0bc6478491d81c50dde12f4902942f0de21b442fc824f01f649fc1fb861f0c4a13244038e3b0861155e17a855715e917361108557018a289a218d12f20863a948ab915522a615ac27d851f0b9a20e4417873f0ec2164c0028fff214201dc89e83ab08621f2a93fc5e3247612f49028e3b05fe0fd4790848d0256523431892dd227a45148ab8ffb21fa49fc8aa83ad040a306a93fd12f22ae3fec87e82051fce0bd457a82bf182903ee2f185f90da23c8409090431e7200bc07d51e18bc6027ca1793b323c20fdc04f942f0992204c38e86ef097a178c9028e3b0de21b1c7f3938b05ea48462ab8ae8a3c312f42f1809f240a50bc17f83f5091a0e8c09580bb1f264ecc01586d10bf2093c79080faa0ef0b8437540fb823a3fec87e80fb040a455a81cc1410423051c138409f813e08445cfc5ad0826502a108c6ef1c7602f43788211173e2d4c80bc35118552e7e3778e3b017a50bc37893090266477c3d7831705ea155c51384011675019617a93731b05017e032805f02452b9617f86b1241609cc1738243288a00a22abd31b1a35084605e92108387453c79b90fb0ede44b204fc09f0db60c3417080bd05fe1bbc2f184bd0386503c0958557046208422abce3b07ee4c22108c06901a2005c2458273023a04842368ae509c60d842ab8631242a0e420b4c39b283612d48f083da813f178c25e86eb05fe02f4a1786ef0de2027c118941b042216940b4907718564ec45cf82f323c930ae6a284751a5505a671d80bd241d027e2f184bd0dd60bfca17809f04760b9c1228169202e50c437881c320ee0d249fa940f2616197405e86f10bc6048c08092110d8e30ac5cf8f8f8f2a4e2a5cfcae7057e2e7a615d03924fe47a47c78c2b01522da281cd03906320bcc74e940d0f5d48463778e3b241d405e17f809f05ce178c25e86eb0572019c11281c3202e1b1a8b1c407080230aa83bc351278140e657383190f5e16645cf5017817a4ec2804c4011641070e8f0930e82d3178c00b80152862034204fc2ff0d62482ca1782ed04e6027c08e81690386506c06792530256122c060416985fe1ac4176809f017a00540b480d09f7b204c7cec71d06313dce18c87b71e8b1f642634e3b894a128c2508d9c82d30bfc3788169197f012413b416985fe07fc9cc802b0bc612f4375827305721ac417686d10bf2093c095849f0a7205a49f2867f01f64ec45a94be1a3be50125a9c13323be201c26384e51516100469944e588de351207dd0772086455c07280fb01ed05a60b482768387070c2728ae582de09da4f7c7d90991209e17982f5147d206620384011add1fae56c8aaf0f7628f23cdd0091e8a034c7ce46c78de21fac5d88a91184a43ac69c469396ce0bec613465b85ea2ba213fc3f5093a10842f9421f895e1b1a106c4bd041a16747de420da94652bc16c86e6831b052c856414fa4221b0203cc0df029e087c18594d7061a08dc81c91d1029e12f4106821f061a08dc1859313031a1b4432d869326da1e6c883812104fe4cf47a08403033e4544423841905f201e23cdcb1715fe27bca6c46938cb6053c10f830d046e1a4c88381211e8251940cf872122c51a4e58b8aff05e22b92106c14f043e0c2ca6b830d1aaa2d4c65f8c5b27b2516c68782f106221ebc3c38599041a19742e186e28cb7053c10f830b29ae0c34a15421f904e087ca34814f0d621a4c181920b246a12f411b8e3b0dd21b9c2e185e90cba53f43cd9139059a4db4974869b292e048428c844f07e64be432d93f129fe0bd440c94b8843f209c0a786b10d260c0c91a84bd046e1b9c09690170542087c89c9003283e4ef2413c14f15fe2c5c178923513de4792349c23917c2209c34982ef060e2b94a34814f246a12f471d86e722720b3434d94970b8205ac00b8015008a03447b94ae5962e2bfc5728b57062e4e1c3d853a38222061c159469397c2053c3588239246a12f471d86e90dce170c2f4869302d64e8ca34913929560b329d1cae513de4f3c5794693802e00640e1869297c3053c91a84bd0dd204b42e193a2904f053c6aa8b53197e2f8416093270f5e48d49ec93ae8f37316c9ec8b5328b6343c65f820d047a1e6c4135501879a4542a7fc0c5184153f625b86caa9ef15dca05525d8962497210fc21f05514e8e9d194f6a9f7533427b54f797c64f3c62e54eba0ca05cc28b83d4a9b30bc48f252eda92a4bb2a6bd46916122bfc15d8b16a8b7316ca2d8b52a97712c422454b99a6a328c6d58d96a02f441ca5c9139024251947a09017033e458aa5cc195033a42b480b9162a957))) (q (ReplayFast.packedGroup 6 0xbfc093924504e5455e12285d8a1fb2b9c576c2f31f891c068978f3921fa1dbc8ad46c5844e455c79c913d22a63fec87e836f040a067c57640239f7a132200cc023003202ea2cdc1412755013e1f9804e813f0b2c919404f809e027c380859b0d8a013a2cdc04f0b36070c93f459b813e013c2cd841326163c5a848c4a509462cea2cdc09f009e166c380c0cf019a476413a844f08461c022cdc04f0b361b1604f812305fe4aac9a692ec8b37027c02780670b361b143188f170dee16a4985459b80ce013c30c859a9e370b9c120860c9e2f0bfc9c646c58c42166ea4586f6813f013c03382cb013e1bda1a3c36f2329070e2d5948a813f0bfc9c6948b251e012c227404f87ce4ebc78d939d1e361b1417e93af21220b2c9e18347013e013c137805f05c20b9c1748f1703e5027e3628141275e0bf48488f1b05964f0c127809f0c62166c9b393bd109e070a9dec2cb0245027e16582fd0a9e1864139805f05c2091404f945e809f02d402750098dee16ac80453af8d8a0bf403386f7096e50ca9d5c14503e94e7e25184a11a614e1e25184a1186d4dce1cd937304e91b163628f1b270e4e76313939ca70f0f9c3628f1b270e18649cec2cb2739070e0e184e519c94e76091884f0d454e6e28b85bea70f1b1416586310a9e155499c82e105ce0904122936327c653ea9b9c4d527894d9e29e881f1ffa13da9aecab307f22a929a1c54f0aaa1864139814705ce077a82fc42720bd1b1603386c5254a1bda39ac53d25011b1678d86c507ee02f403386f7060212dc09580a3268630ac9ae873501b94d7698793088e6b1ce439a87b502020c6415c8122a6871324406873901ba483c987c4a309422a9a39ac8690e691b16362930f24fd4cf62978562a61f0c0425b812b26173e4c92946c5a4fe1b1431090088d8b49fc98586310d8a0b14180928f025600549e982e105ce4f1a985c61920130c04901400986da0022672cce52012286297cc81504e94a961809478a3c347845505285894a12846a3523b8cce353a4fec04d13f937ae6f5846f1bad485618086ce9e3748541a88069254a0bfc3138621082a0b2c1c88123250a3c6c066923a9e370bfc1188f1b28164e7a942c01925094a9617f92150c42019c908527f80ce1bda922c243248949462d185a9069d49161748245248948561a88353082a019c17f806924a218c493f83910a2a48541a783d302554a3e25b85ab0b52494c095527f85fe006400d927f0dee0b2c1c88123250b01342838118a4ff0bfc92384b7048a4f52928c2ff0ab61864908523d85fe48ee9268272a4670bfc908c6f7240712dc367471f8dee4924928412f8e3e04ba8f0c3f9155d442e1a5801b09ed417e121905ea1ff29149b28a4e802f12942518ab0802b005c00a80d0a1c7100469050b599c24d946a85095a54a0d3a846c515068d420e28a939aa08704240eb40c1823e030281bc063008a023a7e8d23d0261075e0eb81309e570a040ac4f25995a1baa78fc6b104823f4278dd28f05fa08c2752cea51e4a3c7c0cc81a51e353c9675281a7033a3c6a78fcf1f033e4232752cea51e4a06540d08f1a9e4b442c0cb8f469d4b42d484a819b1e49339620383f9143527f617e804b13f9217617382dd04ed169e17e816510b9139620690f721fe069c795440d881a3cec0ce8f32881b067c0cd9130878f13946a743c38a2e09d20b4c461078d027e0dc85a728fe16ca033c6f105fe50bc04f938d00ce18843158169078608bc07d93fe87870bfc9c684b10bc612f41e183f5092e0e8c84180ba87870bfc9c684b11d49076e17982f511fd019e2f18067013e50bc378840d03b60f0c07d8ce49fff12946c14f6ba6ca29c278bc0b105fe482c2ab81dd2899339617f938d01620f7425e86b109621274672842304de05047eb935d02450f0ea17809f00ce10340ed85e30de20f0a6b8c4a5094636e21e1c2ff271a12c499c8ce5092e420c1e14ce585ce0b8425e86b1206e3392206c2ff013e12f42f18067240a4e34a1786ef0de204840ed84150c3e18947b5840d10bb21740fa440d803a10347fb8ae58fc6089a206d233108a2b9458d41db897a178c1fa80fb892e4762033c4bd0d62027c25882ff271a50bc37885e300ce076c81b849d01f6108c209840d07ba35c41868f16881b108c942801d0819076e17f938d0d6212c40ed83dd1ae20c349d68f17a4164aa26b8c05f24a9019e17f809f271a02f405184b1285e1bbc37882b90242019c8488f1707ee105430f8625273a438c7b58d71063221143da920314493dae40a844e9e2f0bfc9c684b10de23a962f180fa80cf02f437786f10bc603ec1fb84130c4a494ca0780491fee019c5728d718266477c40384c716a712942518d3a95cb21145ae8b3926ea2b9a0edc4970736538c22440fb897a0fb49df9302813f178c25e809f01f618ac1fa848d240a50bc17f86f102562b940ed81e3016a2d4c81c826f289a0b841ae8ce496a70bfc25e811d16a64eac672c6eb0b4a4f025a9c3a30d620d7490986db0aad2b9696f84bd07ea0e8c05d823100920c3442e822c8d8f101c6b845cd86321edc3ec84c48aaf0bfc9058f6b05d910c638e936681f703ec37784bd0bc6027c9028e3b285e1bc4218923b0d8e2b941fb841518564c2426388130e3a17342ab8fc495cb0bfc2f184bd07ea12341d1812b016a) (q (ReplayFast.packedGroup 6 0x45da26dc2c1230a464c8bb918f217a2c2c01f814b066a1f043e1883110a6194c26d8595074a0ffc20c9236852342e48578439216505e613a8c9d043e3fc4a528c9516fe324c07ec5872385025658085110a1e144c2ac84f90d361a5c13a8291012a03f457c9175057e31c207ec0950d2e1a6c2ac85130a1e1444580827505220bd427c865d13420b040bc91772326463c85e831b0c96160c2bc813920b203f43d787bd23b647b42e386d693432c0c15d9177231e42f42c1858525d505e604a8b010d2e1a6c2ac85130a1e144413a829109f20b048bb9193231e42f418d864b0b0615e409c80fd0f7a47b496f910d02f226842288cf09343065c1368f4c812b19dc58086970d361564289850f0a2209d4148865d012a326464f40958ab219dc13d86970d36144c2878511160209d414882f50d56197464c8b2f19e2268c4d082c1063245dc8c9918f217a1ebc3d8858302a2095c8ef80fd0ef204c409987bd012a041c8fe529d8952462e32780648523197464082910cee34bc369887b23ce41ac2278d2285232c44640865d19a60af411e9185231e2c2c2c18d231a4212b4223841f052234928bad177231e42f42c18585007e4a72878cb0b230933c6678867d0cee3602678cce70cea33c264cd0f104412c6642792df210a0a048904b018d36144c13a8b00961751248c94b018a22113c2aa8b0b1602322c34b869b0ab214446578b19193251248c24c99995e326415f8c7b0cfa32e4238919f169b10fc82b4b198aaa15645858c991602322c34b918b057e31ec33e932119712c2e34b869b0ab215542878511239a4bdc5858b291a520b0422794d51ae92c2e5858511089d2c2e34b85550a1e473497b917516322d0c3278b4d16160aec8c54b4d8cfa4c845a651758d2e1a6c2aa850f239a4bdc8ba8d430c9e4bf415e8cdd0cfa3534990c47123894bf68c284751aa945d634b869b0a260b048ba918b8d2e1a6c8c95175a17a098c8284f4ba316460c8ba836506da0ed48be8f4b1fae3e7a97bc5110aaa156497b92fd089e374297ed2fd1b193d0e7a184391e954bf623a8df0a5ef1a5c34d85551abe2d6c2899185058209d4664526da4da3d52976d2ed1e5206547a652ed903e516293fd27f153e0fe4556527f880e10046b651c3a386473a931c1a1214944a601f819524fe44a43b2843924c60cda93fc161032a0974894514ba29611e2936d0cb034245da436c073233246ec91b803f087221b419b523f880a102c54b523780e646ec12e917ea24f463c8778195224d48ce40f921d8cfa4b7a23ec43908f948468c290e503423d8a900d21d066d470e8e184392349456e88a84ce81ff0b7416c855907ce03fc116867d103d455e178858525f9451617a84c7100e204c8ed871d0da60c5432e82b90d4543ee12285f326413e9e17a85851f4e4e2a858c6050e36203284ac47309910836376820ca073167419850098b5e1b3a7fdc2c728ad3fc618292009ebf07049b74f5185fe4aaa79cc03b25ed1e3e06694808bdb17b4a1e429d806201ca056c19f015909f63c7827c81ab035414e4099a8fe026279bc2f51fe12cfe17b90b08e8f0c6c3a34a19894a48da467c8cf0989196e9c5865a905714441bf834c8e6b050c39a47019ea20d9c7af46c585f61afa309c4a30942269a305d0950721177e34a86a28b4f0b2c13a446b9e6e065c87d43f5818a483a1f7c7bb145d027e6038c292076307a03bc49509360fd2027c46b0246013c3128077082a019c42786a30c3e0bf4908404f80ee0bf4027806707de1854310882b0256078c04f812309ca01b4a2644e585fa40e21f7c3ef00ee013c235812309ca182c8ab44e585fa20ac318806d025607c49dd446b80ee019c165900887df01dc02780670c1e20ac29786270c32183c2d381df242a1bdc34e933880ef1b149f786c5009e019c919846b0b86182c30985e70bbe185438086f3024601dc9b983ef0226045491f84e514323ce48a243ef8bbe01b41b0407787220d441f783eb00ee12d48ad83da8e033fec235d2330d8a4bb493f862b24da048c380846b0d451c06091824f103e213c2728b3f0e0149b6362927f0826019c93653539fa2131a936c2ff24921bdc09184b70256007400c942f24da046293fc6c5009e49fc4159352a73b14f427b527f809e4bb491986c50246213c351927ea6cf128c2508d9aa5db48cc027841510560e441a986c505fe04ac841807706764bb29a1cc4d08de315a985cd4708de3542928cb9120762eaa03bc07704e948ce362804f00ce183c31284dd1056186417f923324a14bb699c81df828e077a919c69727be4d0a87ed33f06c1420e1e9908283bf0b9c12281de8d8b0b2c362804f00ce1bdca45861f0c16476407d849107e91b163628ffb8c1643f2362c04f00ce1b14310862b10564942362d0fd0c3e186402780670dee16a47fd8301211a20ac16292df02564b44a4b8ce50d893fee2d483531ff543f603392328d8b0b1496f86c5108a30ac87e928f89461284598527f9056019c928d2150ded455e17e859b0eda09cc0b29156a48b0dbc8954b3f967e2c8c2378b24967f11d42398b3ea28b2cbc23a8b4893fb27f41a445b382ca146a0dec4f7037a16ca7fdc3910602494403b801b2742491a7d8cfb1098d233e46788069e7338ec6728fb6943345148a98f391ff60dd406b8a18a2b7) (ReplayFast.packedGroup 6 0x5e646588cd057623220a6c195220d020634b869b1d8a02040a683871e99053634d83e101020dfc42740ff80624b2a04ac1e31eed020634d869722721a5c34d9177230a464c07f8f4d266a1f1c3948033012a05e48bf814d20fa0154042808101ae03648068fa11faa44340cb90bd03c64ee20a6c6970d3605e48bf9177230a464c07f8f4d266a1f1c3948033012a213c2ad9223221a015c0a6919107e6403406b8080829b015c8bb918523264cd43e1922b0f7a47cc5858527029a42f40fb824f000a41420fbd17f230a2c2c8bb8721293607947d083d9089e463c1d785fd1b3105e6049852d0c520e0c2b0414d832e13440c081c503fe08ca07fc0950d2e1a6c8c28b0b22ee464c049852d227203fc814917e81ff1b5c23c85090fe2489c197929b075a0ebc01f918f1f424b4485e40958d361a5c8bb9185012614b41b1836522fe409489c409381fe03a404980951602144428985590d3614b434b884f04da053433e944f02f20d94039803f03ee13c40ac91ba83ef025407f86970d36144458080930ab2213c0a680e904da19f4296944f02f20d948bf4179a0fe44440bc828122ed05e68cc8405161105360a689a101d1053604985110a1e144c34d869702f21e7c3b081f7231e43bc8d2814d239d07de07486970d3613e42898511012a024c07f81790f3e1d848a18365215a00fc0ae815f1f323f5c91b41798a5a03a4136867d289e156442780930a261a6c34b910720f644e4856916d0502097416140ff8d2e457429680e904da19f4a278559109e024c04a8b010a22143c2aa85130d3608dc11c821d01fe00ac02183d903ee05e48bc41f788120fec50d417980e646bc8408f2b2225053601f827881d3144434b80e9233e1a5c0748f630d2e1a6c2ac80e9230a024c289803321ca47140ac827b163103a604980951602144428785130ab213e434d869701d205340bc8f711e523d3401f843904ba456c13c41798d2e1a6c27c85590a26144458080950126143c0748f55029b0db486591a722ee00c412e815f02b21d7c3b1827b23e6214c32a84d7109e4b7c888906920fd03f688a815e81d303a47b6836d234903a6074836d22ee469c865884f006241fc0ac827b05024b7c88840e98b0a160c7948f711eaa10e4807803f2401024e04a85110a26156434d852d0d2e024c074926d24220db49768f290cfa0654a2c806f1f6903a634b80fd0126144c29690e5032a03a489040fd81261444289852d0d2e03f4865819501d2444207ec0fd160205342c285830126025428885130ab213e434d852d0d2e0d94436826d0cfa513c8949099109e3f5c1f383e509b63e1c7ee906f00ba43cc01c8281040a149c19b92070309053628785130d3614b434b912701d301840bc8fb4812703f404a85110d361a5c8c2917706da3d3404a86970d36143c8c2851122ee0d9418d86ab1602144c2ac84f921e245fc85e918f23260f9c427826d1fae04e401f85830af2161435d86b9201a41f41f2867d1f420cdc02c809323224b7c3de86ff221a1e4407480e7040a1ddc3b940fd81fa025434d869703ee05341488f4d00fa2a4a148c14d03ee03f404a85130d361a5c90884711ab1053607e81f7029a11f4148447188e635442d3867d191e0af467042918aaa08e4288850f052234ec23883d900860872238c55510a90a4604a85110a1e144c34d8f4b089e2b7c6a38c8f05220c8c131904a829b1a6c34b913903ee03f404a85110a1e144c34d869722ba05345d9876d191e0af4670867d1aa211c42278d46829b144c28880950d2e03f40fb915d08ee053423ecadf191e0af467081798cfa09b20a6c5110a263c740bc814c88ef06841b6909c83ef03f4289869b0d2e11f42ca81f722720b042d38b8c83ef165404a85110a1e144c34d869703ee194c23b8fd723d111de28785950a261a6c3b6847d01fa025428884f90d2e0b0415f8c7d0cfa32ec856916d228645740d0843902c211cc7a084770ec5194e8a1915d06ca45422cac65301fa025458085110a261a6c2ca9455089e32cc160844f157a1024039917d0fe7098c82645958d2e1554580809501fa194c2ca87f28ca71a5c34d851101fa194c87882c1057e0254288869b0d2e515463e867d197611c48cf8b4d23892b7e289869b04e9194e34b869b0a26144404a847d09f2194c4d0c5550472215607f82368fe701e456740ff8372143c2898fd707ca03fc0fd4161807e058223bc7f308ee1b5e228826c8ca749b4908836d1e523d347b8803f0582133c88a81608b2b101423a91b288fb15542898697038a11f42ca8239029b025458085110a1e144c2ac84f90d361a5c0a6913324c6065479e9101243a09b20a6c14d0296161c0e688550ca61b5c8a1836522b91b5e8a686d7227521568f481a11e6a3cfc36bc33710aa133a329c65322563e440ca804303d243e2329c3370f86214c2678fd71f2d165611c90ac89b7432c87a843921c911f628885550d2e11f48ae916d0872450a23ec1c5047105e679a84391e7d054689b8439225503f628786972399025628785590d2e025407e91cd1a5903f604a8b010a22143c2ac869702a22cb410f8ff1294a2c8c56f80fd1641054634b869b0ab2144c2878511160202540bc82c1217a1a5c34d84f90ab2144c2aa850f0a222c0404a817909b60b048c281510a221a6c34b919308fa)))) (q (q (ReplayFast.packedGroup 6 0x3b6c27f81fd01823b7c3d187be8183030475b8adf1db60ed476484ff03fa1ad435885351c5a03b42fc85f71d46078c10b8e2b1d1a1e443b140ed95be3b6c0608eb71c5a3b8476481fd0a96208c913807f1ca1030656f8edb1dc20ed40e28ec903fa1aa40608e8d25be01bc13d82a11dc603b476f883f1d4503b6290863b09fe0c6c2b585fb0f7e208c410882f244e4b4c96b879f0b2204f4003813f0cd60eac1d986bb01da0cd2060cee1076a030476447a39046489c3b18c9f1c5503063d1816715be3b6c27f81fd05d6126c17484990282394403f922710461efc1e88edf033e3a8c70a83f303c6018c05080c08f472b7c76d8523027613fc18d81fd0d6a126c3598495091e050480c84f71dc6394429a863b00fe475c76f43b595be3b6c1b181fd0f4638ac7128edd1dc23b2427f8763244e208c1da8eb70f7e3b7c5988e2d834e06747518e151ef23a32712c6b50d5e4e6a1dacec9076a3894764848f0d5e126476c844708723672712cec909fe1d8c91388230f7e3b7c1da848f09323b9471286991dc63b6422385210872150c2c28bbc9c4b2f142c28ea30c2a36ca3d1cadf1db63b241b181fd25a2170476e824f1dc23894728843f00fe1e8c26b87c30c76214c7718ee5099e1a642c1858517892cc67708ec9091e1abc24c8ed9088e10e45988ae30b1a2d1a26bc4ff00fe1e8c91384d7042538962e08cf185be0ba41394ced96fe3a8a64fc1e31d4532760908ec498eb078c11c4c718d6a1abca674b7f8d6a1abc28b81e50b7d2d3677492d11c591d8e01c876296330eb41d78b0b9cae4b447124b018872396246dcf791d41215646d934f1685185e30b86d68a771acc358853b05421a32419cb2d1646193c57c48258cc24b4a3cec6af0d621be236bc6b50d62085ca2e43e387c6386a35cc11f1c45195675e81a71c3515e677986231d51151676b8ef1257e3c3a1f1c6231c1d0d8e24d848f07ae4b441ea41fd86c607f481b83e283fb07f456f85791d9a0d8c28ec4d5102a126492741fd8af20d8c1ba83770caa14742a0819f1d961ad424d8495091e05047bb851903fa11e440a84d5038a21dc80c824f0a6a0e9421686b91d323a549338e97106618ec96d451d82823b2c7bb851908f220540e288770a3a14d41d2879d1dd611e428e85190dae151427885f910aa436c77446d7902a0e947bb81c51046208441791f30e5a1b5c3cfc56b0bf6164a36bc6d71dba436c75146d7a5c21b5a3cec6b91d2a15ac2fd882509e119562bc879d1d950a0e1418b0c87c72b7c70c83e309fa387a1f1cadf1c321ef432a84df0af2384c1b184d5085a07f412783e31066214c32c8e1e8cab05042bc8e130a3221dc706813b08f214d470e8495091e1ad424d90191c4214741b18adf1c321e7c70a92e107c6386c418856b0fa218ec70f43e388f214d470e8815074a3ddc0e2851915be386417582df25c20f8c0fc8e1b0caa499a2bcc57906d60dbc1b190371c2d15e656f83630af240dc70c4adf8282144c3b949a187ce3902464c03320c121de35a86b32739163e417934f0b1d21b6252914490ab1ad43578eab25e23a8a3f8c6b30d6214ec34547c78d661ac487647bd9c2a1e7e1b88e168f3b13ec27e8eff25c23b823b6c52300ae1db475047658eca15223c8c87707a11dde6768d2a8ee71ad435994a08ca701240f192528c47188c32942a385464af23b6c76509fe15223b2c829250e16523b1c3b520211c861bb8e8e8daf0f9c71f46b99d1a3a2c9708e928d37185474d46538d6a1abc32944d18a6a11e426846558d6a1abc2fc85fb1c36194e0f2946e8c230f9470e459586de4a322bcc36d1dcd13c627d85fb0a89134e3338ec31d320a04734436789a63b2c1b38ed889b70dc475344d386d60dc476444d187ca3b2223ec5351d5911e635a86b30282146427b44778a0610e41d6832e88e30ffc2c18a1888cb119456a858d155911962c3858515610f8621c85090cb10f462918548879f148c90c43878b923eda1c1c40b018a0cda1bfc2fb0b0a286219bc4a526110a761848f2483ef0e6c938403b81ca00ec07b873d079e47cc3b284d302bd025604a81f7008e1a6c1b192ac852351640cd81951e5107de04a801b012614b41b1856101021a6c34b81f7053a0114136866f0cfa11942ec883b09ee0a4430e85ed00290a4613a844f22a2450c1b18365238a415c8728b1904ba10fc63a41f786c648cc04a829106c6011401581f6858710f457e41f7812614b42b0862901021a5c427916d220e42b483d828103ed0a46049852d06c61584314869705210256049852d06c6158434b821d012a0a7431482918522450c1b6915c8523024c29685610c520a4214ec29d1eaa3d8c1b28f5c853b0a741b9836d23310a768cf83692365025634b852d0126020410e83630ac20d341a584ad05863d8c8e28ef11c72213c890908503360a0419b829d07ee48b48ae809521ca00c40ac43378c3a4572161c363043a0b0c1b9829d853a024c1a5852d0ac21a5c2099150853b024c1a6834b095a14b42b080810d361a5c1e8861d1dca46ec916884f1c720254278911f053a01cc0cd81588587024c1a6834b095a14b42b080810d2e3dc47118e39109e3cc478c805d05020a441e8829b0c2248b47b780950a4e3ca412e819505861e7495942918d2e3d02119c8d7272a25e20fbc19502b1) (q (ReplayFast.packedGroup 6 0x1fc56f8007000607f406a8ecd006614141d690110f821f7c06c86af0d62103c2fc86f91df5036656f800700060fdc1b180d701b238f43298e2e81ab01fc003800307ee0d8c0fe86b50d62180427d80d51d16067c964817d104207fc8f9816b076238a47d6865309c638dc3968ed10bee185476b416b95be001c038800307ee0d8c0fe819281ab000c03f8601000e0fdc1b181fd075a2324913882325923a5c06a84cf1d1d035628f83b51d2901fe56f800700060fdc1b181fd00fe03547678ef300660ebc7188eff02d63a4c291819f00ae3aac3298e3f01ae020c943882921a905ae06a816b1dfa01bc41f8eaa82d7035475580d5000605ac749870b0b860fdc03b416b81aa000c03f8ecf075e38c456f8ef3000e00cc1fb836303fa067c0c88e3f0ca63aaa06ac07f00060fdc1b192d116fe03541d78e2681ab000c1fb8363058501fe003807115be000c1fb839115be001c00183f706c607f424d8b2100fe2dfc779819f1d261c2c29e806f107e085487e407f95be001c0a08ea91d56067c28b88771d0d00e62fe9266800f2b7c00183f706c6001c03f80391c362dfc707403983de11dc75581ef07c611dc01c8e3101aa3bf477f84ff00c6011400181fd107e078c749816b065e093c26b8b1881ab17e463a8eaa807307bc1f184771dd21ad477e85351dfe10e4a3184ff00c6000c1fb836303fa1ac401c83af10ca489c411847d0bf217dc75583f303fe20fc71f8e9300b6035223ec1fd0a86148c2688e9288ef000c1fb83630d6a1acc0a0851716fe11f427b43e38d6a1acc0a08ecf1da2145c1c2c53509ed07be00183f706c607bc76782c396fe3a820f7c51f000617fc0fe84ff0a86208c9138865058607bc58542c3893612542478499169901fe003800307ee0d8c7798b7f1d51001e00181fd000e01fc1618ecd1dee3b9c23b87c32456046c0908e631caa3aec12f92ee85870e147688ed3091e1264765844711b63a2c0908eb5033a3ad416f82e91c9e09cc12f82c2870b000c03183f707c61c2c1c28545907e01de10a8076870b3abc1f18499091e111c00183ad0c0215dc1fb83630a8a18c41c28eea8a8b134421f84391ca5134638585e71b310f8e00181fd07c63a1c2918eaf1d4e133e268847687c707f41f18e950236048473388111d7d0f8e00183ad0c0213ec1fb8363065e0ed674b848f0932111c74784390d363662197c523000607f4197908f20010cbe0fe803d211e07f41978b011ca501fe003800307ee0d8c0fe8e191c3a384c1d68e1f076a3dd4411922700fd0ed670c85230a423834710806f107e1f8c9c7819387222c82003c00303fa001c70c8e130a3e383c0c98e0309a221920c9c0030b860fdc1b1865300ed001e1f1851f09f6000c2fe856b07ee0d8c0fe83b5000e1efc4118821105e20dc0c98e370ca638a41d89267038a40bc2e841938ba207fc102870b1d15001e0fe800307c6147c26781fd0006001c0c9922703de39620c9c19308ed001e00183ad0a3e13ec0fe8eed000e0cbc268d227099d001e1d6831b0a3e13ec2fe856b03fa1efc41192270b1e001c83043b58bfa170c2bb83f7091e126475086311d5e0eb41da8ea6899f208c7ba43e39dee000c76683ad0a0a01142fe83f706c607f424784991dce111c21c84770f821f0c418885324ce07140b5824f0cb21ac421c8d9f0d5e367431d8c991a610ed6223838588723662076c69d0abd0306315879c800703b40018adf01821abc3588efb042718ac37c40ed95be3aa4001c00301da134476840ed8006030407683850c2103b600180c101da0f9478282130bf21e747844213876a3a542918212876b4b7c1508f070a42084e8618eea82fb067c02b83ce81db000c06083e51d7e069c35786b101da17e437c8f0881db07f47758f0502fa4cd2001c0c1000617ec28f838501da3a847078ea721863aba076c0c101da0e1428f80030bf6084c1da922707c6000c27d81fd099e069c2a38829250e3b4c27d81fd0ec607f401992e3074a069c2ca80531c66194c72044cf9d6a3ae40f78e4c87c7030400180ed0bf6147c1c28213076a489c2b581fd07c63ad499a8eb887c713ec29f86af034e0f8c5ad8b5d0c561a9a1f1c499091e111c91385450c56237c42a43b58a3e17ec2b584fb03fa208c41c85472592069c2a58e888427000c27d81fd0426384c00184fb03fa123c24c9227228e1d8c70181e30b82385c1278e1f0872133c223832f0b1a388c3158bce81db0e1428f80030bf615ac0fe83b51046208491391f3106e0f8c2a580ed1c26387c03fc07f1c0d152e3f7870a81db489c0fe80ed0e5a3a2c74b807f1c9103b6001851f03fa2684076813b033e015c959827b244e147c2fd856b0a961f1c34c85448a9713ec29f854b0c764b4c47088df0af318ac34f454b87ce390a1f1c1fd1c1e0eac743819f0ed90ed600184fb03fa150a1d9d2c91d0d064e91388230f7d03b61f38e3480072b7c2bc83e501da188c7678efd0a3e000c7678ee90326395a001c623070a386c01981fd0caa067c749853d25be1d0c13d82a11cca3bfc0018ee908aa1f72076c2eb05ca0ecc0768e87033e0f8c1c2c385206d0ece75083b309fe07f4756851f0a910ece0fe8823244e3aac9688e2700724b8c1d28c710c3e3aca1d5c2eb05ca03b6920870a81830d8c0608ced1db903061da8ec915be) (ReplayFast.packedGroup 6 0x604040808501fe02bc00186a91c1e38547068e1d1c16148c2ff8501033207bc41188210ec247cc41b805b1c0a01a401b80a30586000402e815f0ffe38244278e2100ea09b40bf407585ee003409d817b047a01d441285ce80eb15bc2b580748587000c70581990a4607bc4118761006e01a428083cf04db07fc92a42058d321f1a01bc0031c161ad424d848f0d5e380c01b815d0ffe386c0e28621109a16e202dc20500b60f3a0c8c08504da021404080ff015e3bd40018e7b1db63a440cb81810062064415c93b1162106060428180856f536c3d840af815e3aa475184db015e3aa40018e6f0a023a1c0cc85230a923abc41187611e72392a057c6af0d62185437a86990242445c05742838006140427e8e80815f000c35a86b10a6a17dc0ff8181015e0a0c7108e0b1c0a3834290850100b6066439342838506140401881a50586208415b91f31efe3a32161c3d10a92148474c42b7904220a48f992871efe020c71a4283800639b47408e83033e3dfc81e933a815f000c73d8edb1d223be471e852900b638640cb80d7015d06060c08edb1dce0dcc136c1211c310606090811f8f7a0dd41bb8ed881ff01bc40f849509324a643f1846c80ef01dc38540fd891e12642a6408581020214297869d0936123c24c92dd0aca4aec22383d50c4e3a9c7518eab1d423abc1d68365087235a2057c0af01fd0216312879c810303f40018e85092a12640408085023e3bec0cc8e9b103e4a64236411f9cb6020478880031d0a0b7c24786af05d212642978f0f04ee098c08f8ed7089a10fc65989370ee6143c7818ef102c318ec28583e11962215c2aa8713195e16140b0411f9cb6000c7428f0f04c60ba416f82770d6a1acc24784990a2213dc778844b087a24da042cef101023c4424a82e505d212640428ed7023e39ac2368455103e3a6c15b828b19ce0dac1b68efb04da388a08fc0851dae03f408f836d0d71047e0428ed7091e1264787844708722c8a042c081010a14f42978efb0302047c1bb811b1c45047e04080850a7a14bc0c08e9b0506047c71141819e223bec74d8e6b08aa0a2c3a68e5a810b020478880031d0a125424c80851df614040c092a7104247cc1618e6b08da4a2c40f8e9a85870204042818101fa047c71182830e863a6a141c0031d0a3c4477d8501254e00c4414928725cd047e08f80fc8303020478880851df6148407e849509320ddc1b88e231dca018c1f2838b07ce0d847848f031c8a11b4278929910423a6c8f9820500b60602042c6b50d66144488d84f706c2006c1a6848f23d5020607e82b90d661ac429c884f1cd6021477d80810a76236c3458e9b08a2017414192dd04f63bc40018e851dae14343a38e5a850703f415c80851df6020429d8e9b1de2000c7428283032e4b747118eb31dae0b0c42a428381fa0ae40428efb01023bc40018e8505be123c174849925ba3b5c2238f0f1cb609dc1c792f4810b03f404281211c45021607e8ef1109e39ac0018e8500620ddc0d28055010a4a1c414850107a23a6c03787e281fb000c7428ec51192388c0d088df01fa3bec28082830f8e213c7788e6b06ee015497992331d350a0e07e8f110d4a237c46492df1d8a000c7428e2303420a0c74d40fd9d8a000c74288c91c46068416f82e91de223847888f0f04e21a8412e863b12861dbc07e8e9b1dae144443b48e191be3b140018e850d6a1acc16f82e90a5a236c049809509ee3c3c138825d1261237e4648e2300063a147628031034209ec0ac8f0e91b71acc35893189193018c16f848f1fb604aa432c2df091e5224095485586ca3b92429c40b1f8903a62b2852d01d21582426c5bd0a2a0f5a425c14b03a520fe84186ce905f145c8844811858a419a3f7c4551fcd00fe09c850d007e41ca3f4c40b00451f7e37986cc8fbb4a540e186fa8f87102c26447c1a00653d48b547bf894a1b123c8c84b0f22065479647a3800639e473984391d011e7e38a86c08ec70bac3b1446b88d601ca3c8d0f7033244c20a7c14f0da91db685884c88ec7000c0fa472da3a646821c7c439071d1aee81981328d370bd486b447f85760bc49b0445d88fe117232ac4a505ea3f9a329d27f07fe48fa275c2c909d518c626186238fae2032308c14b01211506186854087830f0418a460180ce47e22f0c6ef286d16562d491cc8b23474431086ce8b1f16ac937454b8b5249ba2a3c3050fd115163d893268a870c241648239292115062f282288a3b16ac2f04505860e04aa27fc4b31e2913ae120830b28e5135e37d8078830b14a40c244d185ea3faa267c2f9109911f620584c688f321ac83544779012103e8f3906a87c70b0418c43b588023f121d9c30b1ff50ec62378fe6875f1004263438f8876416a1b1c4bb09390cd62e190fc865f04f409f877885870e3c314856483fb138c27585ba81fb142c01f80fd07c1020e02980d706ea020a0c9c055032507be2808546832700c4951417d828613da0b5c2fb0b0a129436040d996aa37bc2a08d8481ab00fc19a407f9d0e067474f4007880236ca001c00308f20d4c28e800380060fdc06a870b00de151456f8ea90282035443b84f925be01fc56f800700e2000c1fb836303fa180475083ad1192489c4118193271e0a8475885210a85035606a8ea1000601fc0fe800715be035475486011192489c41183b281ab))) (q (ReplayFast.packedGroup 6 0x147c93484f0806f0dc41bb8075010a047c01b8ea2810b0f9470e803b1d5901d60a188770a2a0ddc03a8e1b00763aaa03ac51f06e20ddc03f808300060ba416f827109fa1abc03a811f1c16068c12e84f110461d840ae815b1c06071470783cb0c56021203ac03b00ea3a8a03fc07f00763a7a041ceed06e2020c70f8ee100eb0eac01dc6af0d62084c01b402d8012000403a8089007601fc0168e1f01070ddc776407f9d720ddc708403b8e423832016c00305d20b7c138803b05ca00b4705825d0106213c1568e0905022bda016c00305d20b7c138803b06ee39e4018802d04f203043af884f23e639d4730407580ea020403f86150c56188400482eb09360b94247808906ce011c9fa822d01fa08c405c83da81130004004803b00060b7c174826f00ba2be201dc003011200ec73840898006068c0ce8e6c80ff046c0008003001201fc16f82e50d5e1ac417482ad015e2c0c5968b2f01122c4432e86d305ea09c44408af90e3a52f2057c00100120b9417482ad000601fc16f826f1d3e3a9c7438e4b1cbe535c239852324f902b65af903b161902263588b2f05ca0ba41568b03092a126423684d3164901d63ce80808077068c0cc8e888013000402e8008805b3ae412e8eec801300b4004848f093200ec288804700e901de9fa8090807700b4040803b0c4e00242b286970002219403b829b0932123c223800305d20b7c138849b0d5e1ac4056808880ef0ba417282af00060b7c13887a3015e030421c8ec11d2e01dc78540c185d20b941578eb91d1e01dc77740af85d20b941578eb51d1601dc76a40ad995e32cc2c18ca104260f52044c499091e111c00182e905be09c47748ebd1d9e3bfc73e8e930872065457e4085810a02245c08583171102262c68585194902166548b8d0b0e3322004c02d010200ec313800100060b7c24786af05d212640048e111c16385c0748e2104e2387c12e80830a624b042b08e1b0a22111c709843902c232ca041ce210006382c70882e505d238341578077832a4a7a004c02d00760204000800880eb112c1a640098c4e00241fb807500ee0dcc1b485d31d9501de00182e905be09c424d848f0932174c14d844707aa020c0d081971d121b5c03b40838d5e2ca459688331642160c77f4075800639e41b983f70006126c24784990ba60a6c2238e730f460f5473e83ad1ad1002600186af0d62002410980728013189c2e980090d5e1ac40d082131d6d002600182e905be09c435786b10106084c76c8ee100123b2201dc02d007602040008cf1091e126403a80850a22111c7538eaf00b6383c750843906da3252041c499091e111c3578ec1010620ca042c69719e20b94174877302860abc0a18e9f28c205e203ac08100021264678848f00ea144422385650c4a3a9c7578ea300b63a84707843906e63252041ceb91d6a0db470840758ee613bc2b1405b80063a7c737825d1d5d00ee016800101020b94174811b00b6010c0f482ad0076017424c849508da000c17482df04de3a7c75382e505d20ab472f8eb1050a115463b405d800601747388e8104be391a02ed01f04ba098c72640578a1e015a02dc48f243d015e30c85b880771a5c46d402d9d52000c73d80011d7602040168e19034200c401d8e9100ae016c77c808900ba1daa02dce91000639ec0188ebb0342213c731828102b23bda01dc0031cf638640188ebb034200ec731805b03261c8c02ec76104f23bda02dce1901823b6c1b98ee68077050c0018e7b1c3200c475d81a102720b7c174884f10ee3be427c8ee700760db41b98ecd1db6145430b82711dee1a8c7798ef504ba09e431d89450a4a15ac950403b9d76000c73d82df05d209c477b86a304ba326a016c0031cf6000475d80810182046c72a8e6304b600b401bcf7900ed00b67488195007500060168085010200040608ea8805b00040408037005a3a1c02d82eb092a0b9424c881f08da490414f8f2080b71a6429d402d805a04e414186b10a4606640908e0f24921a647578eb11d4e18ec1bb88d1165e1524411882125a647cc1f28f7f0b963ab201bc08101820002016c003018239ba000c1910506000404080ff010a02bc0c0819100b600dc02e805704f6000c03a83d110524a1c102802d1d0501d60c8808101fe021405781810002016c01b805d00ea208c1e84075815a020c0c8808101fe021405781810002016c01b805d0a4604ec3b0807525a502b607f81810322000402d88d08107020407f8085015e06040c8800100b600dc02e82870a460ae435486af0d6218ec33085491b2620848f98f051a5e3dfc10082f5202a0c4a03ac08101fe021405781810322000402d803700ba1ac4597852300061aa42a48821105247cc9438f7f0b9606d476f8e7f0062057c3ff808305ee02b202ec27b00b6000c35786b11cda3a3474a8e87027214042ff805d0a3e07bc0068823040a3a6403a92d30ad63a4c31086f880eb18ec74b405b8006067c0d28e6c806f00040c881810102021407f80af000600dc73f8e950a02015c0c14037800206440c0808100061abc358851f00ea015c02d92b3006e47cc73780731d0620842ff869925921bd43108e7c80eb0644000818101fe3a3402e8055023a397202ec0031cda00c428f85ff251207ba02dc51f0006015c95991f310424cec74080378a02060a000c1210322) (q (ReplayFast.packedGroup 6 0x8cc18284f309de050c0a0825b07560b0c184843101be24f44bc89ff12b601e417882bb2076479418c89d9017a1ebc25c91df23b64ccc28284970436063a218c2050466050418282c304b614e4218896d132225344bf84a3265e40ec9a98fb11f6e201c4ba81010cba170c8ef8133017a1af2218c23304b6050418282c30a7208142a684c70a6a204c21884e48a9b08cc12d820509e613bc27484f50946184c2e7925d06a2442a29ac4c710261c744038fc506320bc44a4932512550eae119825b040a0c140a28141061e14d42d581fb01460eac1ef891f1216244c29e890687bf15342f783df12d917be298941905e21a2a2a6c93d29d225e229ac20509e613bc27484f50a9a14d448f89ff28964f5a29ac23304b614d40ce4563818a4c2229ac53901460eac29889131246241c251851185e2214a1d5c2c509c9081611983050d5e05140a382ed096e096c28891cd0b56081478a83ab033a02243098539061a53340a180a329da14d48a883e50f82241c1e7c2f11f8908160a2814705da0c3427984e9079e081229ac53112151446119830504b60514357814705da0c3437786ed033a0f3e051853513e90a7e2f7831884b70c140a281410b6a02e40fd414d82860504a328121029908ce00d8025033a02ec1cd8127024a13bc27482330d9a16a4379841320460f3c14f87f704b6158a14fc19d0036009405d8233079e04943668127053e183c0a181410ba61ad214fc4f309de13a427a94fb053d0f3e00d8025033a02ec09286cd055a049c0108615053e0864068429f8b52104c811839b09de008487e825b891e20fa119c239003600940ce82ad01761abc0a1814104b60c2418682330ba6235c46688c511ba232c47282f310a640ec25088d525f6234a119c01b004a0674156825b061a0c2405d84ef09d2158420882331196239481d835111a908ce27784e90abe050c0a082330a22050430b8385225a40fc84d91370816098c4a0423389de13a42af814101be23dc49e80890466052c34e909a84b7006c012819d055a02ec093812509e613bc27481430282533435484bd0bee0c3c35a85d30abe158416484110c2e08742358fcf079e0a7c205825b123e17244ff46a98036009405d839b055a13cc27791d10d9e0f3435446b5919a2314a1d88c68d53446498146978942131a2c8c307096e1642345c93d080224ca1c2c385125a0afc4954617828e050495745f1a72e3fd22f7c9610576250a2e9d4970f21173e4a789c5207626b2141c143028a0a0a2dcc0bd23e11536485889912fe512c4c84549917a22cc17a8fc708e20fdc42c88a08a7b0bc40c0453b87ee216429c45358a6a22e429cc401081626e229ac8b9124a14c69b580c5206514a623781d68a470afc18a436785920d9a290c2c9055d147641c85d08a231a7409094648a170b2c350450582664ed436a4501894a131227ec4a500c9136e00092fa89a70c340a181452561126e131903e892b0bec238408d8516023487b414d82860504856814d2271124e17d8585080a286212dd0a7208a096c89a448f882e4e4a242c6d50bfa131a223c4471e3911968549103032e3cfa226c697055d111e0cd908a87c3426c799819721ed0f5e4b188e726ea253a1e8c2bb06310f3e45980c512450ede36680ba875713cc27482d5043e0c142dd438f80fa42ea1c2c2bd058225321b3c11525b10b9625d94c6858708bc28e42ad8d5e0c1c905429f818a241a14dc6871fed0a1e06293b085070c241164281857637ca13cc59704f21ba4244849324520b742ba427985b20b8c914848d0ae9002e656800a81831a0c060413b861206e4114830305da091c124813b016202d4014426d8bca1baa12fc465146628ec2c18a3e844708a48848222840b4db409584b70b6d07be22788150b4d07a635584a90f4d07061dc8485088506d60e0903882b3056453e415d896e04aa0acc1591a2e05740cec4b70a09056666e81591a1d05766878cdd14fa057468b815985ea12947e381811fce101c67b8ceb26aa0564680415d94fa343c092812719ba257c0ae8b9d26da02d467b84a308020604263930905e2204c0628c7b0e3a304418c82b9242a064e2d881eb03e243ec137415fa796522a0aec6af14fa337468782f327161edc3ec818119ee057497d815f1a1633ac0c8c4730307101c264418189460ed20bfc4a30b1a05e20bdc6830cfe13da0bcc2f52799058618384b7242d057e1cd8411067251b42ce84b70d5e0c1c804895f02be1244a5d415f83ee1084387415d9a0239dc5ce84a105e63f9c0acc46f08ea0564685415b89421c54835415986a233aa09dc1b90446482441781f2823f06e405880cd21b903fe2bb8fc081fb4ccc09986d5092e02f42f840e9820221a206ac623076d030625d86e2815f17bc9ee408d850a0a04882408980f222ba042c08d259d020e36584890dce482c974403b8a1a00ec82080d4810315c41c2407f8942131203ac33d016e0f5a02ec04f0df500de7e884c2805b069496890a0801312943cf4001805a002429f8001006e48cc3514037800200dc00182e905be09c402e8c9a807700c49664037805a0024040803700ea0ddc1b58e1300763a8203acecb06de021470b403781020004004802d00fe020c0a1803710ee14547748075010b00ec7534075800639e40d1811f1c2e0f940188eeb04f2) (ReplayFast.packedGroup 6 0x23c2b0838e832b050c0ca4433917a182c4c588ff03b6102c8f28fc503024e2c05e84a113821ebc3db89d123be476c3ec8131099210cc50884db0da611544f244338286051418684328757152444c85fd01121524252840b04720c0c263880923ce0eac2c1936d12d917f62a4897e832b1d840ca8e9a8a93022401381ff0bfa1ac42a445fd85ea12942fe88c110a628222fec2f5062e1ebc8ed84a502f2019428181371f8a1b54369856b0bfa149431d88870e81022604483b70df216b635880270a930c343058238832b06540cb884e8a7713d427484f309de53ec2d688291f8e14ec2a4482992fe22641c1890a8b5b22f44c5892729d2251a013c027046d164e358830b2415009e11885ad119a242c44c80270d6213cc27784e909ea53ec062859302ee2534185860b8606482a2c9c89902863fcc3158fe512f210042c9896c8b5b009c3588231076e0c0c905830b07be0bd418b87af23be16b444a9365115646e445c45ad876e08c401383030d62482c18583df05ea0c5c3d791df0b2616b49b58181122516b69b5891e87bf22f449388e312c6031415f93b0804f08c41db8027132223045088593138a27fc156c4011f8d009e1db8231004e262c2c9896d0956164c4b6890b11324dac8ef8807075e25e2013c3b70462009c15689f90b26270425183af100e477c41d42ad84421edc3ec87b123ce08c4013814702820c0c2c982ad014616b413b83df123e0ebc48945ad894a4ea2156c593105215dc1564593817216b44144027846217e40e283b7003604dc0108027004a22f4441889104421ebc3d887b723b6479c3ec88af094a1b4c7ff86d502f2131c32e85250a0618ec2e185cb0aee0fdc45c91ed105a164c1d283f9113a156c41486a3024e0484305844b01f61244981484f993a388a426c5e326f520ee45e936b124d0dfe205837e906f12943f2906a853f129403384bd053e1ec48f394e511fa16344de9407299a4812419c01b028a0084012830d119a155c0a5892c905f40ec1a889e4905305140a0830303f5209625281788d9b477c8ed81311fd21b4a1dbc6cd040a22bc25b8307025622e418382b9040a226400d80250596224c17883110f6e1f6441486f30b1e0eda366c205111222bc44c8141104a09d444982c105e20c443db87d90d9a20a6102823911664db499788a08d9b0c1c00d80250de6163c36680bb0339209610288b887c3050c0a083e090471a8c31386a0902b12cc367416382c649323ffc0e500b21bfa3f7c24721d1133603784cc8fc74bec40f47df90622142338c67104920ac23e3c42103ed1f062c69486878b12ec20f83c524b91ef635080950d4d1ece11792088f3f0c1c901471380aa4a2495342a380660a8a085c285021517be25d879e845717bc1158b3d0e262c143d98b3b0ee62bec17887bd23be476c09886d30cba52143f78b328f7b1ecc59d8713160a1dcc57d82f10e611ece11582f50f662ccc3988b3d0bde477c8ed81310fde1b4a3d9c713160a19f4a42471384562cf481d8712845708ac59d82f50f7a2cdc3789443160a1ecc40782b905762beca3881ee8f7b08ac59d82f50bde214c50d47b3820204241728b32845712bc78a86ed0d722bec16c82ef04562ccc12d93eb160917be25186171436185c25085ef14390a3e178828e8f470bc48ff475f86121d7a247c4ad091d01d625a80748f3f0454a6044f18a3e13c2266c003099909e637782788f3b12bc8f5426d861a09b23b9c301291d1d8e259900885d70b8c17542df85be1d8a2d0c5a127051dae0018e708ec3000c74241cd85ee50d20e3c1cd038d09f63db827c851f0aec147475fa8fe4ada3a3c4b91075176684689fc837b17640de474385c23c6a393c21529591c8e18594c2859f0b3ca4e435f89de0d7a390c0a9243518d616386348e2b0b2c139470f859252d2175c2eb27c91aa625d8faf036a05ea30bc4a30c2e1aa43878713a69a2cca387c5ef0d5312843548b448deb02f435ac4b9282d1aa629c8307251e1f7c2508539251e2c545a186b50dda1aa45a4944b15e239dc571823927161ebc36bd1df23b64b7c28246b58a724a3c18394a28c2f14e42518617251e0c1c35a8b3d16721ae637682d48d6b128c9478b130a72067418382050d5e127c81d8b05291e2bec17894191f822bbc22780fb23b2145424891e5017a175413f46178a7212842f783070c2e2d2481d8b07168a528c354cb490de62d0ca258af11cee2b8c2fc8b49162a1bec345c23927160b24a7c87ae8c2f14e425086170dda2d1230bc7b315c62c541799419246a2bc2309c6ef0d9917de18394788bdf14e42a6c3071f824d542278835033914e6252909111c6289c29c8b510a9a2d8481d8b0f26da2c7457482f328320c5c57a87af0f6e0c248ef91db0fb204c409986d30daa040405e865d08aa170c5ae839b20e23f2426482c9030e06241fb8725024643f412380848a9b129429c8b51144e424458e936d15d20bcca0c831715ea1ebc8ef813326ca02f458784bd282e4df229cc4a509422d1c84884db86a2136a29ac1b926f10f061e084c48a43051c0a1852089cb10049a944318d5e53421d5c14702821b0417c827712590b0e18682ec855b006c0108027004a539425284ab217d09a611e81ca81db13bc27480ec84b74b1c9b242338cba0a0210dc2bb047a09a2102c2ad040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c443d875508f753c4369427185ea1aac18f831d0f4e09c4232446b88aa3262234c4ab0b063cda232c4df09b221ec3aa87b10da604c488e8314889b1aac18f831d2656121a223c31f0212116c3f6875d26c9110622087ce854714341b682a28867479c7ff41dd83ba02ea1f0c0df159d0f7e9e9948a833746247b4819b22450f5e0dc82db048e07d43d9804900410ede3638dae82c30e6c183876302c212bc357849d0f8e06640da8423004a0514838835e875716ac37791cc871f0c7418f87a6832b0ce4a5d819508420d4c01343858ab6105c1c8434f998237243278df4869b14b42af8691204e1a3431384690dd10cb68ed91df0bce104c1cd813302621b4c05e81010cba505c99f8f891f924332177c4a3075d0a7e2d5804f23990a767a0819b220d0a46170920c85071edc3ec87af23b61294242882484ff511c3cf427188f61fd4430421d8c763dea00dc01b0d51064e00d81928017006c005408580360212040c01b010102be00d80ae82f7006c0bd413b803604ea10cc01b053906f600d81bc841b006c1064211803609fa102c01b299107b600d872283b7006ca7041c98036532a0ccc01b0be5053600d81ec828f006c3a3414580364aa20a1c01b1959050600d92e881db006c99440b9803641b202dc01b0bb5015e00d867a8053006c923402780364a02012c01b09ed0086014801b804a050c013814101da1e4400d819900b6008416c8057004a050c013814101da1e440a6814705820e14226894280b708741f0402180ae0094013814101da02e4010820511260b0484d849b226d00860128143004e050407687910172015c0108145112622f4160805b099e3f4c22788a4828b05340a286f90d62009407680270172050c2c9920b070a0c3436e86df299a14ec2f8891e828b00940a18027028203b43c8814d028a02e400d80210c4a156c047846b00b624f42038930828b22e41028025028205140a1802701da1e440a684ef09d2157c30c81f50c1e02e4924920b0dee134c18583850392247ca6685f083930c2c01284ef0286009c0a080ed0f2213a42af84d3040a05343078057053e0f7a05cc14101da084202dc027004a050c0a083e108ca09742234057804a050c013814101da1e440a6814700ae0b6418182ff11d624b40a5909b070a11344c2405781da051c13980250286009c0a080ed0f22053444c8205131602e447584f300ae0724312892d00b6052c905909b21160e140cd898506ce0c2478e94cd012107260128141028e25fc2c28271226642948b2825d125902e644c8205004a050c013814101da1e440a684f309d205142cd81f30c3202e42db40ed81da06660a3814105fe09da0cac48f092e48e2076c14d004e05040a180250242211407686250d3a13bc95d879f059a00940a686f709a6164c45c94cd024a3c4a0a6c027004a0532013c027040a2222013c8e3119a235c29c8195118a3e9c46e82f5004a050c18b87af23be476c09980bd111250644638027044d065601281790aee0c0c2cd413789464d4a094d1a10e5a46dc1b78f5c81130a4488690bd032e3d32013c5c30bc61b544724025804e022409485e7026e2644012839b0826065405e821902661dec3ad865d10fe0bbc4ba8769130a14844a6419585064cfc4a6903b12e900960138089045e04dc47588cd113206541db84f309d2050c00d8141004a16fc05d896d0b1a02a47c18fa91f1a189c0cc8fa2826f04a401380890bce076c0ca82f5045e0edc18b87af23be04dc0e482ef13d24d940998967017a0a0a177c08908260e6c01385e705de086499f413785ea0c5c3d781430036051401280bb065a529c184813707ad0cb64819375138904de8ed91df05ea1aac2fc81ff09d2050c00d8137026604c436986d50512030c05f828b0206149433082990ade174441c871726ea22142e7934d0e064b4c4d3834f014a0cb47c542ef896a13bc274801b09ea051c1a880010cd24bec092834d1f09072604484130736065411087af23b6477c0ed80270bce08bc0a18145294e04c4369830904324cfc177903b039223c2177c95b12ae115432a41c984421ebc8ed86d323be04c409987b70fb21ed43ba82f50d564c9481d82890516276446a8299094a131c41281c901ae06a20edc089004e179c0948195045e050c0a288c1111608843d787b123ce1eec450839b0826529c1848219112a4cfc81d88aa8253022401392350c42051c27786b109d213d41868669032a08bc2798129024a4c1c0ed897927b64dd44d941db8112009c0a384ef0d6213a427a830d0cd204a491a8621024a4c1c315822f0282076c44c88eb106625b4200807283b70224013814709de1ac427484f5061a19a409492350c42049498386f1032a08bc17787b123ce076c47e42ef804e051c27786b109d213d4186866905de0c5a0edc7bb137906560138089045e0edc27784e90036051401084f5028e050401288bd11c623fc0ca86b1061a27e433492350c4218ac2ab8129024a251c0a58073080e10044ce87fd138106561db8a11076e27e40138089076e262c11788ff27161ebc0a18145294e009c04483b7131608bc47f938b0f5e476c36a85c303b622f4184821912c6060481d89c128262792044c027076e13bc2748143003600840a08089075622f450288e30b5a284437c819508660c244b1882f133a) (ReplayFast.packedGroup 6 0x10041dc8623098d042e08584a50d56038c18f831d08821f2c40381e9098e226c20385b708161482220c4a50d560c7c18e87cb0f5e164c11084408b271aac252831d063e1f2c3d785930442226a2c9c6ab094a0e3c3aa831d063e1f2c3d7936b0442264c48691a3130d15be4f0846f139d14864b481951301042e071810b094a1aac232c31f063a1e9c43d85208217042c0f48976889b22b423788a6888325dc23789708217129435580e3063e0c74228856f021607a44b88475093625a44c387cb0f4e119408088070eaa417c1658123098e4dac09980850b6e243405e907083d31294226410b894a1aac008800d063e0c74453889b093607a417a84410f4e218c43d92d502161b4a2b7c41f09721294355831f063a1e9c43d87552661119625286ab063e0c743e5886b20d611344974441863e0c743d38464842b1f2c92140e381c60854220856f0b2516de44d840112dd15be32a856e8b27164c10a844101c615be35689770ade128c250896f09b625c22c9c441042a1ab407185b70b2622b44e4856f094626bc9b688f305e60c5c3db87d909921f0c20389df032a265a2c9c6ad0b2616fc2b784a309b6270a2dfc79d0b271ab42b788a708b64db447782f30b2516de35685be8b270c5c3db87d90992101c1a889948883038c4ed88b101be24fc220897b0582236227bc83d0cd511069a6897b139607a422089fa83d30c7c18e848503d21ec2220c8b101be24fc18d819d0882414c3cf90972182098c8ce4441a1061e7a10ac215088227da223c0df1161110610a8441088e28345078987269a273c2c98a030dde47342cb85a309ed164e250856f05a6214c45d4549a5f626fa27ac5dd01810f1635783c50339111e071821513c111062db89f6842b038c10a8447088226342db897a888311044f389fb269a274c250856f05a63f9a220c4410b6e22c2220c4f50b6e26d44ed80df127e1ac422092fb139513d627a85b713b513d627a85b7237227c2223c0e3042a284c2db8a00842b08548e886ed0de6111c4e389eb14161abc2a492fb13a9152650084a10ade0b4c42988c2888f1bb44c94215a4c247443768a0114160ffc2a440e381c608542c988b10bc2116c4bd84470f5e17ce06f94e7127d111e183844712ba0674458831f23be1f9c9b58459124219747fb8a0113ee49841648fc1258a53e22f0c9b50be6477c9b585e1124117ce25b831b063a1f4c30583b9077e100c2bb89f1239a1bcc4fb45e1863e1f9c29d8459285a28022c9c0e3042a0c7c18e85930bc225bc2fe8631098a17cc40389bb0f960b4c4294631888e25443b9893505e21324409871d062a0b0430b45fd881626ec93089be8be70c7c26288070fce14ec22c89c70cba1bbc81545e181c6164c10a84010a93128c18d831d0a91164e10a831b063a228c25185930a9315240ce459389460ffc45a856f088e1ab444b85e1118508562c984a70bfa164c25388b1136a25ec2f980df0c1612c410a45f38d560c6c18f831d0f9a1f5c2f983b88c17028c054812b060623e22f9c3fd13320fdc27a89f105ea1aac18f831d13ee156c9fd87cb124221ac36085770b1a23e411787f68b2722fc4e189fb0946100418d831f063a164c261880710121f9c3ea8459077219740548901060604ac25885f313a5164e4fd84a308020c6c18e8548894f129425589b488b7085c4e584a71369085e25084a3135108564e58441127d038e22d85930b6e038c9b68593117e263448082f3088e259410a86b1097a182c0fb8423042d182e358898d097a1f1ca0c89291fee4df434280272069085e4c680b7042e50644944217897a17d40a2920526f90856223896526da24044c682f3096a284ca0c8317141a24a43d787b705920c24a7c87d90d9a1c942648215042e061c12383f720e2137429645fd8d5615ba071c5930b6e274c45f844712ca12842f9865d01c61ab45098677141917ce25085bf0d5a284c262880723be4dac7fb89288b6f0c7418f86ab094a1e9c40485008b2722c44fd85b7139611042c945b793f6114418f936d12f623e417a94192716037c49087af127e477c3f3847f026204cc22c895d020202f432e8ff70b5a179c0ca881f1f911106355831b063e0c74254864f0881116e22d88b112f616dc50089f70a9639dc47c82f3207650649c5895d1242150c3d745cf847253e22dbc8b1060e184c03c86ed13ed116e22d889b0b6e15344b845b7894216dc4c989870b9e152c4c045cf8816130429d88068b6f4744376898688b7116c2a685cf0bee0c1c50594390b6d173e35685f70b7e273222dc54d0b9e116c46194391175116e18f831d08161fa4264880710261f9c38e845908b60c5c080828505a60bc43e584a1139e254c4ea84eb1271173e2e7840b0a9a39dc453888d0be312842edc2f31fcd173e2a68e770d5a1324409871d271623bc2dfc4a10add16de5078613140516b637c80788b370c1c25b883f0339164e06f893e8adf0c7c18e874a8a93028c31883b88a770c7c18e86ad0f95038e18f80e2873b0e74012452d80420d14224452189361154369450d8fb60eea071c38f01c513de0bd902a88d30c7c18e846889eb0bd4255831b063a100c2c18f8121ad13ce12082c521bd13be3608577221d13a62bb879e89a71c749c5449b863e0c74243875d0261121617a831484e31aac18f831d0f4e)) (q (ReplayFast.packedGroup 6 0xce632784fc843b0ce410e80aa886f02e43d9433984060ce421acac315160bd42388fc7104a2aa4217c3f729ed0ce6252820315160bd45cf8aa906724c2409983f923be2a6c3d78315158a0ae4a384339815612945458203173e2aa42f182f50d5602f411084fd1f8e20947f387b107ee0e9c26e87a723b210bc55a420384062b1c0558339077f1bb4562433981560ce491a8a4e8673080c56391cd0aee2a2c51b82712851080e1018ac0843b1bc45624203951628dc2528fa71586080c0bf8aa8840702ac11087af01cf477c064d317109902ae5648339149e02ac0648ac3206221fc3ec936d077d032605580c9158e163c56240c9801a02ac5648339149e1ab44548a8b04424cb417a87af0f62477c8ed81330da61b5429282030b960ee43bc863f173e2aa425594e51b06140c969885b0cd502ae5648339149e28dc0d78a8b05e61ab49c587af05320ee48ef813101ce04cc06480c723b61b5436985250c7e172c8188ac3043a2b1c562800d115249bc2a5866b0aee2aa442d80ab28510876006938b0f62479c4548ac10f7e1954412821d0b161fe21dcc6ad23be476c1448298871f06e418491fb23ba169416f818901710ce65608ac906722a2c1dc8ac7071e299417883170f6e1f6421b8ac3265e2aa49b68a8b07722b1c1c78437047228dc5328a8b05e20c5c3db87d90f5e476c3d887810f261ed43ba91df0daa0ee4563838f086e2b0c9978aa90a0a05d450f82c1029606ac2fd85ff167e3f14264854d086a2ad221bc6f315890efe554932f15810e3e53282f1062e1edc3ec8ac1060e0e3c561932f29462aa21dcca65151607fc4548ac10507003417883170f5e476c36a86d30a4a13f441282830c9619343a2433995822b2419c8ac70d5e0ee45618a8b077e28dc8fd935b14f22aa4997880710264c947ce43bf95920ce45638a8b27161ec43c08ac5096e0bfc165934b24290ee619c8ac7071f4984562433986722b0c54583858506088219cc00d094a07fc45485f9151605e403282210a061ebc8ed86d30daa18ec40b431f85d608b218ec35110310c6e7fe9337059600a433c86a081071abc78a93370602122c24485a30b2e020c0a082e10c8e1b8c2ee802884f30b2c22785a70a321a84a38814103de175c2d08f76843719e43378024842f0e6c9bb4215884a4f7a085c5d704f1038e2d886ce81ab1a1c13640118dfa01e2006c0d513ee035410b89cb001a27ec4bd8011253a24fa008c0d5088d003606a810b0a96085c4e580e309be004400684d9116201e43768a0112f6037c73b893f11f24e2c3d787b123be476c29d879302621b4c21b843508aa086c3a8410b81aa0ce406a821701c6042c4ed845b0429042e10b845b01aa0c7c18e831b0de61bb450086ad0f520e3c43f87550daa1b4c2e1865d026602f408586bc8637085c22d80d5136a0c6c29d8339a872280218dd1cd0aee0c6c18e87d3077e09c6051819c842f0354458897b042e27ec35584b101c60c6c18f831d067226d425384690c161f2c3d389f10fa61d541dc936b07fa24849c2827114010ce606a88b101be24fc4bd821713f608843d791df026204cc08080bd0672257423f934d13b50ce606a936d11f224fc4bd831b0592048c46c8fd90582052c3b590af25f6018c7dd8090842f03542a689b512f60c1c7e0857724c227c418d819d1162028c2f984030a190856356846483d30ce41c2410b8202126a06ac0e30216035410a844d03d21ab42df856f042e12842378549081610044ef854b135d085e4e486ad0bc2085c23245e18ade152c4e689c912e240eca258953123239dc16488ef0bab4e2c2e787ae8b7f038c08580d503d216fc22d850f896e1abc25c850e8b7f0854356849b071e040443d875510121b4c36a8133098e19742e180bd0b6f0fdc2c9d213267d113606a80e3089a229c23a8351113d085606a80e3042a275423a846f13460d444f5421581c6042c06a821503d11526263838f101111060458440842b12f4a1c856f042a148635784b70a1f0e6c24e842706ba11060ce83e5816602dc0104215a87215bc25b84bd0d5e085c2cd8441092e0d4486c873f042a206437186ef29e64c2210ac31b063e0c742f183e50ca63b1c10a44bf8db21b2a220d4390ade0d44220445f8a1e1e7a220d439088212f425b819d060e1b2c37786af096e12741d184190b3615bc18d865306ba008405a823922751106a1c856f097a12dc3578427021e1274236819d074205ec00c83418b621e7a0f4c9d308ea11bc4cf835113cd035608580e3088207a41a08a130d6203544e1845f25f6279a22fc0d5138611cc9aa899e81ab12c406a8a072372510c37889e712ca0c7c9b281090eae1c64a13845e81ab0ffc251831b063a03549978587101224043ea830327a20ee21a0c3071f8215dc35c92611416153406a89c683d3110408580e303d212fa06ac31b063a128c1ff80d5265d07a6290879d060e3f0435786ad096215348ec819d01f6113c41a8341067e07a445688a3094611920f4c0a3084612440f4840b0a6224540a285d504211486930854d033a22d44dd80a303d112fe36886ad06364d344f38473133e119425184bf13860ce40ca84110df24662220c10b141a038c08584410d5e067445d80a303d21522220ca0d13c211cc4cd819d1176028c0f49355137d07a618d831d0946) (q (ReplayFast.packedGroup 6 0x1ed43ba87810bf20bcc4f181ab02ae34320d5c30905921b3433884690e6a40820abd325020619841dc828b0366174441c85ff0bf602940ab81d309f606ac5a840e7806205f45ee80e701550636018817d17ba35441798ddf0156379420582b51bda1be457682032716127c62b87af23be04c40808de9006235440be8bdd27161ed439c818d006205f45ee8d5127161ebc09582d905ba08e4864418d806205f45ee80ab014603840388123059608e45a885c1031a32ea15acbdd1bbe3544a1d8c5705e64e2c8f281810f5e02f46d391df026217d47fb9235097a040442c86fd08221a6415a812282fb05f40188ddf0156354422381b9045e116c6f6849b05de16946d3449b900e204c8ef91db21921c7409886d306120c641428d0c88b700c46ef817d088e08bc0dc8541017a04cc8ef8807045e02ac29a82ef1b4d111e01880ab1bbe05f462b8447089b4dac18fd1df08b505f69b6817c851f12847e2417d806202ac6d38ddf094637942058d5103024c24178932f018a32ec403881318ae1c7418c82b902fa3434184937d04821c946f6417d857e2d42092c345089d00c6055844d03fe00c409289d701be32dc0be85ad1bc21a441108da10f5e1ec43da91df23b6479c3ba813102661b4c36a906b020202f432e85c31b7e16940ca8bd71af6207c7e48d09264a0a2c5a5814b27e505f606f8cb705ea0c5c3d891e720d636fc0be93851bb905f67fb865d246a17d418680df196e376c37e937d26fe19b43398d091b424764227828f08460d141a18175028a0c7a092c4a5089a07fc055803105ea126c7e2882509fa0c5c1fb8401080e15dc3d787b123ce129c266853b096a476c2bb82f5094a214c0ff9307024a05f413d948f0a321b4c36a863b0ad6149427b85d08a333604887868c82fb12d481185e703fe05f437b92dd0c5905f625a902323be0bd425288530d8a04cc05e84dd23b205f43468519027a0ee44aa468d997a193c6e2453b85ea1294429868d177e26ac28c44cd862e1ebc8ed91df037208bc18185a503f207d46d480b50a0a13343fb44a7904a15dc17a84a51f8a0fdc4298de7094e277428c940b17b1126e018844d0156126c29d88248c7b1bc4a38453b8aee4e147fb84bd0bda14eca0d84b5282e104c34281432046033c19d83608a770bd4293c1811b49126e018844d01560bd418b84a70f5e477c7e383f7026602f42fa853a889b00c42268c5127f602aa232c4130869113601880ab05ea11942fc83170f5e477c31e852705ea4dac226849b12361462362c2cb13e5149e05582f5062e1ebc8ef81810192149a31ec0ab173e0bd418b87af23be0604293d36b1871119601880ab05ea149c232941918a5149e01880ab26da129e25282f50b2e3f12247d26b10050cde358839b1fee12f4868849c84171df430541cf8bfa182a0becbcb20d62e12018c0311a9d058e18686008063352c01880ab02c605f42d281ff12e617e45d584a5270a354c26f85e70736101c69283f705f6073c6438075091e21ac8ef8133026202f4080907109ba0d5401080f105c20b9c12392df294d073e16584b505fe04ac059939927ce4ce491e82e105ce179c0a2822d06aa207a0bec1631a9602ac6a6837f26da2eaa0b1cd4b006202ac699840102c605f45d58197894a131c91087ba82fb352c0558d33080212940dc822f098e201c8ef91db270a354c86491f50a09058e0558d4b1a6610040188d4d0b062864997837f066e0be44068bab017a321c38d81b90596181408f93c30b864ce413a82e1048a058c114822d03ca062c2f6817c806302ac60f8d4b26d6477c40387590f1a1ce43aa91e70f02031436286ab094e2eac17d81af0416081c3bc8527096a0bec25289730d7e1b0426385030c7a15dc2be83f7080e138491687290146073c06d819700624b9a253c4a7173e1b120f0c1a7272107660ec81e105d91b160558d4b183e34cc25286c38802158a253c4a701551aa62059440894f129c6a5469d88121812348d37f09560bd40bc8065062e16242bd87af23b61b4c36a85250c7618e62e886390c611a366d4937517bd03ae35980ea8857007c215467b906218c2006c00d0ffd00fe006803e8cd700343824669801a1c1a009c00d0025196600687108c7f003437f400f801a003a318c00d0fa1182e00687fa8bff003496944e1801a13822fec00d0e1917ee00687028be712a432786c28bc31904a4a842a8baf13742118144839b479c35581cd202516fe17a83110f621aac2c281af039a455a2d2c22f0a69123e360906b0aee123c69f45a18292146a2cbc40b0802368a2b7c2f908e115265ef8b6f070e2f6229dc4bd10b1146600684a5044205e403287af0a0615f48ed86d30daa18ec29287408a1b499c3ef865889bf003417d84a5098e3edc403880923b6479c36986c50d8218ec29285030afa1d02073c2f3271606043d780e71b4d13661fb84358de210d2253cc1f0706353224dcc592832354a226cb6f27f62eaa1ebcd5118ae37b4a0c936b07ae0bcc8ef844d17b911a68ed86d30cba477c09881010566061c392824707c911961c1837f16dd116e40382ee889b201c1778447973e369a1ebcc57289637921dfc0b907ad087616593c28407475481840ab815608741df820313da087221ad02b0bc619b498980b9037a1554316421d95822b1c101821d0869) (ReplayFast.packedGroup 6 0x4feca0c930905e21004654431fa8964dac18f8d368c0b351c23a83511a5916ae3aa91df23ce201c17785979a7634c48358c828b0347443cf85ab0df515062518d9e854f106415344cd87f23f0a136c22f037212ec18685e504da1e2c341860c87af17947be43b9821e00821dac3590ca50d7e55783ff15a50ad60dd82ec854f11d47ef428f8576285a145c28526a50a260a192fe84ab4dac06282a681e348e42488160806700cc018825501e2152c6ee425581e2352c05580df196e00cc0188255051637740788da101562f5c0548033006249bc2bb828885170bc43c087b106220b045a5428990962d2a12ac58f1bb9092e7f88140836b128c23a83230986063631183ba81e300c401985f701e200cc0c6803101564984266418d806600c40aac5ab0f3d03fe25182f3076903c6019803124c2353a053c25529b500ce0198d4b0156037c65b82f11bb6275c01880f109ae378418b87af0f621ed48ef91db0f021f5439c871b01fe04cc36a80bf0186171c2e280a717ae06342a68dbf02aa150c684415585e20c5c3d791db0da6477c09887b10f260a2432881550f45063606f8cb71b421aa40548587056a03841dd884b0c0e0dbc3b240a78066352c05580df196e0bc46ed80f11bc20c5c3d791db01fe1b4c32e86d50b8a171c8ef8131020204cc06180bf03fe1ed438d87b10faa135c4eb8031038a4db408f8da10d52063468483b9020619840db87090bfa1384053922f0afe0eea0c6c30905924e8c2a0415d816a008207fcde10156376ca258c5081e300c401980ab00f21bb46ee40338066378c01980ab02ba379c6a6818d17b24e2c3db87d905de368c07f87af23be00c409980bd20e204c4080839b23b61b542e181b5096e15341458dc1094201fc576847507ee35f403a84dd06a653ac1aa819d07ca03c4125802508be16bc9ab40338156063407f8031096e05742058033051e1bec8e6835f17b62bb42508dc302c2067424883d308910d7e018815d051e02ac07f818d099a00ca147c0ab0062057407f818d0066102c1af854d051e0f5c2508bcb05e64e2c8f287af0f6a02f48ef91db0e7204c436a81010b86067405180e100e2048c164853d84724eca147cbdf1b8a0bcc147435f881612dc18386af06be0f5c25084a3177e36541798fc123b203ec8f2819d089e124405e804b0a2a0d2c1be821087af0c1c5768fc51f62131c178880710262e148ef871d02620c64a47828517310d7e5ef849b1b5100ce6a98bab1a9e00cc69989730816153469f84a1098e201c40491df23b61e043c98fb1026204cc36a8059017a02fc2e185c520e206d41458c87033a028c15a828919b20c2416484688513476c36a85250cc2040c14484e101ea196215ac58102aa074a144c2f723b61b5429291df0cc24c94144810304ca054e0a98155039d0a2e25b93990596485499c93e7247a16bc122835f223500ce20584a30152161c9978807101220348ef87810faa1ce438d81d307760384303922f06de00cc0d28fb10e2604c20c6c0ff02ba00c435780ab26da06346f38da305de201c8ed86d3056a47ec223828a856b0f5c6a6418d81fe4db405582b502ba14f42cb818d094636920c6c0ab0062057407f936d0a7a0ad42cb86fb239a0c1c263818d10261c740ce8319016a0ae40c9459780620c1c223818d0942128c6ca83dd1f824764210819d089e16c40cc92e50bad0636055803110a6131c1788807102632f48ef871d023e3ec409883190cba040415c818d27460c242a0c19d056202d412380208a7b057407f936d01560ad46a98d3309464cbc7db8fb1100e202440685c50b8e477c3ea87390e3604c40998059017e02ac6998031033a028c070879f014625cc0dc857703d60eec864922f00660c2466c86610206073a13fc53f04fd111e25b82cb242a4f240ce40ff82ba00c405584470c0a18b4223840b0b2e150420583070a7a03fc2a684a105e650646224605815600c415a86050a92314a302c0ab00620ad40ae859726da15022cbc447094614f22a0cda9289630e229ec853098e0bc4403881323be1c7418c82b926d631645fd93252672090460645358e4e08b20aec031015605742058597041a378a0aec6050bea3fdc25e80ab0a7a14d401884b7060e1abc321839b02c2127419b801f02ba028c2a0853b8a762162321c0ab006248d437684cc8c5f08e457246058a7a14d401894390c0918b65ec943b18a5181601880ab0c0a0bcca0c8c548c0b2dbc2a4c2710a6114f601884b70a7a13ec18683070d5e06e417680ab1fee17d40be815d045a028c2a0c0bd0d7514f601884b7015614f49b68da509464c240628c548a7b13ec0184535806202ac29a8d4e8a7710449914535860e1bb435c8d3f0942131c40391df26d648d460f4527816a067228cc4b709f71bb4a6944f7815e4c0a07fcbdf0a922dbc250881b01fe2f2a266cbdb05e6149a253c4232471126e997845b89a6204a223cd4d1aa6102c60f84e910350756054858703a90f5e6d1853d19710b762d8859f00490ad69b685968517379c3b88d0a831b31dc9928cbc82fb0aa4321948282af1bc4989902b0bc619b405c862e81cf161c30240318062377c0be8bdd015635440c680e71bda0f5c6f48ddf27161ebc8ef8133017a476c36a87b70fb20bbc6d38413282e02fc0988059020207fc3d886d30a4a)))) (q (q (ReplayFast.packedGroup 6 0x4c9440345b38c5a04ec9b68351269a1c4416585d91ffa0bd432a872d08e21cec54f85b30cf21a3239dc2f508e211d41fc8ab910da153c2d94729957a2ac4551832308ea1ca239aca7708ea29ca396caa708ea2a5a388c35126da18b49a6813b002e2a245428a8708ea0fe401b93150202197416587090246018c388472987f24652393c08502451c8e35186a10ab61be238cca89152641ac52e462da69a0d4409d936d002e114439f920f098a201c404881323be479c38e8adb026201648ed86d5152218b456c47138e0a2b62388c30320be0c7a384c48b20c51c16535906b157515d62ba80248dbf12942508abc83c307840cd46c7880e10046b945598aa6156401245058cde0a7a21dc4c90e7603821dac00303f50a9e20390e2853f0b743cf413b82764d6c282829f094a128c2a0879d1b790a7e9a6813b26b6141482f829f1a7a1004263880723be4dac61482a705963ff410e9353023e06640998101017a048c363843b028d0a9e2828d65053f04ec9ad8505054e0a7c22383b4853f0a9c09d935b0a0a0a7c1dac3b50802310c9fd8dbc876b4c240628fc718d90a7e82f819d014602c405a80210dbe101c20083b51ae6021414f46df8a6231aa36ec40b0a610a9e09d935b0a0a0a9c1658ffd043a1b74203840106a235ca36ec199023e417c98484c7017a201c0a391df0262040409186c70877021420c42a782764d6c28282a7098e10046dd42a7823e04ec82f935b0a0a201c40991df0e3a04c40998101017a0a9c37b831905721b1c091843b010a194a21dc123010a4be420c9055233246cc21d8dd68d8f06e42f3822f288a089c3af92de854f047c82f82a703391416282849f23d604ec9ad85050dfe38ea282d34d02764d6c28286dd0d8e08747fe82cb23be476c09981310da61b5405e81010cba170c2c9812306b60d4420c901b0b651b1e40382ef098e101c36346dd827614149ad9017098a483c0eb9315119e201c05e80c5020219742e191df23b6309482f83030e111a362a786a28a0b04ec9ad8705088e141434682ef098e1b749fd835122c51a3610e82cb08a2201c404881323be476c8f3871d02624dac09986d50202030c091862d2036310434686de8a0b08747fe905f0372141417784c707ee102c2038199028e0514a22822f06a235b2282c635100e477c8ed813102661b4c36a92df020202f432e85c30a0a484c117818e8e0b04ec9ad870d0606201c382812b09161224999470d863a131a384c811023e0d7496f80210a0a02d4117812b091a063a382c0b120be0a9a37fd05f033a188e05882a7816a05561ae8020827704ec0aa934d26da15020aad34d027605543118c9126da352469e8401098e20248f3906b1ace163c2cd83511a7a0a9c6974623a6da04ec0aa8623195610042638807101a204c8ef87390e3a04c408086ff1f8e334237fc31905720674328c0a32689188e17883af0b1e188c996906b0302367a311c2f1030236f21d7c2f110a606046db41559aca4db46dd8ccf1bae100417884c710a620246fe91e702aa41ac700413ba69a04ec311936d26cd04ee9a6936d0276188c1d78651194e1b0c600465185e25064321c181187d0ebe228813b0c460ebc65384010c8616046664605a64a0c621d7c1b90c4604ec22882f10c0a214c3288db91bf60ebc11788071026477c8ed90c90e3a04c43698309062a0a1468d46518276188c0aa82f110a61b7c6d94623a69a188a1dcc1130771188e09d862326da128c2508e3b1942163c17891e5017a0c5c3d784b923b64ccc36a835d06a20d6c24b85c3083243f2311c13b26da188c37f87050ca21b7c36c870788163292328c1b90b1e08bc3288ca88e0b1144321840708020d4464946ff88a20bc430286ff0b1e1b64381c3510ca51b6625c8fb726121b6426346df89721b7a37fc4b910a61bfc36f8db48dff06e411786511f8a1b761a883b68ca3179c20083af2612201c05e90c923ea089a311c4510972194437f862317ee300c20083af0b1e1b72311d44b018a188c984858f0802329237fd3fb0c8610045fb465188a20bc430286ff0b1e194237fc853283212e461e86df88020ebc36ecfb726121b6640385c3017a4ccc24b818e8ca350640c08c408c0b0bc4a0c8643080219422d5c2f510a504ee9a6813b191a04ec6a2813b202e056c2c08d62863f04ac0aec0b102b904ee9a685ab063e4db42d581d702024c5432e9213098a201c8ed91df119e170c90780c5017a1b64302813b18391b669098bf302770d741a8818f045e0004282813b25bd18162d581d702024c5432e9213119e170c90780c5017a1314403830302b612e41ad91c106ba063c999858f084a309c05c811f02ba1eca2d5d36d273d0c7e9b6831f190a11d41a88c80863f0c7c18184b90b56047c3028d3108020ebc7db88070b86477c9998133092e109421380bd06ba0d6c0c78021017202d43d94605897211d436c88071012477c8ed933323ce04cc36a849720d602f42e186050b1e063a36cc2ef0d8f0d4469045ab983a11d41a88c18863f4dac18f858f0b551b168e0811f02ba06722a0c4a10a81091e12384308d5312942518dbc8d1b3ff41ad85b3817206f42aa85b28ca313f4141864f1349190e7db84c72612201c40488130186479c38e862da3b61b4c8ef81311ffe5394242863b0a064c940074623818a) (q (ReplayFast.packedGroup 6 0x1d161ff840114a51d061fc840114611bce1fc840115451b1e05e87d50a77170c1de8393031d13b617982f5178d06ee363935c814306ec050435f892214ea003c00706bd0f7e18083de811b1974046408189da0202125c6ed04950c6e379831a8e7711bc03f42798de209e2359c6b30f8d1cd6011803281071bb404141938602064a0e3c6ab038d09f6179827c8e5b0c14a1946c9804628ca0bdc6ef02160c04948848b0d92168c014817b27bd1ca643d87550da61b5409881330cba170c08080bd0b251c4e25184a11b311bfe2c194e4843719f410d41cf86520c9c0e746e98b062092370c10109d5004e915801282e705cc024819c8087010c0ce4081a4b6020224cc1b9093105c60b88536853b0a7489c438789460e1a15acf2f05691a2656a903115b9157622f855c8abf2b5c1ff8ab286af0d5c2af45fd818602fc2fe468784ba1fca24cc18704920bb21dfc189093109261248189077d0d8e35883628ca312ec3c544998d120aca1f9c4b907e61e2a1d0c3a1031d045e0ae81170fdd078617684991e5e11b2069c79b1e86078421c900b01a63e7a0f0cf9b01a640120cdc19b03c23d340cf910c83f30d7492a41f383f2145c0f94499893252fc176462386a20002050c02102ba02822d9c4a5094631022bac40b080230f210dc21b1e5e1b822a9c40b08022cda1b5c37706d63d3a28fc4751b2513569b58c26897f4dac611438787fe0e1a1f5c0a324490c7e16b814485c718642a7857485bb01b494942c38816206a097c12f0d450a3e25992148037053400d427789761bb409640d5897603520fdd00301ae3d020b2d1df23b6051e09993470da904ee8dd917f223e46f482a88011eb9038e18280e2825f0c142a982dd0d9d030626a901d03f5008e9a6802280cf1ac40dc82c28047051c09d8023060604bc1d585e30fd60a3c033860120560304170867f037a059413b428f8dbe0a3c262412f86a204ba0aac303063d04be0aa86ff26b6008c0a3873f025d0a3e40491e70e25055601181470e7e0a3c09d936d0ca60554264880923ce1c4c17184be82ab04ec01181470e7e194c264880923ce1c4c25b819d016202d40aa84bb29ba43a41f59076851f008c08085b30dbe075a142c285051e2852142c2c1057e296a0a3c13b004646e4a1c86df06a2147c27c82851ffa4d6c10e8653015e051c05e930889f319d48e08303022a13e228fd36d08310a169b68351027619d428f94392372008c329862306921ca43289179099246c48ca880723be04c41428a7514ee0c8c53946518ca61b7c39684c71012204c8f3871d0e325394242858302b20aec5344623827646e433a943900460c0c05a812b0e12040432986df26a5147e8e08303023a13e2097c6fd0832194c8d94023a69a04ec01186750606470409784f98e120d7418f412f86a204ec011867523820404a1c91a323724db420c86531c7613e405e812e89f3044c0ae811b07d308dc7894023a69a008c2d9813b0976067427c851f0276008c1f4819d26da16cc34383511856206416686510e721ed418c877708ea32c415d8d028a3f04ec01182e3033a16cc25d84bf09f311b42138622897f4db41d584b70d6e1b4418181c50cfe1a0c25f817b05ba13e422f83510832194c8d691ab235249642b5851f108516ce089810f02ba06721f4c6ff00450b8e2cf879e80474d3409d802307d216cc71d826d05c60a4c1a88c2b10321ba43bb8f7285c704ec82f82e307d11ba623a8dd527f6312a2d9cb9f07d304ec98f936d1c7616cc38883e926123f1c7e280c505e2300a1f4c6fd02764c7c9b68e3b0b661c44181873505721ba439d8e3b0b661c4437e83e9046e400c7e380c518d11ba625d94150dd11cd609d931f26da38ec2d987110e691cee11b91508e6b38ec7b945b382b6131c40391df26d63092003c40b000d008e09d830300460ae42d9826d0e6a38ec3a082930e76483c0628c13057630023a0ce3b07ea309239dd4150c011cd65cf85b28e23102c200873a8b671c4409d40238b66008c5cf8fbd1c761312011c13b26da008a2d9c7350b66471437e918302760a4c16640238fd24c7c39d840100451cee6da93fb18791cd682f813b0e220b8e03385e30c0240ac06082e30cfe06f431194028e231bf498f823722b916ce6468d630c9e35120adc40b080234da09dc13b26da16cc55984a3152a056c56d84470b1e29bc56b86d985e218b61ff8fc48b67056c3ce815b096e4db409d83030b66163c28291c10c5a0d6418f462da61e18b2282c6790a0918b632986d88b6704ec3f5813b26da4c3c2d9862d14d61af61788fe68c5b1bfc0ad45b382764db454384a302b616cc2c78a8f265e0ffc7d888071f6e19748ef85c3026604c405e81010d7916ce09d8a9082b74db409d83510b66056c5598aa507f24d345378add157e176623a883682b716cc1a8862d02764db42ec934d002e056c5588a6d15460fe41e7415b8606056c33e811506ce1c2403791c1063d056e0ad872d0e6a0bd495a868d098e0fe454c906b14bd1a3640387b91025056e17a84c507821a3453b815b14b517662d9835102764db400b8a85150e0fe4263880923ce4d3438c45b386a204ec9b68017269a16cc54a8add157e2a9417a84751fcd16ce316863502764db43168351269a176416585b3157a2ac45518a81064611d426691710d1b) (ReplayFast.packedGroup 6 0x232157c6f1048219dc18582ae87132db47d38c48811b0e2425282cb011a1bc40da8033079a11bc239947118590f360eb8101021213ac2f8408d87120bd42528fc7062e05e41fb87450f5e15dc3bb91df0262040427583cd006643fc04683d590a631221e6c2cb0cea1a8c909870907b60f547c9882a87132d9c1c48c1d04f2308c1bf8a4687132d9c523837f18461bc40da80330e76201c8ef82ff26ca523c603421fa7d630520dac2cb262105461fc81b4811b11bc39d81d7102604243ef4037811a00dc17e81f10e2a090ca47821d089e169c165844726da3c5c6138a5715ea305462081ef01623eb415f8401010a087c8968389081900de046873500460bf40f8844726da295c3d693431882100401b8109291e3052046c1f1011a3d449a6803302a2498413c8c15207631b20a8cf51009a30549b291df0f5e1f32026c2cb267209149a68f5105fe169c227804d0d72522c2a681fd20ba177a046c1f1011a49846138b7705e61eb46268fe708ea4d0c1a88c32811b08d417f82cb011a313460e87e5149a31243ed819d28721dcc3d7840b102a0f346278c0b264a44b2046c235059612840a88b7714522dcca1c877308162de45b28fb126a63c840464151894208d416586570b4e0674a1c87730f3e052405185772106074c3bf87850f021f643d884c50c8a0544992938b1851195e6138a570fa631920f8c1f10cae309417a86ff16ea4db43218a548dff1bfc6258a5526ea3f1c61f8407032a30c237fc65508de11d437f8c548caf07c46128c6314aa102c7e341f183e2195c63487ed18aa11bc62582c70ee631ac81d8c128fdb1e7462584750dff0d44618465783e2195c37f8c688faf509c85146ff98aa1fb425184a10fae30fc37f8c4a8fdb075c084877318251f969c58b6c8faf0c041638613270d1f4616386fe8caf195c613802314ae2ddc17981811fce310426d87ac8caf1e746128c4b09421314409871d00461f422f8cb650be2302a24dcb790be2313a0f8c7d703e2318c634803308e611bc6188c4b26aa1dcc61f87e5182507c63eb8c6918c600cc6128657187e128c24d81d716ea0424609819d096e0c04162850703e248523f2c4a307fe1efa3efc71d0c89195e52a87c310264d6c38e87d084df128442941dd858a0904180819d1e3e09bc32b809b03b91f5e3eb8c688fb7307461b849b16d91f5e631879d004630946258a5516ea12843e9c40b15d91f469c58b748f9f101c1a88bf4825b12ec09647cd984e4e2c5bb46458c8a301a3dfc10926a51eb625284a118991e5e2508fe68c8b4e2c5b2424d8c8a0932383c4010e0d0b1e377929483cf0b1c33b81e68ed7353c2398d2a8ecf4d5469444c3880e130a3a3c46f196117262e485870f591bfe18086fe8cd30bf433445b588ea1daa259c4b30b6a4852380c2f328e91bfe94a86e7a8f21bea372cbd108ea2ee2353cad9147a1efc557469f95b228f40bf8aae8a1b2fbc2f88dd48a07129432a8fc708de10042864065894a019441282211f8e140c3d7840723b61b54369856b0cba149431d85d127f220e448785fe8cd30b2c38a948f0d4e1a841228f008a1b0bd418b8065104a1ebc8ed850319321b5432f850c8b532afc3b48a768b470bd43a3452d88de367a295c7e50dfd13d62f585c324c910a617a84a524ee0c4426891ef0a061ebc2b591db0da618ec332863887b30d741f241a785ee069a14ac23d29b61e5a146c2950e4906963428681004e0692133c23d05ee1ec4146879304cd0e76256852c851b1aac3d787b10532479c214425385f21aaca3b425182120a349d241d1821a52ca0e3c2c90245069e0d785850d56069c12881c721a5069e35590c704a651f40e841a587b23ecc1a1839c83470dac27a41a1834e06940d081a31ec906967a481a5230d069e85b90e7034e3c9a1b5c52b06d61ea2295c36506e20dcc7a944f58e023d5a10fcf2121ed042e3d28668805316a4377821e80171bbc085800b005102be0578858851f1bb4a5286b9043e0b6c16c8fb90b3a050401286e50a561a7a10ac4fb1981006e27a828f0b5e085400d44f58cfe006c2d7828e82e70c1c25b909302e504fe0a58b088053042c377821f0b4604fc014417b8dde13d40bd44898dda12222f5c30b298913eea0f8b5483cf0c2c3b381e727d21baa1fdc3fb2841092e37693370596167c12586a089130c3427d848922ce1b9c2f5824a8f8f1d4c9b24143a6b24e2a09fc143041d04f609e813f05311efe2c687bf0f750ea61d487ba8f7f4da4438414f8b92053a096c6f10259072633b81c888371ab420d9332871f0bf41c745998b321ebc291454590960b043c085448503199c14047b9882a01ca15bc2bb047a0adc99347a9a32e46a41b68f58848f06e418482468f473cec89f836d22a5121615c84848f370c0c033479194ea102c67b478b987a31040b58b6a8eef15d452545dd894a5392005c4e30bba002a0dfc1bf00410a2608586ef0512168c91445698de217942b4917a8c034d945c845b1976611c45d74205861618020f6c79f0b62167c102820f03d91dc617982f1171d0b3e16794da8d4b48ec66f42af8d4a0ac4157854f27011dae20284c881ab3f2c06a86fc8ecb3e9c6d947618b0e357a20dc41b0f951d7e17982f114551d7620081968ea302f42e1818e87df0fbc5494499800612623a3c2f317e1))) (q (ReplayFast.packedGroup 6 0x77c2a88ce482531bdc1a883e7165627cc09441198bce4ce4173874305c2492a036c12326a20bfc139824300da04621e1d3510c7e0c3425b812326720b9c12282430c160f0c11c863102f60462035c11904e6017c03592b88c7f058c98e463180be51aa305d431078705341e192148be3204c38e85f1263634aa2f8cb932716334a2efc539098a204c38e8b1b0cb60c5a29bc319057e195468d44e7847214da0b7c16f20ba139c35145c989421cec20e87a08afb1b2c30f86ce833f440c79f819f22c1155e4679315241e52a40eb453b844210a499287ae812f131440391df1012233c98a813302620cbc2b585250cbe115c318874b012e1e92295c109080e4d4a28fc40b080a2a8a28bc0cd019e48f218fc4b907360c7a0dfc1bf0a6d13fe9cc855689e70ffc29544e789ce138c34a44ed9bb240ec68244eb8d6212f43e244e5a71611ac3ca44d99a8640c46a4445d88ba075a261d1e70e51123e28f8dd886630e6c20984b926060d6c169c027260d0a2e1988024836b06bc247816a807b00cc0da803d03e20a2c26182d309461b0c18d934d0e6a209c7f384d9146a11d41f844d9894613369ba8aed06a21bca265cadd02fe2902261c2d309461b0c18d934d00460fbc54488730fb20d442668a8485a7130c18d934d0e6a38ec27682d328322a9c23a8351152d130e18d8b5309372a1c2b1835986a20a9a145c28b03e206d41ac87350936128c361869e8937128c361879d06a21cfc2628813092b1c749c58a3c86b30a2c0f881b506b10f566cd84751add0d6639a83590f3a3c5c27680a328321a9a1acc35909da50645574359833a028c1a8835905a61284987943b17790d6639f88190a610b4e1fa85db0d910a2e0da81f11a72008c54884cb176106d61698032829f375c23a8d9080a31bc40da403d806600f40f8814f06b20b4c028934d0e26008c11a85bd05161be48b4825f0e22158a145d34d0e260b2c33a835109e610643298159225a0a2c8a743a1894a12846e8435986b234dc0118a8f09962eba1acc3591abe1aac0118a8f175e4dac0d782fb0eaa1de411d81fd85964ce20a7c03d03e2053c169934d0046014471d80c7104e097c7e2882507fe2ac2028c2cb00a20c0422385a7096e1e7c28b812b03fa16eca07925f07410b4e82f82ff096a0f64095414f807a07c40a7802305a62d4c0638a2f150e0e2624a8a9285a7008c165879d00a24e7c0638a2f150e172454a414f83e200f401182d306b2136c94280c7145e2a4c54a858505f6053a1accffd060220542d7859d06b60092169c02309fe136c94280c7145e03de549849301cf0d4454240c78816158a028c6ed262100f60f88033004608d401e80510b7a1bf48b4825f018a400c00a92531e2e38ec1ea856280a3008c3ce819d0146503c38180230a624c3c2638809101a1f5438d8389151e28bc54385870a76039a01ec2ff0066417c25a9399025602cc1f283b905a6136c37e907b209201440198023007a0f5454886df104e3f9c1ac873e807b0394051853122a21b7c1e593092286031c01e80f70e7a22dc31f42d380461e7416983d51522126c55c840506a22a6224dc0230942130c7f382f31476101424d44c385fe12d4095905f07ca0d64941449b80463f9c17983f186a228c21ead36b0816477c3d78d5d27162fa2169c2ff096a04ac1be82d287133f141798a3c86fb12ec290434b809602ec04e94de85a71beca80921483e300dc5f9803707aa0e2452181f117fe163c60182f5173e06045fb41f187aa00dc52183030712102c7e38c03096e038c0f88bf90a9a1ae41ee8bf7180a47640ce844f01f6128c7db84910696170c1be930283e300dc2058fc718060fc41ea8389120a1284237873b083a214c98481d7100e202416980c3017e04148ed87d5055614649b687cb180a2fdc1ca82710daa1b4c21d85c70cbe07c40e785fd077615fc30543f18e6a0f5601b8bf3006e2d8c1ea8c03006e12947d38bff07e22fec0468bf9093600dc0ca8a4317ea101c7e3449ba6ea2fda1f8c037148600dc3e78fc687ab00dc5b1838914860bcc01b818117ee152c2a68bff04de2fe21c4c037180107c6194802f0885079e23a84c2813f1d143bb406588161efa01bc1f1006e01940f3809f07aa0bf4a4784a50e6a4db41c48c17148a30246058401089e0f741f8886c871340ec0848a5909ca310a04fc2cb00464d4404f41e783e200dc03281e707111036237904283cf1294165873503ce09e415783d51816042426c935287ab023439a41e78e6a0bd42528fe708de0f3440e81e707aa30444298a4487ab4ff49b243cd87aa29321c4c7350712103413c86f1079a3072206c7350712291c2528c2308164d4a1e6c46f0fad0e26080810909d6301a032c1f122de0192046c2f5094a0ec2032c1f1006e02341c483cd05ea1294165840d00ca0ec4019440d989e15f45264065871217e41e682cb081a126c0328a288afb17e4032449b88a210f423a82cb0bf201941a88a48887b0bd42528501241e075c0049315119e202434680590b16479c00786491ffd103624d847506a230d21c4c3cd094a0e2435b86f9046a195427e843d20910f3635b8b6718521a4c4848a470eba0dfc60d84df080e30641a8803304164d5460e420b894a1d74355846f083a002498a920f0e96162c2be865f0cc602fc105408da2de) (q (ReplayFast.packedGroup 6 0x20340808059020602fc3328661083605943e4812306a215b45d382a700e22e940e7837a8233006c930800480370014a17845d07121164019801b0232129425084e78286341208cc5db08de01140a18158808b0bcc7d388531579006e0028459071250bc22e803302320c7400d846f008a2f4c2d58bce8037075c084801a8233139c08c85db08de13b47d381592076374a273c31d07be40ec14e801a88bb0e240028459059611742738e3b0a19139e82f82ff273212d4139812b0472139a286c2f309ff1c0c7e2445d8712001422c81b71ea2417c16582ff063a08e41ef86d7100e131c27f870287bf168c520885317d90e260028459250a0e240db8033285e01941ef846f2616350c1bf8a8880cb2ebc517806517210e260028459250a0b2c1c48033044608e428688071012477c8f39365063e53e422e450d8e76131c6a1840b151111766708a7106fe0562111c033176a0a2c98a903b03ae19741118b9087131174002905f08b20b2c17f8239071213fe9cc84b504e604ac273c2e105ce02cc1f283b927da048a1c4c4e7150e0e2454744e782b6131c403880923be476c8f3831f02621b547d887ab0265117622e8ba909c711d41a88ba488bb00147a884590596117427184c509920e8420586de89c73d44403880923ce08e436b831e88bb0c7426288070df22ed45c893252309116625b819d0b4e4b4490a43df898a201c8ef93650fce335c20e8ff70cba11621e1d3670bb50d366ae8d6306fe2a4218fcd6102d6359a18ec4a509422f4a174c4a117a10a76237903b172d0a5e5ea846f17bd0a2e5d4846f175508969288bb48447040440841fb8ab21a8a0dfc6011755011651a8a3d08de11d416580ab008a28c20dbc2cb1ffa19d47be814d28aa1a8a0c2c6190aaa153c9f0805b051505ee1a88a9e811334cc2378d3080db0d4469740459ffa19d47be86030299001600280450602523c090827300da0b84173808928a104ee09d8bda80db010c28b4045800a01b402240498ed606546b1875d1a7101160228049029f405c1e3413b88de2f42022c00500da01246b184a5098a201c8ef8005285e012431f813b20be0484a1782ff04e609d49f082e1008a0a5c0a284e328a2513c11c85e7045904ee0199365030901762fe81b680930014036805d12220122056c6df1fcd017602e800500db04849f7406b8286346a02ec049000a017401881fb20be01b45f782f3271601ac7e2406da0be3f1c17a831700d71ebc8ef8133017a0c749cc907100c6008202ec46f17a237549ba8fc7265a17746cd83f70aee12d4811812113e501260248031269a1954286404985fe0014024812127de07ea024c5cd098a075c15c8813021209cc38e82412716006e32a8ba0800b0014036879d0092405c024806b058a047417f800500da417c00d879d05720174094813b15761e7405682c526361ebc3db86d70fb208e417792a51b3504ee250831927621ebc3db80bd23b61f6436a86d3098e170c32e85b682530d440a740ad968a11d41a88b2a80bb01ac16282ff000a01b482f801b05720c643d780ad1a39012603582c5023a0bfc002806d20be006c3ce8049163601746a284a100fe483c98a88cf100e02f432e85c315221b5c2c98129019b18ac11c405d9a922a54250807f241e0174094404980d60b1417f800500da417c00d879d05720c649d887af0f6e1f64264807f009202b636b80898b2208e2024cabf0fd2035c6e9804f1ec5006e0ce830d003605ec00e823925be02240a285f500922174112408984720c3427381bf05ce32fa036c06b000a0b1415c80330112033403680ad0276061666b8ce309421a9498a40ad815a0c643db87d90e76340a066c05d25290226019819d058a0ae404480cd08de0f1c0568d02819b00cc0668ff70cba337c084845c819b0ae49d8941d0bea02f429e40ad97c24d92044c30d058e522c1ef8239089e0b9c122804b07a614549298222800b01ac16282b90c7e02242588005015a033466f813ba0763592066c3190f5e477c9b281311a3a11ac68d40ada3d600c2002c24f00d60224216863f0dee047416281ff1ec6415c8428055000a1cf48f9934d0d1e00c48e3810925be0614890408980d618fc37b8089058a0ae4056813b06a230ac06681fb894a066e2508dd4819b1fac25c8319019a4ec43db8239017a1f64a0b870c827701ac15c82c5011218fc05686f71de212e409d849f1c764a1436f9399063e1fa4a0b83a082771bdc2e684c5241e2a44094cf6300fa035c8ae85f12366105411c40ad806201b40568119894a128427640cd86324ec47a087b701ae3d12056c4c5100e204c8ef871d26ca14dc66f408980d60b1415c80cd246a177c04480ad269a00c2044ca250a722c6c0448ae705e64ec408c8fc5017a08e40fd411989720c649d887b7017a1f64a0b84c706a23392066c6f702c61bf2044cdeb169e11bc81d8b0680d702241e1943f00d50226035804f23a101b66f5846f2076340a035d35107861bdc03682390252048c17f935100da08e40358113020214e4512933905c20b9c17484e7019a13fc2a9935280d709cc170824300d501b61e186f726a201b408c92df0112066c2898351267904a696f829c82330f0c9a8812300da044c37b82ff0232179c13982e105ce0ba412292df045a033427f812928aa18a430e834d0276) (ReplayFast.packedGroup 6 0x2a8c40384750989147e1798ad51f8a0d4428f42af8aa61b7c2db82f30b9a3e9c2818005055e11dc55c45cd8dbe0ec455e45b78aa60bcc56e84a51f4e2b5c2db8abf09b606540198aa508e63f9a2dbc55315ba001419c8a6e88ef11dc39d4553800a05cc10685530b460e6c9c587af23be04cc05e87b70fb2476c17994190a9a152c9b2873b0b6e11ec36984c90f8619741fb84071aea31240ac807520e20e7a2dbc2f30a9a152c65a8dd308161f0c42984731af21044039814b0c2d16ae23d87c28aa7154c2d1c50f0065154e2a6854b05e64e2c3d787b723be1f649b2873b14ee2ae455f82c90406173c526455188de176a29ec4eb23724e1442686f1292a434481545398bce175a29bc4db00650f4e92e83d303390b6e1f282db025514a69a680328a2f2df40b58c8e8a2741941c8410d821a219a286c87b0eaa202423d84c48a073f9c18b87af23be476c0b281310da612e422a80aa89db1634435845d0011050e35684730285139e23986548103020426e44e588e634bc81d8cd2895b1244108449f8592044409140e981d20b9224ac2f1090111768ef91db08f511669f58cf2876f0b04862439f85924e8c18481d100410e7640c91e087131bcc1db8ab0863712b424e839f07390c061408cf885ff29042008bc885d32a4c1408a80855f29745378a69070a29b214bc4731541090e2398d8a836b2e9ca6d8c1a82932934026cb6d186e1d7462640498486021200dc42309d5001600d824f000a00f401b804905fe013424f84a5094604ac17480a30b4e3d441c4814906360fbc54982790a62102c6af404d8602013414b8049003600148b7824f007a11bc01b82cb036a0bcc9c5804528321ebc55c91df055e4d9453b41b588de11cc54480c70369013614b824f05fe012400d8005007a00dc180916f00990fbe6b3903b19c10136237804d26d6477c3d7938b291e06da180c297049e0bfc0028037007a0fd40eb84c50212204c38e938b053b523c5384297852e093c002803d08de012400d8451006e45bc1458bd327f628d214bc049000a00dc1fa8a2f0caa28fa0dacd230c7a350a0a1c0090b16025a026cabd157e139454440498036093c002803d006e0674a1c92610f3e1dcc051804d0aee0124250814328522a2436e8d42828728d436e8bce80930c042378049285201aa059cd992062367a035c18519ad0126228829d052d006e1278005007a01ac23980b30036114401b8f170146050c1f781b500924fec34f8aa1085306545694049952201241a643ef9ac650ec56c414397de2ec49fd8a3c80d702cc127801b000a00f401b8143094a128c17f8f1701460e2403582c50a0e052418d8a9316a614c4203840b1a5a06546af406b80d6358a1c4ca3f17662f1ca0c8531080e102c5dd819517d50d663a9936a8167006ca458577000a00dc78b80a30166128c3618a91285228f2059c01b1e2e028ca458577000a00dc0599429152234e42989355080e34aa059c01b1e2e028c0028037147a2f1429887d101650c061fa84c503ae2024084878114e2472c516401b8036093c002803d08a200dc174814310f211bc1e393fb1ba90ba618e928528761b7a0a1c005006e13141fa8813092a2a4200dc24f000a00f42288037003604ec43c943b078d006e180824f000a00f401b801b058a050c25082e9033a141c05181491a8a0c6e9c592c30e010ba61748143800a00dc26283f510261c740a1938b1521050e1278005007a0c6c01b401b803612845e8814314ee50ec66b41438286351200dc1d7098a0fd400d81091026134c538431b88a204ec1fa8a3c8037114409d83f503ae04245164005803645bc00242a79aa204246704273898a2ec40248a90844712945f7420b976628bc5d784a508f905be001850681672fa42058a3c809b498402640598de2463200dc01b00b202cc019800524c250bc0b784a50942139c942416f800a006c9c28223000a50bc00d9261059602cc01980590286082c9cc816f04e9088e00d8005285e4984059803300b24e140db420b8bb611bc2768cf30eba29da0dbc18519c2335c4a58a7119c60bec1054185a07604242948d488233046454a40b380360164059800527161ebc8ef8133017a0612059c0590036001418d9285016606dc544847501cd06de82f801b097206dc9cc8145282d06de00d831b250a061405e8359261106162f3942f05960bfc96f829104e504666b3875d1a7902ce0db8ffd285e0c6c16582ff098a201c40491e7016629c454a83ef264a4c5454391850cba061435140b3898a201c8ef80b3119e4c5409881330b86197408080bd0e12048c0958fd70b2502ce6b3875d241e1bd469e405f854e25ac26f4059803617e4127811900b200cca17805f02c60c740598a2d1742140c5d140b3a076042414b81d680bf006c02c8119063a058c111405982320c7400d8005059650bc0db805908b2017c5cb847506a22e4a02fc01b02320c7482f8005059650bc0db80591ffa0bfc1c49399096a09cc09582e105ce02cc1f283b900be048c9f68061045a1854939805a871317e40ff845d0712138c5e38ae111da0afc2144389900e204c1c48f9c89c7131c1a8874088bb168c520818117911166a1784c5100e204c38e85cd071208845d04389857e4c945754059975228bc5c88bb509c612e447484c503ae483c98a88cf100e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec1a886e485d30b541839479287d0b960028b8a85bb0bc45c542d5800201fc14b800505aa49d49fb831d098a001493a9419026602f418b87af0f62476c8f382dd05d21aac09e82e5050641ac5ea42e5800a2e0c0f8873b05c90ba65f88b7708f60b9635a803285bb001493a831d10a650641ef8beb04de23ec14142d5800201fc14b80050a960b548ef87af062e0bc45c48b8308161a5a16ac54b000201fc14b80050a1e00cc39d82d517062204178937085ab1cec5e785ab17a909be0028b8904de2e0a14bc07f015f201c409871d04860004057800529ce2e2a057c54b015d090e409871d01f3001493a8316815f000400280af07a218145c740afa3be4dac0008005062e0bc43b88b7b0a8607c203fc001146a00a439d807f08ea0fc40194029800a1d7c240400185e6000407c8029271650643d787b723be1f6409980bd015e066c2528fa70a024d349aa8033109a090a0cdc133017a136c426803326ca066c23982971a364df46344297897a051c0b084111861066e3e184c902b20fdc0a3817ba6fa3192057c02927161ebc8ef8133017a1edc3ec82f3283203e400084b502f612947d385011f8e02bc203803306a221346c5417b80524e2c3d791df026602f43db87d905e6506407c8001096a02b40578033109a0df498f8c68815f11bc2398d77189613ac20885f509b902b625a87c300fe13241fb884d189217d426e84ea805302b426d80ad01f20004019845b005212947d380ae805300cc0149355052d00a601484c8828f12f4359839b060e06740b0876309ed00a656c802915a610149aa8aa082530c1c30940f98002001407c84a51f4e051c9c587af1f8e19548ef8407026204a49a6803308d60b52094d38b0f5e477c09980bd02621edc3ec865505e650640bd8451001e04a20bdc03308d637aa0a3c14709b61c1443987d90fd614020a3c4a51f4e00cc034845b015f02bc28040f9800200140a380f909b60014000814701f24e2c3d791df026602f43db87d923b60bcca0c81290daa170c25c8fcd0a420fdc0cd84c6825304a43e1807f1ba61ad462740f9a7161ebc8ef8133017a1edc3ec91db05e65064019817b01e211ec36a87c30992170c1fb840709ba48e4618832d1b1503c607c84731c0231ac0788d9081f31f0c264840701ae03e40ca84a71bfe1bec2208f6281f303e46c942d59bfa06546c8417ba7161edc3ec873b0f5e477c9b28133017a04c408087b50eea476c179941902f611ec36986d5099232c46258d030cba170c06b8fc9168a07260ba814b058206a20bdc73b1bad051e00080ad15b203e618386e7060e0b52057c429052d02b600082f300d20d4425c85210e7e02b2034c2f310f21e5c55d400185e612d42a98069271650643d787b723be1f6409980bd000200847e3882507ee15dc07c844f08960d0c2488421015d03e62528131020212d407c8033097619d42369213084e0f641ed40f9826602f439d84bd109a21642fa83cc804304cc05e81310202506425a802105ca00cc9b284bd09d61acc0748c1503920d0c22740e98bea3fdc91a869928220d7a010d419004200cc8d18351189a1eb40f38c3280434d9439d8d05189a004e83a937c800301a49c587af23be04cc05e82f3283205ec019800106fe3f1c203800f06a212e46c794171869003e412858b05e64e2c3d786ab027a13f41bf91df0266030c09891db28321b4c36a853b0c76003a000c17b0066136c0bd803300d24e2c3d791df026602f48ed82f32832154c00084b90d6a051c636400182f600cc034938b0f6e1f642a9835100020e846e881e71b1900060bd8033096a01a49c587af23be04cc05e835100020e6c25c82d7018602fc09881010f6e1f643d8879323b60bcca0c8553000a1f0c429848f090612843d686d30daa04f40748cb320e2199433085c506ba08f415d810302a60084132802b002603e20bdc06927161ebc8ef8133017a04c43db87d90f62479c17994190aa612d40bd82b1094a3f1c32a83f7080e11ac277844f089603ec0008c35068612b2158d1df26ca04cc05e81310202476c15887c30992101c16e81951b2633bc164843c85bb37fc632854302b10ac69b2847308f6364c68f8c6d094e0b24838872682f701a49c587b70fb21cec3d791df26ca04c408082f32832154c25a80e91f8e195441283f7080e11ac2bb8d791a0e313c81185ed05920c2419d867106a60092074c4b5189a34146ec830905921b3423486710b9e0624169406982f61ac403484bb0cea03a4172841f05ba043c18d40e982f601a4002855301d212947d391b9000a29a419c8ab880d300142a9817b01d212947d384b50066023415882e90de20654275884d205601a499144e7a3be1ebc1e842e9800a05ec2a980e9094a3e9c019808d0562139c17442b19572298c378847f27d629da074ca6d056200cc8dc938b0a3e1ebc07486de85b7096c54042b1855e12d49c587af23be11fc0988a8102020b2408686770616048c15982b100c20b6a157c2f30b9905ee17983a50b6e05ec26d8033055e12947d381430a060ba69aa8a9e855f05ec26d80330b6e154c179800514da0ba416482af032a1cc421ec0010fc61b32157c2f327162b543d782030b9e295a0bdc5b70aa60bcc36f82af0066177c28186df1f4e00cc55c843d08ea05ea2efc4b90dbe2af428f835102ca) (q (ReplayFast.packedGroup 6 0x477c0108001006600a400f936b26ca015c1bf84bf26fa3372036d2850d7e193c6a14057984e4df4670404188ee357a00fc029100e477c010800126d612f4106801f02c2309200fc20d1aba083440391df26d6203439c840b184a12d42758ff70bea0cdc00f819d0b720d7a014c80923ce00840008a8f02d62a4c1068a9080430004002802116fa01044358057006600a45d9906b00d900a602b80330082201c0148001004202b4517406d89b62ea202bc041100e00a40008021145e1cec0c88ba9032a2e92020c029000200845da8a2f23be4dac099813116ce02f4080841302ca1ad411281ab176100a60008021145e2ebc205802904161324287854d051500a60108001000a2df4403880923ce00a426d850f175241ac5d94029804200045178bb5175e512c5b382250a862ec2010c05709b6015c0028001004201040578029250a131c1fb840700da0d446918d2d1902130c8354057800a00040108041015e00a4019819100ae065469684a500ea09ca02bc00500020084057802900661cec020805700fd01d60ca8075098e131420384e508ba34b4086886b05f61b042bb903507ca018c24f40759ace34bc2528407098d015e0008021000a010405780290e7612d49428d49036e131c164839b0826101c691807529d61c8c02b865d28f6307202bc55b05921c8c07685ed26ae015a014c0410bf20e94403880923be476c07486ad26d604cc09886d30daa02f405f85c30a4a03c4014819509b603e469589831ac6101c26f40f9a3b6477c09881010da61ab401984570f4e129461382a7082606ac0b24029a50a1e9c22b802881e315b42e8877d108103a640491e7100e477c02084b51922359c9b5906b18523524225844f024a016e210834300b6104c2eb40af8bee0082056c54b09b6351425081e7014b0d44695407f9a8a0654695876b0305010654a80411526129403f886b10e6479c8ef91db0fb2131c26283f708f61ca4019407f9526129452e82f7074a1c640ca8a85269a050c01940418a962a42014d413006500860008021069a50fc010c02900020014010804100fe322c6af8d61094a131c1fb84071a52029401984db0e52103c6a140a580021cec9aa8d4280ff010401080290002102c1bf84c9098e4a1426d803308e64d546964041804200a40008005100e20248ef879323ce4dac18f8041191625f46af84df05ee129483583f7080e350c2778d288083476c36a86d30a4a00048ef8133018602fc098936b074a001428b837f0b8a0bdc4c48c270a863384153823d02064c9433084db0972054c13292851a8e106c07a810a804300a4000800502e6153401080411a8612840f3873b1a5201ee1a880328083153420584c9098e1284642850f006611cc691841100e6052c58a40218a9a00a4000880723be4dac0208c231a8635842a184a100423372020c5a30052000440391df26d6476c404845126ca01fc35681310da611ec082865f08ae02b402082f7065d010640391df26d602b48ed86d50b8a1b4c292865d0262040409980c3017e1ab4205880b0a9a00140b9800102a601cc02082c9260a0aca020c3a519ae1284208874b19a60e6432c80a501ea0c9403d8040815b000400281f10a8631ba03fc80723be4d94671840b101a1c6c164879f04fe16bc2ce80570d4500a60008a9500fe00a4548407f800a297417b8a8f1526124c0b58585150a21ac004835123be476c23d803280530004547854d151200a4403873b0b6a039c019402980022a54547854d151212848ed9031148e150c5388021830a168a000c00100fe00a40578021015a03a40ca8129044503a60008029015e008400280e924ea1bf4a0c8243246a2dda074c00100fe00a40578021015a001435b8b8b05e2506418b87af23be066a056c005100e204c8ef871d26d612f418b82f124ea05840f84021815e00a403f8001096a00141479275283202b4074819528860a5c0108b8d09ce2e82074c0ad000a01fc057828f24ea00a4a0c8001096a03e43d791df026204cc0108101017a12944298b7301d2112a057c02900fe0004057813b01e209bc0ca82239772101c11184c684df001493a8bef048712944298be881e3000403f8029015e04ec078819505ca0bc4a0c83170f5e477c09980bd16ea2ee435a8407212a00ca078c6b7000201fc01480af0276001437d91cd07a600cc16e9419062e1ebc8ef91db026603c423d87c317d104ee057802900fe000425a80050a9a49d4a0c8243032a0a5c5c6813b0f5e0c54160826e852f129426383f7080e112c092853916d109be03f854d00022ba2121c00100fe02bc2a680f90f5e477c8ed813b094a14041ef847b0a5104ee03f8029015e1534002927528320ac429b40af815e00a2056c07f0a9a090a014c001147a00a400080ad148201fc1478a3f094a1404263813b032a28c48dc8473006504ee51d840526aa28c2056c00100fe02b42a68a3e815b0004014807f0a020e1451d8195146211cc29b407f800201fc14b82e904de0b941789419062e1ebc3d891df23ce04cc05e82d5015a0df409d426f896a14f4002820d24ea0c741378853179e4a745f542e98d6212d4403881323be1c749b58133017a0c5c1cd84eb05e207c42fa8ff70c820d7c86c842a85ab001493a831d10a621345c48beb20d62f3a14bc001052e0b54174831d098a) (ReplayFast.packedGroup 6 0x138a022c00b000a003c93a8001009a01a402284a304b6023426384c5080228b4a2182ff01231174398408d800a003c93a848080d3001493a818114550136002927514662e044768bc727f612945b5885317864e141418bc8808b1204251804c801f0114251800b24c2003c026d32f098e100451d400f892a003a022c04500661e74000800b1466003c1788bbd24c212844298bc2808b002c000800f05e228cca0c8b6b27122f2412d8b95003e1cc2007c00b000200145c08a2b094610043619309098e07c405e88072712477c8ed8b8f02621b5436981010b8619740078033003b0d442c992610831003e002800100162e042518a2b0802131c40391df02621b0c0f89389171e042400f8b7a8017003c2518001001600749c587b70fb2131c1a8839c803b003c251800b0002001426680ff09460bcc316801d24c203fc25182f30c5a00843db87d90e06131a010c3e3144500769308a688037128c1fc832308ea006c40484c080371f5415581c0801f002c9a680050002006c0078ca72716366c3d8801d086636e2007c01b000238ec005845105e600846ce8aa7008a50640078d99009a0f5c6cf4021800a0004005801b00420004005801b06722bb41a88388804311441798ca914c23e9ca0c800f194a07c41eb8caa803b193c6dc401b80160004357801b24ba0d2c0ce401b8036002c00093670bb60d441ea401b80161e74000800b24c250e4179938b0f5e477c8ed81310266040405e84ff0a821b4c32e835124261cdc36a400b8016007404680ff02fe2b62005c01d09460234010801b05e60014019862d01fe29ac179825b14fe002c569401d811a00046d2808d05e60004048801d011a008400d82f30002001403485e5194e096c67c8db9094a176c2398d6f02f215dc25e85ed089e0cfc10c406980d212943b2401d811a000400e82f301232abca0c8c3e803b006ca0e8001003602340ce801d01462abc9c587af0f6a477c39c81310266040405e8db3081603840388ff70bea18bc091408d8066023407f801b0042015c17980050122510c0bf80ad85b629b2048c0ff09460bcc316817f15a90236019801b0042015c1798001011a0c5c3d791df26ca0244a218c09283229d2048c2f3062e1ec48f380050f1650640d78a611562097c0e6408d8036008402b8001000a023440e8058811b01a42528fa7194a3f1c23f937d0f2101a69be8ca908fe33ea02bc3070d710086019800100ae38ec01080690bb611bc9ba8dd480d338ec2a88d9a80af00cc02b84a305e618b4010801b00d201fe37791d080d33f9c032c46f1b9d015e01080011b4a00041e1846f1b35008600d80210066128c17980012872015c2a8814928324dd4157405780ae4e1425182f30c5a4dd46e8405789461542014cab928323122010c01b0066000400294391c7600842a88d9d0d563e9c6cc86f1005230dc15b845880531bc483a92ff046633ca010cca9011a328200dc2f30002001400d8033271650640c087af0f6a1edc8ef91db0eea1f64098813326ca040405e80210052117436a86d30992170c32e8ca7187e33e406b8fc903922ce2014c00105e606046dd402180360004019802127161ebc8ef8133017a04c408093650f6e1f648ed82f303025064014845d0daa1f0c28084c90b860fdc02b9261071233ec0e384dd070252ea02bc1590a8630f2014c01b000a0004019802127161ebc8ef8133017a04c408082f3030232ac02b82c9038e3f64115814b0582431404880cd2179008600d803305e60004002938b283206043d787b723be1f649b2873b19e630dc6cf89a519420a0c6cd8d9d003f49842a1401b80020014019801f0036116c56d8aaf0946131422e8a6b0f5e0f8c512401b804200a40008017003500a600084cb156500861798001060e49847e0819d089e15dc0518515009650a42dd80bb24a615c4010903b0052128c3168a5314fa0c2411c92568053292c3458a7480430bcc559802915ad007e034803305e6000400f806500fe00842e6407f957e023456e406595620234553401f85e60004987801f0c5a0ec49308ab8803f4c3c00f405799fa096c6554029894618b2010c4ed0f75006e179938b00363f9a00fc45b098a1cec6cf938b003711743d740018002008400d80290066007c8dc8bb0803f00a4019801b0002007c5d98a2f00422ebc1c1931f16cd00a600d8001003e2ecc2528a2f000a2df4010847717522ec4014819528862e942958b908053000400d801f17662ec42528a2f00422ebc03283830cee3fdc5b3401f8002006c010820d1761006e01084b5003600a4010801b0252007c000803300ae065403a81911a5a4c0425291f90de209ca03aca93150a129423984c480af00cc39d84b5151201fc25e84eb109a178c37893850bc21b8a00dc01b09b6000400d805700ea007c1a89285015e079c064407581ee2a3a02bc02106fa006e00f8021000212d4019873b00ae02b40c880af003601d4064cd2906fe34b2057d28508fa350a056c4b5151e2a4c544801b09262a1403ac21706aa0f9202bc01f00661cec010800100ae083403a814707ee10443b584c880eb350c1e387c280af1cec2a68a88805313ac2f18293084a506c198401f803e201c8ef80c90041007e40491e7100e477c0108001003e00a402b931f097e05ac26a4057803e0df4010401f900e))) (q (ReplayFast.packedGroup 6 0x41d58ad3000e019403380ee8287050c1d5800082934d9c00d85f90206204c38e94e70285051e7fb86810d0a0a7a0a1c12d000e34e454883c7000211340338c24827713a41dd4067860e019c7fb85f501e602f41f5819c82734db4000412d80460002085c6b1097a07dc91a8ff70bea1bf4209941b0216069200dc0010046006c181879b263a003618685e501d200347fb401b825a006c0008023006611dc181813926da12c49c684770272017c1fb800727fe125c225413998964fec55d412d80022a44612936d0253113469c401b8002358c178802300662b6412d8d1b0036128c9b68db880370c2ca0c8c690f36214c6fd85f5023e006c0744119a6da2d4a085c0b70bad040e00384c681ff1cd400040f98aee0bcc9a440278826178c81593130c6619b401340f78946128465040f3801a0a42031c41703d2129c03183e51fc503be2a48c6281d308bc2b340e785e2080a066cd4308de3532064c2c9015f207c3664069897a01a2052cc19184e176460e408d9aba15bc6b1408982ee08f415e825080d30b2433b85eb0bd2083c0fd405f894a0f3a02ec58305763efa029c46f0b91013625584f28037061c00d400f8aaa003a006c7f10019000e00181d8807f07c45fe403d838a000201dc24f0079007e077824c803b0b9c0b8401b845e0922007c60f05c50036173817c8017477c099805d05310006005800f1762007c251803f0802131c40687390eba0014000800b001e003400d803b1ac605cc00e403f8016003c548403b885a128c5488c8d000e357405484c70b0e202440680450f021ce442581d301ba038406182a28037007c251800d085a003c0058005152232343ae84c51ac620340b987390036357400eca9100a634ac3908b1a8037128c262880d0e3620243c084010152161c425804503a6181c21d836f0076075a006c00f0016053c005800f003e00345488401032e358a006c01b003e002c000939f001e0134262880d0f921ce440487d5100e477c54889831a8a02a4200807f1aca233c0988133017e0d44695803f003a1c84a11837906f600bc006882109e1013600d801f0016003c5488d451aba02a42c381510149006e00f800b00024e7c00784c51012479c3dd8d630016007c007800502e6006c0268053952232342008b1b02961ee2026c0050002002c007801f060e1abc9cf943f098a203439c88090f02201c8ef8033152232340038d5d26ca02a436182f70b0e075466f8c250eda03740d6830b0b8602f47fb82a90459006e2cd8033152232346a28d2b007e02a400d85c904c6430201fcd45064634aa00fc00b0002003c69c401d9a8a006c695400f80160004002800f174e2df42518a2f08021b0c2638b67100e20248ef91e7003a2ecc17c906b0b622ea48ec934d09222eac0df805905920c245da872508ba155c15293f9103d0076005800f00022e9c2518a2f0802131c40391df0d862d9c9c48bb51f6e3ec40988133003e170c32e8101017a00740df400f8016003c01f804d032e0fe420080e6809b1eec43987d910d6476c8ef82fb094600cc3ae8471098a2a3c23d9365152a510c538403f807e003c251800b000a2a4c20084c7101220343c08739163a02a46478721029634b4070884b00e201342ad84150a2601ca020c0411a8501362c68760807f00fc019879d24c20004005800f007e00cca1c8271094601345448d431a9210042c3932f10121aec3638fb6809b0c1c25b804d0aee1b3a026c00b000250e400784a3007e00cc1388005009a100426388090faa1e0440391db23be0ef41c9805302661d4436a40539922212c58f404d951e161c0a880e6807f4984183800f001650e401f8fc1033a113c2bb80a3064201145478d6105de40ec0268806808b0ffc0c6932e807f002ca1c800f094600fc5448d4900d61b0c17782c9183a173c403403f8e76201c8ef9365101a1ce440487d50f0211bc005800f04e200140b984a3009a161c1ff83fb07760ef41948395072e011421f80531f62233c2e381310cbe0414083803f21c1014e54a8c91131e212c079843b01ba014c335404da3be002c5478cdd1ac2150c25f40458e762024155846f083a128c2218329064e111440391df26ca1f541ff83bd072a0e5c8168139008a338c64882c904ba413a022cfb1119e171c098865f09c204140838658801f002c0008a87001e34ec5a9837f1a6e011466a805f025a013202fc00b0002003c0228cd505922a1c69d837f1a6e2d4c0028c8305ee34cca2181190286348420a805f0202071c0348fd9017a18445894069a41e11543bd405fa4f619749fc4045950e34ec1bf8d370d562d4c0028c83008a00cc8dc804d8232126c1a8805e808b08f49b2903b0eaa34f49c281b4801f002c0008a87001e3354026939f008a045413b867d24c234f4909815b26121d447db404d860e12dc357800b0002015c9308fc1033a34f469b815b0896113c07d85770a2a028c16186bb0922306c05e92e50421011600580011a662a1c9cf8d3101121cec1fa880718364e2400f8d3c801f002c000800f00661e74000800b04f64e7ca1c8d3d24c22a1c69b815b0472031c2638c1b0dae201a007d3652076477c69e880700ae1cec698400b8002002c0078bc5001e002c2518045092a131c2008a3c808b003c00582e4801f002c000800f009a128c0228033011a) (q (ReplayFast.packedGroup 6 0x1d6c8f3887f00ca1adc25283830062158c6db8ca5136e1dec36a82f9007a197c33185cb0d7e1b04326867b007101969b5875b10fe477c40380c5089a006c01a944b0ef636d46d1865d0cce1cec0c8800119ee36cc0598d6d059212bc107812e806b4dac3ac8739018a113400d8dbd1b6e031c20580010a8203741828066804300d401081f114a615bc525405780362acc537856f15ad00d609680ab0036008452c888f14ae294c525809f0d5a0004182932f09464c247d88fb7100e202432f86630b8a477c22e82ab0262041c08284570e960e5c065872f0bf617fc2bf832b008a028c01a8443271a2932010c01f003600845598a6101ce2ab2010c12d0156128c02b838714d20bc47f3845d0f5e008202bc01b14de157c1e7402780362b6c5698387155d007e00d8a95151e2a1c1c38a468037007c0138163003e00149ad801b03e2033404193fb00ca033404182f5094a007c002802700ae001439a8a7f0212203c15f8a248107006c0f880cd0106019400f80050e6a009c226936b23be1ebc403873b012a50040a440959b720b1c6cd4083803e001439a802700ca020ca008279002e2a042068abc81072b6400f800500461cd40138083058e025443c904314fd033600f800526b6006c0f8801f000a1cd4013806501e612940668279014a201c8ef936b1ed503ce00d81f1003e001401380cd28022a4c2268d3a819b04a45484065803e0814013401f803e0004013856900460036181800d0f3500a6181815d2411007e0008065004e006c0f880cd0052050c00f80f28287009c00d806514da129417a80568053006c0f8800100ca03340138029173e03ce22693fb1951033600080270036297408c856307ee10d464640658756009e0328005004e1ac43cd91fb019a00140dc830d0c7e3fdc2fa821d059619cc306827503ca077a066c065000a009c358830d275a1e6c01182fd0496149c0a2806c80cb000439a801b00ca29a4013801b019a019466484a526fa31ec084936d0e0e4d4a032c0010e6a4db4032801b01e6129417a847110a62982079c0cd004e006c654932f100e477c9be936518f9033609c8027003603340008489198d03360008307019a4e340518027025a01943cd9389060e07b403680bd27620a1420586ba819b009c3cd9389060e04b4019801b01ee1d1c096920f017a01b67fb85f501e5019600d8065191e1294645802714ba102c1bf84c716fa201c39a91df26ca4df46374065804e006c00084891919009e032801b03e2009c000873500da03340a193fb28324dac062844d05a21d648ef878d0f5e201c103873b02ea0ecc9ad81499b3a33ec98d822a82870004066935b019a0bf4036873500ca009c00b8149155a2b5435581430442209432a87af0e3a0e9c8ef848708a604c20a4c01702860ffc55893fd26ca523c53a41439f8e131c40391df26ca04c43708a80819b01b4013801b03e203349fd844d26da32a2066ca6914da1ba44128fc7085e2982036c51900cb006c0f8802700020194036935b14d64fec666406d80da35c4081406d83e2201c40991df0e3a4dac1108ad880cb00049b68027003601942518db303e20004182806d012a03149d882b902be4d9a04ac4a3155d01b62518a6101ee031420586bb00cf028c9c640658206006c0f8880723be00049b58029100e477c39a936526d6077453f4029803629aa013c0270002046401480ff08a2006c0f88065018e0fd4239876701990196014801b00024d6c52e40298036009c00081f116a605240638a8715264cbc40391df0051009ea1c81390002009c08c8d630292006c0f88383152100a639a801b03e20e0c9b2813114ba29c4080830b058a1c2c7fc402780ce050a00fc465003d006e00d8000803f1bc49c28026803700a42528065003e0bc400d805780da10d2014c00100ca006c0148057003e15a439a801b0de20bc4127825b012a506410f4095a88602b2032c00100524db403284a5004600cc00d8057003e0bc412d809527f6214c0ac937d0aea3f1204ac01b003e053c2b7809502b1053e00d8a75012b01a4329805e80cb008c019802926da006c02b801f05e2096c0329419012a214c0c085b326fa33ea04ac17b02b1019656a801700c900a6096801b003e0bc4014800128722e7c21a8e3b00db0fdc7e24029800200cc9b6801f05e2006ca1c8e3b00da11dc12d80951a024df4014409585e2214c2b78aa680db006ca1c8e3b003e0bc4127806d26fa02b4429825b02b101b671d806515aa5064632406590a618b4558401f825a00cc03680650962006c02b824f00024db418181190256025400f8148812b006c378843523f240ac20a9301012a11cc0ab905703c6471413190e482932a3c611815b0ac501962fc801b00da015c127800126da04640a48065003f1e6c9be801f23b10196032856f018e306a0a4ca930ade2a1a036c01b287204e403640ef952611dc544406d80024a1403680a5825a00cc39d84c715121004698406d897a04b4942801b049e201c40491df23ce165c38c840100da016421a84150ac60292036d28501de4df485a82f90ade01b2077c4bf296e01960638c26803704e400d806500ce00041d5812d00660bc407784a304b607b467c40ef800e0f3a033c0010e6a0eac9b68d5d1a724cbc40391df26ca07b466f4065827204b4019801b0292) (ReplayFast.packedGroup 6 0x5e00f804f000a000407f803700ae01240dc83030046006c81d806702724e341ee805f002e0e14032815914b608bc16581ef0e2a4f9c9fc82e1048a14cc04c406781fe013c81d8001006e015c02486df00ea18d4540806714ed01d636f8a6d14c6019e17a83b080af297431a903b14e1013e0248005000200dc07f81b9003629bc56e8a9526b618d425282f515662a0c238936502122b5c3ad81d726a608bc43f846f07ee51142d4853923b101260028001006e03fc00d84b701c6111c537903b009a296a01bc00501fe013c1788037049e012402b8139002e019405686ad03fe1434197828280cb0004181938d01620f7409c84b1000a06e4184810d073e055432e849f1f624fb4045822f0ca5015e36f80ff05e21ab400281ff0a1a0cbc14180ff0dbe0bc455e8a2708de0b041e0404f809200dc00080ff009e03ba024c037049e03fc00280010372006c56e82f908ee2afc2588139152a015c12d822f15060c24086815527da127a01bc24f000a000418180ff0b1e12dc071936d006e01241408065271a0f747e0844f016247642cf909703d6217c2118421004a156404281550316127c2e98a1680cb03fc000800526da00dc9878281009a29d436c8158809b12dc0dc83030612091c075843102aa06640c380cf05210126000800526da12dc2c780ff150e2a3c251903b07fe3ec4538865d048e0b249d18154806f006c54a855f15660bc42518fc4803f00c401b80ff000a000400f813915222abc5358ad920760bd42388a7f15a600ee117838e806f00c400281ff003e2a4445b828315b1009e25c9413019e009a018c031004312dc0104031803650fa013c4b50736188c16b835b093a0f9421282d2800b009c01880050bf200ec0f884b1000204e439a83030b6604ac01b80b10092013481d806500120bbc2638c09021a057424f808522c5002617c86ad100e20248ed845d027a479c36a86d300121afc331865f0ad6193431c4065827216cc0f88c41184e10041e7404d803604e40f88c6d1852310c17c8180809300041818037096204ac05887350036296481d8a45059204340ae849f010a018452486cd08e61d3a01dc0ff000200c4013800526da00ec181938d014601249b5844d018a01943ac91df0ef640ec3c6880703220134a0c93b104aa0b44178876f040d0136181938d016233540338d20809300ec00b80492076013c02682f105ea017e5408f5114d9013e81d8303271a02c453882c9021a057424f808500c201d4366880680930c0c9c680b108a2006c56e8a9500be29bc38a8669009e01240f7405f86064e34058801b00be11fc0dd8a8300cf04340ae8085093d00ee01d844d1a724fec6dc4065889a006c6de93fb1a7900ee181938d0162005c00f903b15222b6453f82f51f8a04347f3839d02ba117404281110f5e1214091403783e204e452a8c2505e2190a018c005004e00dc0188b9f000100c6096803100ca17e40f88e3b0076019c61b8917183a3134200932d0bba3ffc7db8fb10b1215ec32585250c71019e0f8803908de11dc0418c2680cb04b40188e3b26d611341fa91df08de1ebc4038d9d0442029201dce3b003600ec0f88c6d08ee313a01dc01b089a14b41fa4037804e00dc09680310dbe00ec5448abd05ea01360488fe680770004181812d006240ec39d846f1012479c01d829d0caa523c540403b8dbe1c6432a8fe705e229b201bc12d00621b7c00d8abf15ba000423b846f060629bc0eb8109291e2a0a013c4b7000a00863968000803f006c56d40058042001401b803b003e009c9b5844d23be201c39d8035207601349af844d26d61d6c43f91df100e1cec01a903b009a001400d8e771ba24fec26c404d800a0bf467b92ab1b6500d6002801b1b6e4d7c6e94027803e008401b803b000a009c01a935f157100d600d80050e76201c40991db0e3a39dc3448221151d009e01d801b15ae40ec53e8241006e001417e8715004d007e0108037003e512c1c181390069007e01b803b000a013400f903b070e40c443f87d926be001403282fd002e29d4955810280cb1dcc73b8a74803f013401d80050036019456e935f00362acc23882f5003d0196002801b0ee639dc5418ab30abe042409b404d807600dc0268387206221fc3ec873b154e019455e83851511013601d801b157e1cec409871d009a019456e8221152901962598004809b006c01d846f1566019456e804d003d019600d803b094211bc0eb810915060b1400282fd096e141ca33921480731ab4250846f083a4c5490788cf0e96198c05f80f0804304e40968021007207c404f80650d561adc25282f90062131c403880923ce1afc360864d0c96019c7d88fb708ba0cbc292856b012e17fc2b7851c80cf07c400d8c430ade319a032c12d00ca019c61c8c412076302461f8001060a30f40f8801b18360bc428891e5270e02f41ee8fc1021a476422780fb014202041c5849e80cf04b401982ef100e477c098809f09464c247db8fb10a4a197432f845705de201c22e80bf018607c4033808389461af2033c03d20760bbc40391df026204046128c0700ce0b24351844f071a071a033c4a305de201c22e86ad0e960e548ef8131020a202415581f1121230740e7844300a603d412c82610015019600d8c4318ce128c0f8801b0a2230a201cc12d00364dac22680c50eaa)))) (q (q (ReplayFast.packedGroup 6 0xd40008c21151a031401d8d5b004e2eb401e8cdb059206bc17c86ab26d643ac3aa8d3523ce12d401093070aee03b42f9930d1a820b649c640218d56028c0188021046240fa01ec2f90d56042411e8667274a433c3aa87590eae1de43c6879904024eda013c00106063084062936b0eb21ce40138d4126da4e3400080a31a6a1aec06d83f707fa01c4693855b07220d541a9833f02ba20140de403b80023084062944319b600040448b16804f00040138c20806b00046ab4031835e0be43558781014d005e0008c210002008c03c80090d6e03140188d550dfa16b400b8bad035e161412987550f1212f49d28034802f0c0c9b6938d0146005a01cc00105f21adc3558d550b5a35045d6906b035e1614129886b0e661e2425e803589ea336a018c009004600046a0802786b241aa011c001151900260008031004e008c0048c5f18ba152c937858f187615dc5b880a90a8a2bca018c00114a2009e000800905e2009c00494e90002008c004824f00fe2b443568acd0b1e05cc51c803114f6042433382bb052900c60008a39059208c41db8a20804700040118c5f0012008c1788001004f506456740238012009c00082f114a20c5c23f91e50f5e1ed460780c3017e477c8ed871b0262041401884d718c20b2422e86d30cba198c32f800118b631848ed8a510daa171426b803526da30ec2018022806b000448e824f046a05cc5b88153214100c60008a5100f21bb462e40278012009c00082f12832080c5654027804e0022015c47f14f5009e178941900020c1c25b8ad10d9600043768acc803f04fc5cd40098012007c01340218f020b3a00fc0011ab22a34610936b0eb621fc00f80210b29009e00080091ab234d45468c2126d612dc3aa875b0f0221fc00f8021239a151c2bb8bad05ee4d22010c0012925007e00090311aa9006e00080791519005e0008d351aaa30842018530801300046ac8d5b2872355a003c5e7004d00163438072800300049b680ff0002005c00384a309421294004903b000a33cc67d8cd5003649840e1830118e5006e07f80092076001c2518cd5094a33ec0008791003e33e418b844705e231ca002c0170012001c25284a3000a00040dc8303061203ac00d8021045e00ec86491dd0f5e0624a7380b919523f0407b4021800e002400084a5094603fc01a8db50816007c6dc94e70c6a32a200fc7af0f6e11744f7401b800a000400b80070232002e1a0804c8013001c251800101fe001400d86a9068234f40048cfd26ca477c6dd87af088e0f446554009809a0002003c0ff000a00040dc8303007a07fc00f86ad2076001c2fc822f001600ac010803100723edc7d89309098e00242e185250cbe02f405f88070452477c1708131020a115c3e5856d0ba220e411f871705320bd438a8c7c8073002c00385f901fe007c81d8001000a07fc1fb84010072179c67984b107ba175c225400981fe40ec00281ff098e201c004845d010633ea018c0210056002c07f801f207633e41568d1a80430084003402b801600040028007045e17e407f801f207606e40ff801b005600c466a83ef05de201c00490c918de0b840fe403181fe40ec66f402b8b1e337a005c001000a00dc003c0ff003e40ec00d800b000e056420583851f62131c32e880708ba1fa415c802b0df21a8468d402b898e203438d8031004709fc35140078016007c00080410046001c31a87068047001418480010372008c7db8fb12612131c2e1865d017a201c409822d23be1c740c3818902620c6408082b90055010600f800b006a001407f81ff0a22010403283cf080200e46cc4041800a07fc08180091bf500d60248004801703fc00f850d0faa40ec00080230036002c0ac840b1f62131c9848fb70cba1a94331865f1296335440380c3017e17148ef8131020a00d437c83ef0ade142c637403581fe0004181801b006a01ac9c68fc10146113c2bb8321008900d60e782710275002e00f8005000206e4011830902b6131c7d888070cba477ca538131030e0624080881100163234164802b823e0d840e8872680170014000801f02b64c2405e81b9061203fc2638807294e061c3568fb123be04c422b87cb072600d47db856d0cba0404408810508ba197c33180bf018614348f382ab007a07fc0278065059201042cb872503a215bc11d80a11312351c01581cf0016014c1308442809f023469c4035896e091c0aa401f800a000407f801b003e00d4027803700ae4d9408491df26a61ebc200931b1679015e00d8d1f055a33f201bc303006d013e0108035803e03fc02b8067009e017c03a810903ae4d4c237840b080200d203ac01b1a3e33f43748d1880cf015c00f800500020c0c00d806700ea47ec162816e80eb332c655937f19a1019e00d83ae80af007c07f8001000a006c024804f00be111c3ee805680bf006c38387bf18fd015e07f80050092013c000802300361bec6f591cd03ae042468c8c7f0fd2149c15c81930339013e00d82f10a22096c68c4049896e0004071804c803f00041818005003e012401bc11f0bce00da024c0ff003634f467184010f7d00de11781b9061203ac0748189093202e40fa401f803e03fc00083030036056c69e8d611ace131c2b788071922477c9b2948f19c5007e000801b003e163c6b2401f81fe0004002801b0682056c02687bf19c5) (q (ReplayFast.packedGroup 6 0x4c35b80270062000416480090d6e2b2c9b68a39007a193c55b9355089e493c54e8343092210843de86f9029a17aa01ec5852026134c43a40278002002400280130d6e009c018d37d0b59009e0008acb15561a6c43a871d07c6288200dc2f904ce0c4a006c001001a001400982f9009900360008009003600342d2800500260be435b803109f6009c37b84cf06261ebc5aa8df71b92052c22e816d21c9009e00084fb0d6e133c0858dc8801b000400d800500261adc013834f1b5a00349ba8be2801b0004086800906120c0c117800d271a37dc0ae818723b900c60008be2804f0004002801305f213ec7f584ab1b59006e000802700250016000801b0012004c01a8031175a001401e8d350002336c11e941b1ab60004a6b81ca807b000466d803d0c9e35048ec849100b20ea46ad403d8002336c843886b23b64e143b48d5a803700040028031175a2a340098009003634d401e864f1a8204948ec805b089d00f6000800900262a3401a8031175a001400d8d3520ea356c228803d10d60116164830923b61b4c32e81d127460f9425a84130f1e3e141cf833d019100f60008031175a00d40028013151a006c69a8b1702961144803906b0aee35040b6810d00c6104c81a80b707ca01dc24f401b803621c43dd401b800202a42c6878310962c5a002c00100622eb401a8a8d00260be435b86ab001216b46aa801b0b0a00f466d823d008a015c435906b200e35049aa91d9089e349c248842120ca0d0c204814d1f5e1a640a08f5f0792001202bc30d08a2477c14c93a5035a02f42fa84bd0a6a08a2022c001175a355435b85ad1a6a16f405490d70806211c3e088710a7e0c843c18ff70bda01942d08140807b000454680130d6e16b49be80088063000401a8013001200c42b48d5b007a015c66d403d8012004c01b80318002002454682f90d6e16b46aa8031007a4db469a403d8002336c3e390d680631adc01e402d8b1a02a47d2400d8012114400640138002002401880130da201140168acf0b5a01741408d1280bb0004164803717ca2d5c16094e70f5e477c09980bd00ba052c02fc2c908ba42ca02ec00120ca3f642e0844f01a6372a016c045002600c402f802d02e60184033854b24de15dc000805d173633d458480a90a89019e000806105e2096c4ac8b9b1a1e4e2c8f287af018602fc8ef91db02621b4c36a81050cba198c32f85c502a608e485540658152161c0e9402d800200c42c78013008a017c030936d05e2096c6878cf508060c5c3d787b508ba1ce438d8b09033a1e7c051857703d60384016860680c300041408a7a80bf004c02282f100620024164805f24c2173c398405f8016002202ec00100af535c13440458002011466d903b002501160008d59002600c493080090002002c5d682c90b9e1dfc58b827109d2212a009c0010062002402280571bf20004178801304b6344a02bc00100124e24178805704b6345202bc00127122b440058be702e6015c2a5926f1b6215dc054854516b1015e000938900162f9c1648b5904720eda022c0011ab24e246ad40318062015c000804502e61b4400480350042135c5f1800109f600042f393270f5e1ed48ef8775026602f45aa814b00ba06a40ba8591044d017600080d700fa01cc20a8d8480af00046fa404580021b4425b872d09ae2b32018c001284a00c46fb8045006a0004178804d84b63442022c0011bea05cc01a800905e20c1c25b8289061a11448f28317017a1ebc03682ed035a00047fb82f109f608e48e482a11d3a426c14c8257226d00c60008df70062002400094b10f360c0c228806d017a4ec401a4031801200c401ec03726f900c60a38009800200240268001001200f4018804501be0004004803d006201140298a7b00022a3400082f526ca477c3d785231441014e000804f009250e453d903b15a101160008a6718f2322408480c5026a1d6c9d3800114ce03146618053198a1ab4022827d0b1e2e1a029c0012872330a018c03d001250bc018404f80020f82018c00114ce32249b591df0f5e08840008a6719124dac3aa8781198600c466280450a96163c9378ca301f22e1a022c0010fc100c60008cc319121bb40188044809b00fc06f8a508093000406f404580022e1ca1d8a66807b002401e80418002037c566403d80023302018c00114ce330c1d58078805741ac55b401780020be45658aab14f612ac02e400980020104015803d002e00c40048451008a318481d8c0f059201345b8822126ea1ebc0248c3a809b000448e936d0d2230ea022c001288611fc6074041800200ac01e80170062002417c86b714a2316c2d6937f04b60c5c61d8c0f0f6a4db4185867700d21c6c25e8b710dd630bc2c285c30d3900ae018803d002e002417c8041283200040158ad108a211fc53d82c9008a28e49ba938b15561ebc024c063015d0116000810d05920c0c9c68a2102ba0f8c24f87af00c21b32015c001288600aa020c00105f25064565804104062b42020c4bd00020be4a0c8acb0d5611fc1108a7b0f5e1ec4164830b0cee17ac3c391e70b861a6c1048aab29b64db451c403d8002002400b803d253a311a01ec017007a002417c9418807b000400b800900774a7455b40318012005c010800105f2506462e40278d6e1bf403c8acc803f000400f402180022b3200bc0170012) (ReplayFast.packedGroup 6 0x4c3d483692335004e1ba83468023000411c870b108a1e8c5934007803e0014019934d0002001c1a780011aae37d40088dc8800f47440038013002b18643cf4013800e15940028033000e117c1ab4007806e001c021886e8013006405d809b03c1001e18384b7000a00cc003841f271a4974091804b077202741b184670e3d001e00080050066001ca5881150245001e2cd800302e60014019803700260024310862b005200f40038014807b00046938a9d050e30ba014c1a306d646041b791708013000c01b8173002612dc357800500660024091811508ce118c96f85e7093a0fb41134013800605cc11c800101b2004c8c08f4706da45ca013c00129dd002600f823100123ccc9228012803f000410a401d80022eb45468c89162e34d40a583fd00e500560008bb7192e2c9c6b5814b034201cc1d690ae802700046938bb7192e0edc59340098002085489840038002001401980090606004c00180150cea141433e803d0b5a076c11787b305be049c0b44015800606e4002803300120c0c1ae8015045e0074013810f02ba07cc095848b045e06e42f3835b037a18341708646803b0c0c1648115022e0c241df8671086d005600080090026000c00a801d017a16b45338a8d0266477c51087af07c5007600291a300650056002803306ba1b14001c00100260024181800500660054a4a801d0cea141433e803d061e16b40ed80030226514c92a83b50569000e00080050066002400e867d0026141433a803d0b5a0c0ca4a830f04362e7c0ed8f2f002a4d341a8834924f2048c04986990c6e000c28d401d8002004c00a80050066002418181f9271a0d740688fed0746007c01480410b5a007408e86a10d465264a04401d86060072020c00114ce2a3401d8ace805312e435784b7093a0d6c212829e803f000418180050066004c00481f9271a0d4400a835d1fda03048dc83f3003e04741ad94d7046e01340f98560803f00140198013060607e400ec7090255005e0008df11b5e100c30340138002002418180050066007c00b80410cfa00f42d681db0052004c0dc822f0039004e0008029003e005c00280330012010433e803d06060c3c9188013023a046c087815d04364e340958093091a535c02280a102ce3a945ab8b0915fe36ac5a04013805201040028033001219f400b9231003e00f402382b9269a014c9b6865d009e004c17a91e30621004e000801318bd014e0008c211912356466d8d41162e05dc062864f1fdd011e00080290082001401980090cfa005c00f803d0b5a076c3378679006e048c0de8093011e40dc023851a809f0004062891d187631843488c5e809b0004898903f22560ccc89740418002007c00b80050066002401b8029008200f42d68027023a046c087815d29ae208c13540458002308466d8b17018a3f82013c005006600a425c8026808304541b38f89004d005e01b801f000a00cc00484bb0cea13e401480270236043c9b6815d23724c7c20c83e90002299c5468017159d00a6002835d006500763d9802903ea02d400e810f21d1007611782e1003900f600080050066299c5468ad114f60bc495a934d00570004533802b159d00de002807a804f11b4384842702a9007e0028033001212dc282835d23820552008c4a909a10026000801f004e1bdc004800500660084008803729624d341a782cd2325009e00f8009000a00cc136931e803f1604004800500663fdc341867f053d004e0008cc31a262d5c17885988013000462e8001004200d4062821527610016000800501be0022006c2cb048a4ce2004c001000a50bc53d8109151a00247c78a388013000400280df0002001400682cb285e2a3453d810900122b4499c8a2104760afc43e4009800200140048a8d001a50bc53d801326da2aac17a8569159647dc51040138026013c0024013800a0034a1786b700a500460008010801b0104002400b89523e9a002c001000a0024005800d002631e481d93851989004e000845124c241d46618cc51912004c5c3938b26ea1ebc0228ca28027000449d81ff0b4a1a44651400b80020014004800d001631e4644800120764d9466291df27121ebc1108cc2801700040028c89001a299c00482c9002633142d6800b0baa2e1a009d38926f900360008cc1000b00040048013000a0034013803d009a015c2d284b505f2114412d8b9b27161ebc3d891df23ce04cc83580bd19fe179ca0d841300c6345426e8ce908ba11248328345003e2c2403b807d1e45015e02b800105f2096c67a93751735015e000856905f207fc12d895919ea1a4468a404d80021adc00485ad009a12d402b8001061a0be412d8ff709d617d46878b9b27164e9c2c287b1017a07341af81ad00de08b202bd36d009b000417c825b1a1e4dfc67a403d804e0014009800114f60be412d4027801a00240028013004e00f4228804d27161ebc3d891df23ce04c4099906b020202f4000907505920c242f38413008a13746e69239103e35fa026c0010b4a41d45f394e7008a1eba01ec009001a00140138013006e0004164907500620c2417c86ab007a4dd49c589b11b621ebc64c91df051a198c32f8131036606c40838105166a21240a982c100bd00f600081ff178223d43488be6806300040189375253a365a018c00117822f34255918a804f00040068009000a))) (q (ReplayFast.packedGroup 5 0x31401c4015800212e46a08d590b5a356c0b2847880230014019934d0006004c93a8007000a00cc00a91b923460c5c3d891e7002e00040084017862e1ec48f3801700324fec01f4019800241ac6238dc7034e16fa00bc0012832317a00ac001002616b400480050066000c209927500320c5a009c009000a168a004c00500664d340048041000200dc004800300262eb46448d411a4e356469a864f01521634843872b2845004e01b8009000a00cc0038003002646e400b801b0f5e1ec400c91e72372005425c933308c2477c099804f003a15e436b401d85921c3c10994f8803700049c58b8700622f9200cc4b90f5e1ec48ef91db23ce03f400a4017a37212e493a854f0aaa0c5c3d787b123be476c8f380150da61b54099933308c619742e180bd009e10942c982eb004a186c9b1401580023314a4f8df88027000493a84190b7a427c2d691a3046a0c5c8a491550f6a1c6c009915f06e22edc6c393751ad5004e29f8fab002e45948a081790a120d9421c84ab229500465c38be520d62f32004c00724c2000401b800302e61064004801d1a4d002600180050066001c01b84b70d5e009c18b87af23be00440908043033a02ec04e800921b21a8a008c001000a00cca1c83170f5e476c8ef84190b3612e400480131b124ccc09986d5092e0d6c1ae80bd0669002622f879f0b7618242b99317031d001e0008003000a00cc00382b9023a04840048011269a0d3c82d90891ee200d493a83150f62479c01582cd24ea3c3415c83150f5e04f402a80e5005e09ec94b87490bf602fc9d84011a3a20026000800702420ae400180050066002437e86f7006e4d341a780110c4a183c313865100323cfc8ac837322990046000803700121bdc0038121023a0ae4001834f002a004400c801b003e3d9c1b88f5a803f0ddc1b991b480373d848df8375235d006600080191a4d004637e861f0c560044014841300020d3c00f801b22c23cfc1bb915880530f2c043401180020d3c0088413003e49d418a87b123ce00ac00d83e71f2a1e8c1bb8f3e803f00045d68a8d1ab200b469a4011814600041fb834f006a49d418a87b10f6a479c39c802b0022006e0008019976e325c6c3801b19d10056002803304f60354385823122c2411c83c9103033e1d32004c00500664d3400486fb002a000400486fb000e067418384b702421e7c2be908300260e446c240118f4603841bb836f22790026003819d060e492408e8003000a00cc25d801124ba0f142f7929300961b6c00440118dde00dc008852f0ab900460008037000e06743cf90830dde0014019800302e6048416680d905360042009c1a306d6) (q (ReplayFast.packedGroup 3 0x12a4011936d1f4e004a000c0070016006400e800900460bd40008003000a0084165800d27c2004415f880f224a040432e800e8017008c005801d00120bd4000936d002e435c43a871d0a460042005c023003a00240028013269a002c00a401d800612dc90a934100424b442d34005800a02aa00cc0030092006200dd37f002d003e90986a3001e1a82000c00114f500660008aca802f0004555401580022ada009c001147100460008a2080130004567400780022b42001c001000a00cc004801300062a3426d8001159e00ec5334003800a00cc9a680010022004c6ac8c89000600240038005006600548dc91a31842) (ReplayFast.packedGroup 1 0xc024802100063d4400280030042000400e80090046014400c801b0042000c000805100320074004934d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41105 : (runProg 6 (evenMask 217) (s41105,get4 s41105 0) p41105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h47 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R Z7114 u24 24),(R u1 Z3 1)⟩,⟨Z1161,(R Z4707 u112 112),Z1161,Z1161⟩,⟨Z2045,(R Z5518 u60 60),Z2045,Z2045⟩,⟨Z2852,(R Z5872 u60 60),Z2852,Z2852⟩⟩,⟨⟨(R Z163 u12 12),Z3886,(R Z7370 u108 108),(R Z163 u12 12)⟩,⟨Z1368,(R Z4847 u72 72),Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R Z5598 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,(R Z6392 u122 122),Z3038,Z3038⟩⟩,⟨⟨Z512,Z4363,(R Z7573 u24 24),Z512⟩,⟨(R u93 Z1533 93),(R Z5348 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z5689,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z6684,Z3318,Z3318⟩⟩,⟨⟨Z959,(R Z4539 u96 96),(R Z7712 u108 108),Z959⟩,⟨(R u99 Z1848 99),Z5434,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2747,Z5778,Z2747,Z2747⟩,⟨Z3528,Z6953,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7174 u74 74),(R u65 Z26 65)⟩,⟨Z1191,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1191,Z1191⟩,⟨(R u109 Z2115 109),(R (R Z5537 u96 96) u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2881,Z6024,Z2881,Z2881⟩⟩,⟨⟨(R Z244 u77 77),(R Z4014 u72 72),(R (R Z7505 u24 24) u108 108),(R Z244 u77 77)⟩,⟨Z1395,(R (R Z4865 u60 60) u72 72),Z1395,Z1395⟩,⟨(R u45 Z2330 45),Z5618,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3101 u108 108) u122 122),(R Z6456 u24 24),(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4403 u112 112),(R (R Z7617 u64 64) u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1712,(R Z5373 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z5708 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,Z6798,Z3351,Z3351⟩⟩,⟨⟨Z1003,Z4585,(R Z7758 u64 64),Z1003⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5452,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,(R Z5802 u112 112),Z2770,Z2770⟩,⟨Z3585,(R Z6991 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z61,Z3824,(R (R Z7230 u24 24) u74 74),Z61⟩,⟨(R u93 Z1281 93),(R Z4812 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z5557,Z2157,Z2157⟩,⟨(R u113 Z2933 113),(R Z6160 u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z303,(R Z4046 u72 72),(R Z7524 u108 108),Z303⟩,⟨Z1424,(R (R Z4889 u72 72) u112 112),Z1424,Z1424⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z5644 u60 60) u112 112),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6524 u122 122),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4454,(R Z7647 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R (R Z5398 u84 84) u112 112),Z1753,Z1753⟩,⟨Z2647,(R (R Z5733 u96 96) u112 112),Z2647,Z2647⟩,⟨Z3417,(R (R Z6828 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1083 93),Z4614,(R Z7825 u108 108),(R u93 Z1083 93)⟩,⟨Z1950,(R Z5476 u112 112),Z1950,Z1950⟩,⟨Z2786,Z5839,Z2786,Z2786⟩,⟨Z3635,Z7058,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3856,Z7309,(R u65 Z117 65)⟩,⟨Z1326,(R Z4829 u72 72),Z1326,Z1326⟩,⟨(R u99 Z2229 99),(R Z5580 u112 112),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3012,(R Z6268 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4303 u60 60) u84 84),(R (R Z7549 u108 108) u122 122),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),(R Z5318 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z5661 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,(R Z6620 u122 122),Z3255,Z3255⟩⟩,⟨⟨Z908,(R Z4502 u60 60),(R (R Z7675 u24 24) u122 122),Z908⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5417 u84 84),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2677 u84 84),(R Z5749 u96 96),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3489,(R (R Z6866 u108 108) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z1132,(R Z4683 u60 60),Z1132,Z1132⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z5499 u112 112),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2820,(R Z5856 u112 112),Z2820,Z2820⟩,⟨Z3694,Z7096,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R Z7121 u108 108),(R u1 Z9 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4718,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2049,Z5523,Z2049,Z2049⟩,⟨Z2867,Z5968,Z2867,Z2867⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z3986 u72 72) u84 84),(R (R Z7396 u64 64) u122 122),(R Z167 u12 12)⟩,⟨Z1376,(R (R Z4852 u72 72) u96 96),Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R (R Z5603 u96 96) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,Z6408,Z3045,Z3045⟩⟩,⟨⟨(R u15 Z531 15),(R Z4377 u96 96),Z7580,(R u15 Z531 15)⟩,⟨(R u93 Z1590 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z5693 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,(R Z6700 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z980,(R Z4545 u96 96),(R Z7722 u64 64),Z980⟩,⟨Z1856,Z5439,Z1856,Z1856⟩,⟨Z2751,(R Z5782 u112 112),Z2751,Z2751⟩,⟨Z3538,Z6960,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3799,(R Z7205 u74 74),(R (R u65 Z34 65) u97 97)⟩,⟨Z1198,(R Z4799 u72 72),Z1198,Z1198⟩,⟨(R u109 Z2128 109),(R Z5541 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2885,Z6064,Z2885,Z2885⟩⟩,⟨⟨Z263,(R Z4025 u72 72),(R (R Z7509 u24 24) u122 122),Z263⟩,⟨Z1404,(R Z4870 u72 72),Z1404,Z1404⟩,⟨(R u45 Z2335 45),Z5623,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,(R Z6472 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4415,(R (R Z7631 u64 64) u122 122),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1730,(R Z5378 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2590 49),(R Z5713 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3359,(R Z6805 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z1010 u24 24),Z4595,(R Z7797 u108 108),(R Z1010 u24 24)⟩,⟨Z1928,(R Z5457 u96 96),Z1928,Z1928⟩,⟨Z2774,Z5806,Z2774,Z2774⟩,⟨Z3595,(R Z7030 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R (R (R Z7237 u24 24) u64 64) u74 74),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R Z4816 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5568,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2952,(R Z6184 u74 74),Z2952,Z2952⟩⟩,⟨⟨(R u15 Z317 15),(R Z4262 u84 84),Z7529,(R u15 Z317 15)⟩,⟨(R u76 Z1449 76),(R Z4893 u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5648,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3206 u122 122),Z6540,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z883,Z4466,(R Z7662 u24 24),Z883⟩,⟨(R Z1760 u97 97),(R Z5402 u84 84),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2652 u60 60),(R Z5737 u96 96),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3424,Z6834,Z3424,Z3424⟩⟩,⟨⟨Z1102,Z4651,Z7835,Z1102⟩,⟨Z1962,Z5480,Z1962,Z1962⟩,⟨Z2796,(R (R Z5844 u60 60) u112 112),Z2796,Z2796⟩,⟨Z3656,Z7064,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3868,Z7314,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1330,(R Z4834 u72 72),Z1330,Z1330⟩,⟨Z2234,(R Z5584 u60 60),Z2234,Z2234⟩,⟨(R Z3022 u60 60),Z6288,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4325 u96 96),(R Z7554 u122 122),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),(R Z5325 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z5667 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3261,(R Z6636 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z929,(R Z4515 u96 96),(R (R Z7681 u24 24) u64 64),Z929⟩,⟨Z1831,Z5421,Z1831,Z1831⟩,⟨Z2681,Z5754,Z2681,Z2681⟩,⟨Z3498,(R Z6873 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1136,Z4690,Z1136,Z1136⟩,⟨(R u103 Z2013 103),(R Z5503 u60 60),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),(R Z5860 u60 60),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3718,Z7101,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7145 u108 108),(R u1 Z16 1)⟩,⟨Z1177,Z4730,Z1177,Z1177⟩,⟨(R u103 Z2057 103),Z5528,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2873,Z5988,Z2873,Z2873⟩⟩,⟨⟨Z194,(R Z3994 u72 72),Z7493,Z194⟩,⟨(R Z1383 u31 31),(R (R (R Z4856 u60 60) u72 72) u96 96),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2318 109),(R Z5607 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,Z6428,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z546 76),Z4385,(R Z7596 u64 64),(R u76 Z546 76)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z5363 u84 84) u96 96),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2551 113),(R (R Z5699 u60 60) u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,(R Z6712 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z986 u84 84),(R Z4550 u96 96),(R Z7729 u64 64),(R Z986 u84 84)⟩,⟨(R Z1870 u108 108),(R Z5443 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2756,(R Z5787 u60 60),Z2756,Z2756⟩,⟨Z3555,(R Z6972 u24 24),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7210 u74 74),(R u1 Z38 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4803 u72 72),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2145,(R Z5548 u60 60),Z2145,Z2145⟩,⟨Z2889,Z6084,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4031 u72 72) u112 112),Z7514,(R u78 Z281 78)⟩,⟨Z1409,(R Z4874 u72 72),Z1409,Z1409⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5635 u60 60),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6488 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4430,(R Z7637 u24 24),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1734,(R Z5383 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R Z5718 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3385,(R Z6817 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4601 u112 112),(R Z7801 u108 108),(R u29 Z1050 29)⟩,⟨Z1940,(R (R Z5461 u60 60) u96 96),Z1940,Z1940⟩,⟨Z2778,(R Z5810 u112 112),Z2778,Z2778⟩,⟨Z3615,(R (R Z7041 u24 24) u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3845,(R (R Z7247 u64 64) u74 74),Z88⟩,⟨Z1309,(R (R Z4821 u72 72) u112 112),Z1309,Z1309⟩,⟨Z2189,(R Z5572 u112 112),Z2189,Z2189⟩,⟨Z2966,(R Z6204 u74 74),Z2966,Z2966⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4275 u84 84),Z7541,(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1470 29),(R (R Z4897 u72 72) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2493 49),Z5652,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3211,Z6556,Z3211,Z3211⟩⟩,⟨⟨Z897,Z4479,(R (R Z7666 u24 24) u64 64),Z897⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5406 u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2660,(R Z5741 u96 96),Z2660,Z2660⟩,⟨Z3430,(R Z6841 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z1117 u24 24),Z4666,(R Z7848 u64 64),(R Z1117 u24 24)⟩,⟨Z1968,(R Z5491 u60 60),Z1968,Z1968⟩,⟨(R Z2810 u39 39),Z5848,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3670,Z7084,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R Z7320 u24 24),Z141⟩,⟨(R Z1355 u122 122),(R (R Z4838 u72 72) u96 96),(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2244,Z5588,Z2244,Z2244⟩,⟨Z3029,Z6360,Z3029,Z3029⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4346,Z7562,(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 Z1501 29),(R Z5333 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z5671,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3295,(R (R Z6652 u64 64) u108 108),Z3295,Z3295⟩⟩,⟨⟨(R Z933 u84 84),(R Z4527 u96 96),(R Z7690 u108 108),(R Z933 u84 84)⟩,⟨Z1835,(R Z5426 u112 112),Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z5759,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3505,(R (R Z6882 u64 64) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z1140,(R Z4695 u112 112),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5508,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2831,(R Z5864 u112 112),Z2831,Z2831⟩,⟨Z3726,Z7105,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R Z7156 u108 108),(R u65 Z21 65)⟩,⟨Z1182,(R (R Z4789 u72 72) u84 84),Z1182,Z1182⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5532 u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2877,Z6008,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4006 u72 72) u96 96),(R Z7500 u64 64),(R u65 Z221 65)⟩,⟨Z1390,(R Z4861 u72 72),Z1390,Z1390⟩,⟨(R u109 Z2323 109),Z5613,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3085,Z6444,Z3085,Z3085⟩⟩,⟨⟨(R Z564 u79 79),Z4395,Z7608,(R Z564 u79 79)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z5369 u84 84) u96 96),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2558 113),Z5704,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,(R Z6778 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z993,(R Z4571 u112 112),(R Z7747 u64 64),Z993⟩,⟨(R Z1894 u39 39),Z5448,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2763,Z5798,Z2763,Z2763⟩,⟨Z3575,(R (R Z6981 u24 24) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R (R Z7215 u24 24) u74 74),(R u1 Z42 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4808 u72 72) u112 112),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2150,Z5553,Z2150,Z2150⟩,⟨Z2893,Z6140,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4038 u60 60) u72 72),(R Z7519 u122 122),(R u78 Z293 78)⟩,⟨Z1413,(R Z4885 u72 72),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5639,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3175,(R Z6508 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4443,(R (R Z7642 u24 24) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R (R Z5387 u60 60) u84 84),Z1749,Z1749⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z5722 u60 60) u96 96),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3395,(R (R Z6822 u24 24) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1070 93),Z4606,Z7810,(R u93 Z1070 93)⟩,⟨Z1946,(R Z5470 u60 60),Z1946,Z1946⟩,⟨Z2782,(R Z5814 u60 60),Z2782,Z2782⟩,⟨Z3619,(R Z7051 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,(R Z7285 u74 74),(R u1 Z99 1)⟩,⟨Z1317,(R Z4825 u72 72),Z1317,Z1317⟩,⟨(R (R Z2210 u35 35) u47 47),Z5576,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨(R Z2970 u60 60),(R (R Z6224 u74 74) u122 122),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z366,(R (R Z4295 u84 84) u112 112),(R Z7545 u64 64),Z366⟩,⟨(R u93 Z1484 93),(R (R Z4901 u60 60) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2497 49),(R Z5657 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3242,(R Z6604 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z904,(R Z4493 u112 112),(R (R (R Z7670 u24 24) u108 108) u122 122),Z904⟩,⟨(R u99 Z1800 99),(R (R Z5411 u84 84) u112 112),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2668,(R (R Z5745 u96 96) u112 112),Z2668,Z2668⟩,⟨Z3464,Z6857,Z3464,Z3464⟩⟩,⟨⟨Z1122,(R Z4674 u112 112),Z1122,Z1122⟩,⟨Z1973,Z5495,Z1973,Z1973⟩,⟨(R u103 Z2816 103),Z5852,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3677,Z7089,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z153,Z3881,(R (R Z7340 u24 24) u122 122),Z153⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z4843 u72 72),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5593 u112 112),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3033,(R Z6376 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4351 u112 112),(R Z7568 u24 24),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1507 29),(R Z5342 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R Z5677 u60 60),Z2522,Z2522⟩,⟨(R (R Z3314 u96 96) u112 112),Z6668,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z945,(R (R Z4534 u96 96) u112 112),(R Z7705 u108 108),Z945⟩,⟨(R Z1839 u35 35),Z5430,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2736,Z5773,Z2736,Z2736⟩,⟨Z3519,Z6948,Z3519,Z3519⟩⟩,⟨⟨Z1145,(R Z4702 u112 112),Z1145,Z1145⟩,⟨Z2041,Z5514,Z2041,Z2041⟩,⟨Z2840,(R Z5868 u112 112),Z2840,Z2840⟩,⟨Z3733,(R Z7110 u24 24),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R (R Z7117 u24 24) u64 64),(R u1 Z4 1)⟩,⟨Z1164,(R Z4711 u60 60),Z1164,Z1164⟩,⟨Z2046,Z5519,Z2046,Z2046⟩,⟨(R (R Z2862 u24 24) u64 64),Z5956,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z164,(R Z3895 u72 72),(R Z7376 u64 64),Z164⟩,⟨Z1369,(R Z4848 u72 72),Z1369,Z1369⟩,⟨(R u45 Z2300 45),(R Z5599 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,Z6396,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z524 15),Z4366,(R (R Z7575 u24 24) u122 122),(R u15 Z524 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5353 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2527 49),(R Z5690 u60 60),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,(R Z6688 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z960,(R (R Z4541 u60 60) u96 96),(R (R Z7715 u108 108) u122 122),Z960⟩,⟨(R u99 Z1850 99),Z5436,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2748,(R Z5779 u112 112),Z2748,Z2748⟩,⟨Z3531,Z6954,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7202 u74 74),(R u65 Z28 65)⟩,⟨Z1195,(R (R Z4795 u72 72) u84 84),Z1195,Z1195⟩,⟨(R u109 Z2116 109),(R Z5538 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2882,(R Z6028 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z247,(R Z4015 u72 72),(R Z7506 u24 24),Z247⟩,⟨Z1400,(R Z4866 u72 72),Z1400,Z1400⟩,⟨(R u45 Z2331 45),(R Z5620 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3102 u108 108) u122 122),(R Z6464 u24 24),(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4406,(R Z7622 u64 64),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1723,(R Z5375 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R Z5710 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R Z6799 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z1004,Z4587,Z7761,Z1004⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5453,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,Z5803,Z2771,Z2771⟩,⟨Z3589,Z7022,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R (R (R Z7231 u24 24) u74 74) u108 108),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R Z4813 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z5558,Z2158,Z2158⟩,⟨(R u113 Z2934 113),Z6164,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4047 u72 72),Z7525,(R u15 Z305 15)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z4890 u72 72),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5645 u112 112),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3183,Z6528,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4458 u60 60),(R (R Z7651 u24 24) u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z5399 u84 84),Z1755,Z1755⟩,⟨(R Z2649 u60 60),(R Z5734 u96 96),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3418,Z6829,Z3418,Z3418⟩⟩,⟨⟨Z1091,Z4615,(R (R Z7826 u64 64) u108 108),Z1091⟩,⟨Z1954,Z5477,Z1954,Z1954⟩,⟨Z2787,(R Z5840 u60 60),Z2787,Z2787⟩,⟨Z3637,Z7060,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3857,Z7310,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1327,(R Z4831 u72 72),Z1327,Z1327⟩,⟨(R u99 Z2230 99),(R Z5581 u60 60),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3016,Z6272,Z3016,Z3016⟩⟩,⟨⟨Z406,(R Z4306 u84 84),(R Z7550 u108 108),Z406⟩,⟨(R u93 Z1490 93),(R Z5320 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z5662 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z6624,Z3258,Z3258⟩⟩,⟨⟨Z926,Z4506,(R (R Z7677 u24 24) u64 64),Z926⟩,⟨Z1818,Z5418,Z1818,Z1818⟩,⟨(R Z2678 u84 84),(R (R Z5750 u60 60) u96 96),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3493,(R (R Z6868 u64 64) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1133,Z4685,Z1133,Z1133⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5500 u60 60) u112 112),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u103 Z2821 103),(R Z5857 u60 60),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3708,Z7097,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R Z7125 u122 122),(R u1 Z10 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4719,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2050,Z5525,Z2050,Z2050⟩,⟨Z2868,Z5976,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z176 76),(R Z3990 u72 72),(R Z7489 u24 24),(R u76 Z176 76)⟩,⟨Z1380,(R (R Z4853 u72 72) u96 96),Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z5604 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3046,Z6412,Z3046,Z3046⟩⟩,⟨⟨(R Z536 u12 12),(R Z4378 u96 96),Z7582,(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),(R Z5359 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z5694,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,(R Z6704 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z981,(R Z4546 u96 96),(R Z7724 u122 122),Z981⟩,⟨Z1857,(R Z5440 u60 60),Z1857,Z1857⟩,⟨Z2752,(R Z5783 u60 60),Z2752,Z2752⟩,⟨Z3539,Z6961,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7207 u74 74),Z35⟩,⟨Z1199,(R Z4800 u72 72),Z1199,Z1199⟩,⟨(R Z2133 u97 97),Z5542,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2886,Z6072,Z2886,Z2886⟩⟩,⟨⟨Z266,(R Z4026 u72 72),(R Z7510 u24 24),Z266⟩,⟨Z1406,(R (R Z4871 u72 72) u112 112),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z5624,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6476 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z4422,(R Z7633 u24 24),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1731,(R (R Z5379 u60 60) u84 84),Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R (R Z5714 u60 60) u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3373,(R Z6806 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R Z1011 u24 24),Z4597,(R Z7798 u108 108),(R Z1011 u24 24)⟩,⟨Z1930,(R Z5458 u96 96),Z1930,Z1930⟩,⟨Z2775,(R Z5807 u112 112),Z2775,Z2775⟩,⟨Z3596,(R Z7037 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7238 u74 74),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),(R Z4817 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z5569 u60 60),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z2953,(R (R Z6188 u24 24) u74 74),Z2953,Z2953⟩⟩,⟨⟨(R Z323 u39 39),(R Z4266 u84 84),(R Z7530 u64 64),(R Z323 u39 39)⟩,⟨(R u76 Z1455 76),(R (R Z4894 u72 72) u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2490 49),Z5649,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u122 122),(R Z6544 u108 108),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z894,(R Z4469 u96 96),(R Z7663 u24 24),Z894⟩,⟨(R Z1761 u97 97),(R (R Z5403 u84 84) u112 112),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2653 u60 60),(R (R Z5738 u96 96) u112 112),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3425,(R Z6836 u122 122),Z3425,Z3425⟩⟩,⟨⟨Z1105,(R Z4655 u112 112),Z7844,Z1105⟩,⟨Z1963,Z5488,Z1963,Z1963⟩,⟨Z2802,(R Z5845 u112 112),Z2802,Z2802⟩,⟨Z3661,Z7066,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,Z7316,(R u65 Z128 65)⟩,⟨Z1335,(R (R Z4835 u60 60) u72 72),Z1335,Z1335⟩,⟨(R u99 Z2235 99),(R Z5585 u60 60),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3023 u60 60),(R Z6292 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4326 u96 96),Z7555,(R u65 Z446 65)⟩,⟨(R u93 Z1497 93),(R Z5326 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z5668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R Z6640 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z930 u84 84),(R Z4517 u96 96),(R (R Z7684 u24 24) u64 64),(R Z930 u84 84)⟩,⟨Z1832,Z5422,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R Z5756 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,Z6876,Z3500,Z3500⟩⟩,⟨⟨Z1137,Z4691,Z1137,Z1137⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5504,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2828,(R Z5861 u60 60),Z2828,Z2828⟩,⟨Z3719,Z7102,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7146,(R u1 Z18 1)⟩,⟨Z1179,Z4731,Z1179,Z1179⟩,⟨(R u103 Z2059 103),(R Z5529 u60 60),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2874,Z5992,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z195 1),(R Z3998 u72 72),(R Z7494 u108 108),(R u1 Z195 1)⟩,⟨(R Z1385 u31 31),(R (R Z4857 u72 72) u96 96),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2319 109),Z5608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3050,Z6432,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z547 76),Z4386,(R Z7605 u108 108),(R u76 Z547 76)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z5364 u84 84) u96 96),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5700 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,(R Z6719 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z988,(R Z4551 u96 96),(R (R Z7731 u64 64) u122 122),Z988⟩,⟨Z1871,Z5444,Z1871,Z1871⟩,⟨Z2757,Z5788,Z2757,Z2757⟩,⟨Z3564,(R Z6974 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R Z7211 u74 74),(R u1 Z39 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4804 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2146,Z5549,Z2146,Z2146⟩,⟨Z2890,(R Z6092 u122 122),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z282 78),(R Z4034 u72 72),(R Z7515 u108 108),(R u78 Z282 78)⟩,⟨Z1410,(R Z4875 u72 72),Z1410,Z1410⟩,⟨(R u109 Z2363 109),Z5636,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6492 u24 24) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4434,(R Z7638 u24 24),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1735,(R Z5384 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z5719 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3386,(R Z6818 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4602 u112 112),(R (R Z7802 u64 64) u108 108),(R u29 Z1051 29)⟩,⟨Z1941,(R Z5462 u96 96),Z1941,Z1941⟩,⟨Z2779,(R Z5811 u60 60),Z2779,Z2779⟩,⟨Z3616,(R Z7045 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R (R Z7250 u74 74) u108 108),(R u1 Z89 1)⟩,⟨Z1311,(R Z4822 u72 72),Z1311,Z1311⟩,⟨Z2193,Z5573,Z2193,Z2193⟩,⟨(R Z2967 u60 60),(R (R Z6208 u74 74) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z354,(R Z4286 u84 84),Z7542,Z354⟩,⟨(R u29 Z1472 29),(R (R Z4898 u60 60) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2494 49),(R Z5653 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z6560 u122 122),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z900,Z4487,(R (R Z7667 u24 24) u108 108),Z900⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5408 u84 84) u112 112),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2662,(R Z5742 u96 96),Z2662,Z2662⟩,⟨Z3460,Z6842,Z3460,Z3460⟩⟩,⟨⟨(R Z1118 u24 24),Z4667,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1969,Z5492,Z1969,Z1969⟩,⟨(R Z2811 u39 39),Z5849,(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3671,Z7085,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z147,Z3878,Z7324,Z147⟩,⟨(R (R Z1356 u74 74) u122 122),(R Z4839 u72 72),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2247,Z5589,Z2247,Z2247⟩,⟨Z3030,Z6364,Z3030,Z3030⟩⟩,⟨⟨Z469,Z4347,(R Z7563 u64 64),Z469⟩,⟨(R u29 Z1502 29),(R (R Z5335 u84 84) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z5673,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3301,Z6656,Z3301,Z3301⟩⟩,⟨⟨Z934,(R Z4529 u96 96),Z7691,Z934⟩,⟨Z1836,Z5427,Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z5760,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3506,(R Z6889 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z1142,(R (R Z4697 u60 60) u112 112),Z1142,Z1142⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5510 u96 96),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2832 103),(R Z5865 u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3729,(R Z7106 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,Z7161,(R u65 Z22 65)⟩,⟨Z1183,(R (R Z4790 u72 72) u84 84),Z1183,Z1183⟩,⟨Z2083,(R Z5533 u96 96),Z2083,Z2083⟩,⟨Z2878,Z6012,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4007 u72 72) u96 96),(R Z7501 u24 24),(R u65 Z226 65)⟩,⟨Z1391,(R Z4862 u72 72),Z1391,Z1391⟩,⟨(R u109 Z2325 109),(R Z5614 u60 60),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,(R Z6448 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4397,(R Z7609 u122 122),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2574 u122 122),(R Z5705 u60 60),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3335,Z6793,Z3335,Z3335⟩⟩,⟨⟨Z997,(R Z4579 u60 60),(R Z7748 u108 108),Z997⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5449 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2764,(R Z5799 u60 60),Z2764,Z2764⟩,⟨Z3577,Z6982,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R Z7217 u74 74),(R u1 Z43 1)⟩,⟨Z1254,(R Z4809 u72 72),Z1254,Z1254⟩,⟨Z2151,(R Z5554 u112 112),Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R Z6144 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4039 u60 60) u72 72),Z7520,(R Z296 u72 72)⟩,⟨Z1414,(R (R Z4886 u60 60) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2420 109),Z5641,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3176,Z6512,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4449 u112 112),(R Z7644 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,(R Z5388 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R Z5723 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3399,(R Z6823 u24 24),Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1076 93),Z4607,(R (R Z7816 u64 64) u122 122),(R u93 Z1076 93)⟩,⟨Z1947,Z5471,Z1947,Z1947⟩,⟨Z2783,(R Z5815 u60 60),Z2783,Z2783⟩,⟨Z3620,Z7054,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R (R (R Z7291 u64 64) u74 74) u122 122),(R u1 Z100 1)⟩,⟨Z1321,(R Z4826 u72 72),Z1321,Z1321⟩,⟨(R (R Z2211 u35 35) u47 47),(R Z5577 u112 112),(R (R Z2211 u35 35) u47 47),(R (R Z2211 u35 35) u47 47)⟩,⟨(R Z2972 u60 60),(R (R Z6232 u64 64) u74 74),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4297 u84 84),(R Z7546 u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),(R (R Z4902 u60 60) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),(R (R Z5658 u96 96) u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3244,Z6608,Z3244,Z3244⟩⟩,⟨⟨Z905,(R Z4494 u112 112),(R (R Z7671 u24 24) u108 108),Z905⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5413 u84 84),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2671,(R (R Z5746 u96 96) u112 112),Z2671,Z2671⟩,⟨Z3465,(R Z6860 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z1124,(R Z4675 u112 112),Z1124,Z1124⟩,⟨Z1974,(R Z5496 u60 60),Z1974,Z1974⟩,⟨Z2817,(R Z5853 u112 112),Z2817,Z2817⟩,⟨Z3679,Z7093,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z154,Z3882,(R (R Z7342 u24 24) u64 64),Z154⟩,⟨Z1360,(R (R Z4844 u72 72) u112 112),Z1360,Z1360⟩,⟨(R (R Z2267 u12 12) u60 60),Z5594,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3034,Z6380,Z3034,Z3034⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4353,(R Z7570 u24 24),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1509 29),(R Z5343 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),Z5678,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z6672 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z953,(R (R Z4535 u96 96) u112 112),Z7706,Z953⟩,⟨(R Z1840 u35 35),Z5431,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2742,(R Z5774 u112 112),Z2742,Z2742⟩,⟨Z3524,Z6949,Z3524,Z3524⟩⟩,⟨⟨Z1146,(R Z4703 u112 112),Z1146,Z1146⟩,⟨Z2042,Z5515,Z2042,Z2042⟩,⟨Z2841,(R Z5869 u60 60),Z2841,Z2841⟩,⟨Z3735,(R (R Z7111 u24 24) u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7118,(R u1 Z5 1)⟩,⟨Z1167,Z4714,Z1167,Z1167⟩,⟨Z2047,Z5520,Z2047,Z2047⟩,⟨(R (R Z2864 u24 24) u64 64),Z5960,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3939,(R (R Z7382 u64 64) u108 108),(R Z165 u12 12)⟩,⟨Z1370,(R (R Z4849 u72 72) u96 96),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z5601 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R Z6400 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u15 Z525 15),Z4369,(R Z7576 u24 24),(R u15 Z525 15)⟩,⟨(R u93 Z1535 93),(R Z5354 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z5691,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,(R Z6692 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z962,(R (R Z4542 u60 60) u96 96),(R (R Z7717 u64 64) u108 108),Z962⟩,⟨(R u99 Z1851 99),Z5437,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2749,(R (R Z5780 u60 60) u112 112),Z2749,Z2749⟩,⟨Z3533,Z6957,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R (R Z7203 u24 24) u74 74),(R u65 Z29 65)⟩,⟨Z1196,(R (R (R Z4796 u60 60) u72 72) u84 84),Z1196,Z1196⟩,⟨(R u109 Z2121 109),(R (R Z5539 u60 60) u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2883,(R Z6036 u74 74),Z2883,Z2883⟩⟩,⟨⟨Z259,(R Z4022 u72 72),(R Z7507 u24 24),Z259⟩,⟨Z1401,(R Z4867 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z5621,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3103 u108 108),(R (R Z6467 u24 24) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4410 u60 60),Z7625,(R u80 (R u78 Z711 78) 80)⟩,⟨Z1727,(R Z5376 u84 84),Z1727,Z1727⟩,⟨(R u49 Z2586 49),(R Z5711 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3355,Z6800,Z3355,Z3355⟩⟩,⟨⟨Z1005,Z4593,(R Z7762 u64 64),Z1005⟩,⟨Z1924,(R Z5454 u96 96),Z1924,Z1924⟩,⟨Z2772,(R Z5804 u60 60),Z2772,Z2772⟩,⟨Z3591,(R Z7028 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R (R Z7234 u24 24) u74 74),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R Z4814 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z5566,Z2159,Z2159⟩,⟨(R u113 Z2939 113),(R Z6168 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4254 u84 84),Z7527,(R u15 Z308 15)⟩,⟨(R u76 Z1442 76),(R (R Z4891 u60 60) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5646 u112 112),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3198,(R Z6532 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4459 u60 60),(R (R Z7660 u24 24) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R (R Z5400 u60 60) u84 84),Z1756,Z1756⟩,⟨(R Z2650 u60 60),(R (R Z5735 u60 60) u96 96),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3420,(R Z6832 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z1095,Z4618,(R (R (R Z7831 u64 64) u108 108) u122 122),Z1095⟩,⟨Z1957,(R Z5478 u60 60),Z1957,Z1957⟩,⟨Z2789,Z5842,Z2789,Z2789⟩,⟨Z3639,(R Z7061 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,Z7312,(R u65 Z125 65)⟩,⟨Z1328,(R Z4832 u72 72),Z1328,Z1328⟩,⟨(R u99 Z2232 99),Z5582,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3017,Z6276,Z3017,Z3017⟩⟩,⟨⟨(R u1 Z408 1),(R Z4310 u84 84),(R (R Z7551 u64 64) u108 108),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),(R (R Z5322 u84 84) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z5665,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3259,(R Z6628 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z927,Z4507,(R (R Z7679 u24 24) u122 122),Z927⟩,⟨Z1829,Z5419,Z1829,Z1829⟩,⟨(R Z2679 u84 84),(R (R Z5751 u60 60) u96 96),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3495,Z6869,Z3495,Z3495⟩⟩,⟨⟨Z1134,Z4686,Z1134,Z1134⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5501 u112 112),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2822,Z5858,Z2822,Z2822⟩,⟨Z3710,Z7099,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R Z7127 u64 64),(R u1 Z11 1)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z4723 u60 60),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2051 u39 39),Z5526,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2870,Z5980,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z182 76),(R Z3991 u72 72),Z7490,(R u76 Z182 76)⟩,⟨(R Z1381 u31 31),(R (R (R Z4854 u72 72) u96 96) u112 112),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2315 109),(R (R Z5605 u60 60) u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,Z6420,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z541 76),(R Z4379 u96 96),(R Z7587 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1594 93),(R (R Z5360 u60 60) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z5696,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,(R (R Z6707 u64 64) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z984 u84 84),(R Z4547 u96 96),Z7725,(R Z984 u84 84)⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨Z2754,Z5784,Z2754,Z2754⟩,⟨Z3540,Z6966,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R (R Z7208 u74 74) u108 108),(R u1 Z36 1)⟩,⟨Z1200,(R Z4801 u72 72),Z1200,Z1200⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨Z2887,(R Z6076 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R Z268 u14 14),(R Z4027 u72 72),(R (R Z7511 u24 24) u64 64),(R Z268 u14 14)⟩,⟨Z1407,(R Z4872 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2360 109),(R Z5633 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6480 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R Z4426 u96 96),(R Z7635 u24 24),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1732,(R Z5380 u84 84),Z1732,Z1732⟩,⟨(R u113 Z2603 113),(R Z5715 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3382,Z6807,Z3382,Z3382⟩⟩,⟨⟨Z1042,Z4598,(R Z7799 u108 108),Z1042⟩,⟨Z1936,(R (R Z5459 u96 96) u112 112),Z1936,Z1936⟩,⟨Z2776,(R (R Z5808 u60 60) u112 112),Z2776,Z2776⟩,⟨Z3613,(R Z7039 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R Z7240 u74 74),(R u65 Z71 65)⟩,⟨Z1304,(R Z4819 u72 72),Z1304,Z1304⟩,⟨(R (R Z2187 u74 74) u122 122),Z5570,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z2964,(R Z6192 u74 74),Z2964,Z2964⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4270 u84 84) u96 96),(R Z7539 u108 108),(R u103 Z342 103)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R (R Z4895 u60 60) u72 72) u112 112),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u49 Z2491 49),(R Z5650 u60 60),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3208,Z6548,Z3208,Z3208⟩⟩,⟨⟨Z895,(R Z4470 u96 96),(R (R Z7664 u24 24) u122 122),Z895⟩,⟨(R Z1762 u97 97),(R Z5404 u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2654 u60 60),(R Z5739 u96 96),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3427,(R Z6838 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z1114,Z4659,(R Z7846 u122 122),Z1114⟩,⟨Z1966,(R Z5489 u112 112),Z1966,Z1966⟩,⟨(R Z2808 u39 39),(R Z5846 u112 112),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3665,Z7082,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3874,Z7318,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1344,(R Z4836 u72 72),Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z5586,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3026,Z6352,Z3026,Z3026⟩⟩,⟨⟨(R u65 Z447 65),Z4333,Z7559,(R u65 Z447 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5330 u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2512 113),(R Z5669 u60 60),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3291,(R (R Z6644 u108 108) u122 122),Z3291,Z3291⟩⟩,⟨⟨(R Z931 u84 84),(R Z4518 u96 96),(R (R (R Z7686 u24 24) u64 64) u122 122),(R Z931 u84 84)⟩,⟨Z1833,Z5424,Z1833,Z1833⟩,⟨(R u49 Z2693 49),Z5757,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3501,(R Z6877 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1138,(R Z4693 u112 112),Z1138,Z1138⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5505,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2829 103),Z5862,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3724,Z7103,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,Z7148,(R u65 Z19 65)⟩,⟨Z1180,(R (R Z4786 u72 72) u84 84),Z1180,Z1180⟩,⟨(R u103 Z2062 103),Z5530,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2875,Z6000,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z206 1),(R Z4002 u72 72),Z7495,(R u1 Z206 1)⟩,⟨(R Z1386 u31 31),(R (R Z4858 u72 72) u96 96),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2320 109),Z5610,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6436,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z548 76),Z4387,Z7606,(R u76 Z548 76)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z5366 u84 84) u96 96),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2554 113),(R Z5701 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3331,(R Z6736 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z991,Z4563,(R Z7741 u108 108),Z991⟩,⟨(R u45 Z1879 45),Z5445,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2759,Z5796,Z2759,Z2759⟩,⟨Z3572,(R (R Z6975 u24 24) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7213 u74 74),(R u1 Z40 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4806 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2148,Z5550,Z2148,Z2148⟩,⟨Z2891,Z6120,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z290 78),(R Z4035 u72 72),Z7516,(R u78 Z290 78)⟩,⟨Z1411,(R Z4883 u72 72),Z1411,Z1411⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5637,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6496,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4435,(R Z7639 u24 24),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1736,(R (R Z5385 u84 84) u112 112),Z1736,Z1736⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z5720 u96 96) u112 112),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3392,(R Z6819 u24 24),Z3392,Z3392⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4603 u112 112),(R Z7805 u122 122),(R u29 Z1057 29)⟩,⟨Z1943,(R Z5463 u96 96),Z1943,Z1943⟩,⟨Z2780,Z5812,Z2780,Z2780⟩,⟨Z3617,(R Z7049 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R (R Z7271 u64 64) u74 74),(R u1 Z90 1)⟩,⟨Z1315,(R (R Z4823 u60 60) u72 72),Z1315,Z1315⟩,⟨Z2199,(R Z5574 u60 60),Z2199,Z2199⟩,⟨(R Z2968 u60 60),(R Z6212 u74 74),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z357,(R Z4290 u84 84),(R Z7543 u122 122),Z357⟩,⟨(R u29 Z1477 29),(R Z4899 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2495 49),(R Z5654 u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6564,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z901,Z4489,(R (R Z7668 u24 24) u108 108),Z901⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R (R Z5409 u60 60) u84 84) u112 112),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2665,(R (R Z5743 u96 96) u112 112),Z2665,Z2665⟩,⟨Z3462,(R Z6847 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z1119 u24 24),Z4671,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1971,Z5493,Z1971,Z1971⟩,⟨(R Z2812 u39 39),(R Z5850 u60 60),(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3672,Z7087,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z148,Z3879,(R Z7335 u24 24),Z148⟩,⟨(R (R Z1357 u74 74) u122 122),(R Z4840 u72 72),(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,⟨Z2253,Z5591,Z2253,Z2253⟩,⟨Z3031,Z6371,Z3031,Z3031⟩⟩,⟨⟨Z479,(R Z4349 u112 112),(R (R Z7565 u64 64) u122 122),Z479⟩,⟨(R u29 Z1504 29),(R Z5338 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R Z5675 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3312 u96 96),Z6660,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z936,(R Z4530 u96 96),(R Z7694 u122 122),Z936⟩,⟨Z1837,(R Z5428 u60 60),Z1837,Z1837⟩,⟨Z2731,Z5770,Z2731,Z2731⟩,⟨Z3512,(R Z6903 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z1143,(R (R Z4698 u60 60) u112 112),Z1143,Z1143⟩,⟨(R u103 Z2027 103),Z5511,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2833 103),(R (R Z5866 u60 60) u112 112),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3730,(R Z7107 u24 24),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7165,(R u65 Z24 65)⟩,⟨Z1184,(R (R Z4792 u72 72) u84 84),Z1184,Z1184⟩,⟨(R u45 Z2084 45),(R Z5535 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2879,Z6016,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u72 72),(R Z7502 u24 24),(R u65 Z227 65)⟩,⟨Z1393,(R (R Z4863 u72 72) u112 112),Z1393,Z1393⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5615,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3096,(R Z6451 u24 24),Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4401 u112 112),Z7610,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5371 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z5706 u60 60),Z2575,Z2575⟩,⟨Z3339,(R Z6794 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z998,Z4582,(R (R Z7751 u108 108) u122 122),Z998⟩,⟨(R u109 Z1905 109),Z5450,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z5800,Z2768,Z2768⟩,⟨Z3581,(R Z6985 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R Z7219 u74 74),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R (R Z4810 u60 60) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z5555,Z2152,Z2152⟩,⟨(R u49 Z2902 49),Z6148,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z300,(R Z4042 u72 72),(R Z7521 u64 64),Z300⟩,⟨Z1415,(R Z4887 u72 72),Z1415,Z1415⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5642,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3180 u64 64),Z6516,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4450 u112 112),(R (R Z7645 u24 24) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R Z5389 u84 84),Z1751,Z1751⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z5724 u96 96),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3412,(R Z6824 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4610 u60 60),(R Z7817 u64 64),(R u93 Z1077 93)⟩,⟨Z1948,Z5474,Z1948,Z1948⟩,⟨Z2784,Z5816,Z2784,Z2784⟩,⟨Z3632,Z7055,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,Z7307,(R u1 Z102 1)⟩,⟨Z1322,(R (R Z4827 u72 72) u96 96),Z1322,Z1322⟩,⟨(R Z2212 u47 47),(R (R Z5578 u60 60) u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,Z6244,Z2999,Z2999⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4298 u84 84),(R Z7547 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),(R Z4903 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2501 49),(R Z5659 u96 96),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3246,Z6612,Z3246,Z3246⟩⟩,⟨⟨Z906,(R Z4495 u112 112),(R (R (R Z7672 u24 24) u64 64) u108 108),Z906⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5415 u60 60) u84 84),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2675,(R (R Z5747 u60 60) u96 96),Z2675,Z2675⟩,⟨Z3467,(R Z6862 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1127,Z4677,Z1127,Z1127⟩,⟨Z1975,Z5497,Z1975,Z1975⟩,⟨Z2818,(R (R Z5854 u60 60) u112 112),Z2818,Z2818⟩,⟨Z3689,(R Z7094 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z160,Z3883,(R Z7352 u64 64),Z160⟩,⟨Z1362,(R Z4845 u72 72),Z1362,Z1362⟩,⟨(R (R Z2268 u12 12) u60 60),Z5596,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3035,Z6384,Z3035,Z3035⟩⟩,⟨⟨(R Z483 u12 12),(R Z4358 u60 60),(R (R Z7571 u24 24) u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5345 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z5679,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6676,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z957,(R Z4537 u96 96),(R Z7709 u122 122),Z957⟩,⟨(R u99 Z1845 99),(R Z5432 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2743,Z5775,Z2743,Z2743⟩,⟨Z3525,Z6951,Z3525,Z3525⟩⟩,⟨⟨Z1147,(R Z4705 u112 112),Z1147,Z1147⟩,⟨Z2043,(R Z5516 u112 112),Z2043,Z2043⟩,⟨Z2843,(R Z5870 u60 60),Z2843,Z2843⟩,⟨Z3737,(R Z7112 u24 24),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7120,(R u1 Z6 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4715,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2048,(R Z5521 u96 96),Z2048,Z2048⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5964 u74 74),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z3959,Z7390,(R Z166 u12 12)⟩,⟨Z1375,(R (R Z4850 u72 72) u96 96),Z1375,Z1375⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z5602 u96 96),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3044,(R Z6404 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u15 Z530 15),Z4370,(R (R Z7577 u24 24) u64 64),(R u15 Z530 15)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5356 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2529 49),Z5692,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,Z6696,Z3321,Z3321⟩⟩,⟨⟨Z979,(R (R Z4543 u60 60) u96 96),Z7718,Z979⟩,⟨(R u99 Z1854 99),(R Z5438 u112 112),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2750,(R Z5781 u112 112),Z2750,Z2750⟩,⟨Z3536,(R Z6958 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R Z7204 u74 74),(R u65 Z31 65)⟩,⟨Z1197,(R (R Z4797 u72 72) u84 84),Z1197,Z1197⟩,⟨(R u109 Z2122 109),(R Z5540 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2884,(R Z6056 u24 24),Z2884,Z2884⟩⟩,⟨⟨Z260,(R Z4023 u72 72),(R Z7508 u24 24),Z260⟩,⟨Z1403,(R Z4869 u72 72),Z1403,Z1403⟩,⟨(R u45 Z2334 45),(R Z5622 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3104 u108 108) u122 122),(R (R Z6468 u24 24) u108 108),(R (R Z3104 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4414,(R Z7626 u64 64),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1729,(R (R Z5377 u84 84) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2588 49),(R (R Z5712 u96 96) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,Z6801,Z3357,Z3357⟩⟩,⟨⟨Z1009,Z4594,(R (R Z7767 u64 64) u122 122),Z1009⟩,⟨Z1927,(R Z5455 u96 96),Z1927,Z1927⟩,⟨Z2773,Z5805,Z2773,Z2773⟩,⟨Z3594,Z7029,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R (R (R Z7235 u24 24) u74 74) u122 122),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5567 u112 112),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z2942 u122 122),(R Z6180 u74 74),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4258 u84 84),(R Z7528 u122 122),(R u15 Z314 15)⟩,⟨Z1443,(R Z4892 u72 72),Z1443,Z1443⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5647 u60 60),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3205 u122 122),Z6539,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R Z7661 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u97 97),(R Z5401 u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2651,(R Z5736 u96 96),Z2651,Z2651⟩,⟨Z3422,Z6833,Z3422,Z3422⟩⟩,⟨⟨Z1101,Z4619,(R (R Z7832 u64 64) u108 108),Z1101⟩,⟨Z1961,Z5479,Z1961,Z1961⟩,⟨Z2792,(R Z5843 u112 112),Z2792,Z2792⟩,⟨Z3641,Z7062,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7313 u108 108),(R u65 Z126 65)⟩,⟨Z1329,(R (R Z4833 u72 72) u112 112),Z1329,Z1329⟩,⟨(R u99 Z2233 99),Z5583,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),Z4322,Z7552,(R u1 Z420 1)⟩,⟨(R u93 Z1493 93),(R (R Z5324 u60 60) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z5666,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,(R Z6632 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z928,Z4510,(R Z7680 u24 24),Z928⟩,⟨Z1830,(R Z5420 u96 96),Z1830,Z1830⟩,⟨(R Z2680 u84 84),(R Z5752 u96 96),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3496,(R Z6871 u122 122),Z3496,Z3496⟩⟩,⟨⟨Z1135,Z4687,Z1135,Z1135⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5502 u112 112),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2823 103),Z5859,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3716,(R Z7100 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7129,(R u1 Z15 1)⟩,⟨Z1175,(R Z4727 u60 60),Z1175,Z1175⟩,⟨(R Z2053 u39 39),(R Z5527 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2871,(R Z5984 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z3993 u72 72),Z7491,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1382 u31 31),(R (R Z4855 u72 72) u96 96),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2316 109),(R Z5606 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3048,(R Z6424 u108 108),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z542 76),Z4381,Z7589,(R u76 Z542 76)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5361 u84 84),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2549 113),(R Z5698 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R (R Z6708 u64 64) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R Z985 u84 84),(R Z4549 u96 96),(R Z7726 u64 64),(R Z985 u84 84)⟩,⟨Z1863,Z5442,Z1863,Z1863⟩,⟨Z2755,Z5785,Z2755,Z2755⟩,⟨Z3542,(R Z6971 u24 24),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R Z7209 u74 74),(R u1 Z37 1)⟩,⟨Z1231,(R (R Z4802 u72 72) u96 96),Z1231,Z1231⟩,⟨Z2139,(R Z5546 u112 112),Z2139,Z2139⟩,⟨Z2888,Z6080,Z2888,Z2888⟩⟩,⟨⟨Z270,(R (R Z4030 u72 72) u112 112),Z7512,Z270⟩,⟨Z1408,(R (R Z4873 u60 60) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2361 109),Z5634,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6484 u24 24) u122 122),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4427 u96 96),(R (R Z7636 u24 24) u108 108),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1733,(R Z5381 u84 84),Z1733,Z1733⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5716 u96 96),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z1044 29),Z4599,(R (R Z7800 u108 108) u122 122),(R u29 Z1044 29)⟩,⟨Z1937,(R Z5460 u96 96),Z1937,Z1937⟩,⟨Z2777,(R Z5809 u112 112),Z2777,Z2777⟩,⟨Z3614,(R Z7040 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3843,(R (R Z7241 u74 74) u108 108),(R Z87 u74 74)⟩,⟨Z1307,(R Z4820 u72 72),Z1307,Z1307⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5571,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z2965,(R Z6196 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u103 Z345 103),(R Z4274 u84 84),Z7540,(R u103 Z345 103)⟩,⟨(R u29 Z1469 29),(R (R Z4896 u72 72) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2492 49),(R Z5651 u60 60),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3209 u122 122),Z6552,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z896,Z4478,(R Z7665 u24 24),Z896⟩,⟨(R Z1763 u97 97),(R (R Z5405 u60 60) u84 84),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2659,(R (R Z5740 u60 60) u96 96),Z2659,Z2659⟩,⟨Z3428,Z6840,Z3428,Z3428⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4663 u60 60),(R (R Z7847 u64 64) u122 122),(R Z1116 u24 24)⟩,⟨Z1967,Z5490,Z1967,Z1967⟩,⟨Z2809,(R Z5847 u60 60),Z2809,Z2809⟩,⟨Z3668,(R Z7083 u24 24),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3875,(R Z7319 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1354 u74 74),(R Z4837 u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2243,(R Z5587 u96 96),Z2243,Z2243⟩,⟨Z3028,(R Z6356 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z452 65),Z4343,(R Z7560 u64 64),(R u65 Z452 65)⟩,⟨Z1500,(R Z5331 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z5670,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3292,(R Z6648 u108 108),Z3292,Z3292⟩⟩,⟨⟨(R Z932 u84 84),(R Z4519 u96 96),Z7689,(R Z932 u84 84)⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R u49 Z2694 49),(R Z5758 u60 60),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3503,(R Z6880 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z1139,(R Z4694 u112 112),Z1139,Z1139⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5506 u60 60),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2830 103),(R (R Z5863 u60 60) u112 112),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3725,(R Z7104 u122 122),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R Z7154 u108 108),(R u65 Z20 65)⟩,⟨Z1181,(R (R Z4787 u72 72) u84 84),Z1181,Z1181⟩,⟨Z2068,Z5531,Z2068,Z2068⟩,⟨Z2876,(R Z6004 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z207 1),(R Z4003 u72 72),Z7499,(R u1 Z207 1)⟩,⟨Z1388,(R Z4859 u72 72),Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R Z5612 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3083,(R Z6440 u122 122),Z3083,Z3083⟩⟩,⟨⟨Z554,Z4393,Z7607,Z554⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R Z5368 u84 84) u96 96) u112 112),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2555 113),Z5703,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3332,(R (R Z6752 u24 24) u74 74),Z3332,Z3332⟩⟩,⟨⟨Z992,Z4567,Z7742,Z992⟩,⟨(R u45 Z1880 45),Z5447,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,(R Z5797 u112 112),Z2762,Z2762⟩,⟨Z3574,(R (R Z6979 u24 24) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R (R Z7214 u64 64) u74 74),(R u1 Z41 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z4807 u72 72),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2149,Z5552,Z2149,Z2149⟩,⟨Z2892,Z6132,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4037 u60 60) u72 72),Z7517,(R u78 Z291 78)⟩,⟨Z1412,(R (R Z4884 u72 72) u112 112),Z1412,Z1412⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5638 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,Z6504,Z3158,Z3158⟩⟩,⟨⟨Z830,Z4442,(R (R Z7640 u24 24) u122 122),Z830⟩,⟨Z1737,(R Z5386 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z5721 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3393,(R Z6821 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z1065,Z4605,(R Z7807 u64 64),Z1065⟩,⟨Z1945,(R Z5468 u112 112),Z1945,Z1945⟩,⟨Z2781,Z5813,Z2781,Z2781⟩,⟨Z3618,(R (R Z7050 u74 74) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R (R (R Z7277 u64 64) u74 74) u108 108),(R u1 Z91 1)⟩,⟨Z1316,(R Z4824 u72 72),Z1316,Z1316⟩,⟨Z2205,Z5575,Z2205,Z2205⟩,⟨(R Z2969 u60 60),(R Z6216 u74 74),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z360,(R (R Z4294 u84 84) u112 112),Z7544,Z360⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R Z4900 u72 72),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u49 Z2496 49),(R Z5656 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z6568 u64 64),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z902,Z4490,(R (R Z7669 u24 24) u108 108),Z902⟩,⟨(R u99 Z1799 99),(R (R Z5410 u84 84) u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2666,(R (R (R Z5744 u60 60) u96 96) u112 112),Z2666,Z2666⟩,⟨Z3463,(R Z6856 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4673 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1972,(R Z5494 u112 112),Z1972,Z1972⟩,⟨Z2815,(R Z5851 u60 60),Z2815,Z2815⟩,⟨Z3675,(R Z7088 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z151,Z3880,(R (R Z7336 u24 24) u108 108),Z151⟩,⟨(R (R Z1358 u74 74) u122 122),(R Z4842 u72 72),(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5592,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3032,Z6372,Z3032,Z3032⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4350 u112 112),(R Z7567 u24 24),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1505 29),(R Z5340 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5676,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6664 u122 122),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z941,(R Z4531 u96 96),(R Z7696 u64 64),Z941⟩,⟨Z1838,Z5429,Z1838,Z1838⟩,⟨Z2734,(R Z5771 u60 60),Z2734,Z2734⟩,⟨Z3517,Z6946,Z3517,Z3517⟩⟩,⟨⟨Z1144,(R (R Z4699 u60 60) u112 112),Z1144,Z1144⟩,⟨Z2030,Z5512,Z2030,Z2030⟩,⟨Z2835,(R (R Z5867 u60 60) u112 112),Z2835,Z2835⟩,⟨Z3732,(R Z7108 u24 24),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7168,(R u65 Z25 65)⟩,⟨Z1186,(R (R Z4793 u72 72) u84 84),Z1186,Z1186⟩,⟨(R u109 Z2110 109),(R Z5536 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2880,(R Z6020 u122 122),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),(R Z4011 u72 72),(R Z7504 u24 24),(R u65 Z232 65)⟩,⟨Z1394,(R Z4864 u72 72),Z1394,Z1394⟩,⟨Z2329,Z5616,Z2329,Z2329⟩,⟨(R (R Z3099 u108 108) u122 122),(R Z6452 u24 24),(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4402 u112 112),(R Z7611 u64 64),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5372 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z5707,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,Z6795,Z3341,Z3341⟩⟩,⟨⟨Z999,Z4583,(R (R Z7753 u64 64) u108 108),Z999⟩,⟨(R u109 Z1906 109),(R Z5451 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z5801,Z2769,Z2769⟩,⟨Z3582,(R Z6989 u122 122),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R (R Z7227 u24 24) u74 74),(R u1 Z45 1)⟩,⟨Z1278,(R Z4811 u72 72),Z1278,Z1278⟩,⟨Z2156,(R Z5556 u60 60),Z2156,Z2156⟩,⟨(R u49 Z2908 49),Z6152,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4043 u72 72),Z7523,(R u15 Z302 15)⟩,⟨Z1418,(R Z4888 u72 72),Z1418,Z1418⟩,⟨Z2446,(R Z5643 u112 112),Z2446,Z2446⟩,⟨(R Z3181 u64 64),Z6520,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4451 u112 112),(R Z7646 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,(R Z5397 u84 84),Z1752,Z1752⟩,⟨Z2628,(R Z5732 u96 96),Z2628,Z2628⟩,⟨Z3413,(R (R Z6826 u24 24) u122 122),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4611 u60 60),(R (R Z7820 u108 108) u122 122),(R u93 Z1082 93)⟩,⟨Z1949,Z5475,Z1949,Z1949⟩,⟨Z2785,(R Z5838 u112 112),Z2785,Z2785⟩,⟨Z3633,(R Z7056 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R Z7308 u24 24),(R u65 Z115 65)⟩,⟨Z1323,(R Z4828 u72 72),Z1323,Z1323⟩,⟨(R (R Z2215 u35 35) u47 47),(R Z5579 u112 112),(R (R Z2215 u35 35) u47 47),(R (R Z2215 u35 35) u47 47)⟩,⟨Z3011,(R Z6248 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4299 u84 84),(R Z7548 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),(R Z5317 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2502 49),(R (R Z5660 u60 60) u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3247,Z6616,Z3247,Z3247⟩⟩,⟨⟨Z907,Z4498,(R Z7673 u24 24),Z907⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5416 u60 60) u84 84),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2676 u84 84),(R Z5748 u96 96),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3488,(R Z6863 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z1128,Z4679,Z1128,Z1128⟩,⟨Z1976,Z5498,Z1976,Z1976⟩,⟨(R u103 Z2819 103),(R Z5855 u112 112),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3691,(R Z7095 u24 24),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z7361 u64 64),(R Z162 u12 12)⟩,⟨Z1363,(R (R Z4846 u60 60) u72 72),Z1363,Z1363⟩,⟨(R u45 Z2298 45),Z5597,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,Z6388,Z3037,Z3037⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4362,(R Z7572 u24 24),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5347 u84 84) u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2525 49),(R Z5688 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z6680 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z958,(R Z4538 u96 96),(R Z7711 u64 64),Z958⟩,⟨(R u99 Z1847 99),Z5433,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2746,(R Z5776 u60 60),Z2746,Z2746⟩,⟨Z3527,(R Z6952 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z1148,(R Z4706 u112 112),Z1148,Z1148⟩,⟨Z2044,Z5517,Z2044,Z2044⟩,⟨Z2846,Z5871,Z2846,Z2846⟩,⟨Z3738,(R Z7113 u24 24),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41105 ok41105)
