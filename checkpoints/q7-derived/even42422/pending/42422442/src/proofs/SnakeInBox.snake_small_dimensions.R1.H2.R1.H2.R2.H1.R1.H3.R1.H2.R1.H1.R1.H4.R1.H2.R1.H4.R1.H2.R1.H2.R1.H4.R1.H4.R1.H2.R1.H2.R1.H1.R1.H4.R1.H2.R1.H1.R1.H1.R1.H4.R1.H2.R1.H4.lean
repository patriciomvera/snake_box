import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s15761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 96767425511456) (lf 57349) (lf 57349)) (node (lf 1400987) (lf 9076861025044543668262) (lf 1400987) (lf 1400987)) (lf 8389501035) (lf 117658683621440)) (node (node (lf 1155085) (lf 1130538759688732742) (lf 1155085) (lf 1155085)) (lf 4899512329) (lf 2072827) (lf 10469425180)) (node (node (lf 237595) (lf 1153003977374351372) (lf 237595) (lf 237595)) (lf 135804116164807) (lf 3408193) (lf 138551887888456)) (node (node (lf 59926403964965) (lf 936857584211116054) (lf 59926403964965) (lf 59926403964965)) (lf 1153045214564942032) (lf 116561319460888) (lf 138002669043720))) (node (node (node (lf 1597587) (lf 792723704772952100) (lf 1597587) (lf 1597587)) (node (lf 16980091053) (lf 9003074065242245660740) (lf 16980091053) (lf 16980091053)) (lf 140203773452463) (lf 1144052854756982908)) (node (node (lf 95667109314694) (lf 140754334613612) (lf 95667109314694) (lf 95667109314694)) (lf 1663051) (lf 9445881521099734106302) (lf 1008892084880850972)) (node (node (lf 6509830173) (lf 1153003977508569102) (lf 6509830173) (lf 6509830173)) (lf 5704851481) (lf 3318163) (lf 1135001672419278892)) (node (node (lf 61026184060967) (lf 114360349671456) (lf 61026184060967) (lf 61026184060967)) (lf 1925283) (lf 954870333855924252) (lf 738675560435449868))) (node (node (node (lf 10000375941) (lf 140754334040102) (lf 10000375941) (lf 10000375941)) (node (lf 1441187619047604256) (lf 140753059315816) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 68727329300533) (lf 16912449560)) (node (node (lf 1220629) (lf 882780298318970888) (lf 1220629) (lf 1220629)) (lf 1062970472298791108) (lf 3547567) (lf 11543150636)) (node (node (lf 1368103) (lf 1044949472289554446) (lf 1368103) (lf 1368103)) (lf 2056395) (lf 3457393) (lf 1144024264971190324)) (node (node (lf 3288719405) (lf 1044942872669356064) (lf 3288719405) (lf 3288719405)) (lf 15906676933) (lf 14362894422) (lf 1107970729880502284))) (node (node (node (lf 4765048839) (lf 1130538758212337712) (lf 4765048839) (lf 4765048839)) (lf 5839069255) (lf 16577880279) (lf 116553870213144)) (node (node (lf 47830433718291) (lf 8707754990291166740488) (lf 47830433718291) (lf 47830433718291)) (lf 5704818709) (lf 3211559) (lf 14362001460)) (node (node (lf 1450149) (lf 8707754996888236507156) (lf 1450149) (lf 1450149)) (lf 2072797) (lf 3359103) (lf 698134917183275016)) (node (node (lf 11363716799950764785684) (lf 1108013059601661984) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 15638257831) (lf 954858789453594670) (lf 792718756500865044)))) (node (node (node (node (lf 1106053) (lf 138001863180320) (lf 1106053) (lf 1106053)) (node (lf 1548349) (lf 8560181059691454447664) (lf 1548349) (lf 1548349)) (lf 16980484325) (lf 139651063988288)) (node (node (lf 10537246859) (lf 17181925584) (lf 10537246859) (lf 10537246859)) (lf 128106595147973) (lf 2072701) (lf 117658213859356)) (node (node (lf 1286173) (lf 1107962482066194444) (lf 1286173) (lf 1286173)) (lf 1108007568553951430) (lf 3522881) (lf 138552693194836)) (node (node (lf 59926403915789) (lf 140751448227862) (lf 59926403915789) (lf 59926403915789)) (lf 140752589668560) (lf 138551552344088) (lf 1130533257969762312))) (node (node (node (lf 1409359877) (lf 1062939682415673380) (lf 1409359877) (lf 1409359877)) (node (lf 4362592311) (lf 1062963874557165638) (lf 4362592311) (lf 4362592311)) (lf 139654017630382) (lf 85765396856856)) (node (node (lf 2214715401) (lf 140754334695542) (lf 2214715401) (lf 2214715401)) (lf 14027415749) (lf 17249067261) (lf 963856087936139292)) (node (node (lf 53330676293657) (lf 891790796242812942) (lf 53330676293657) (lf 53330676293657)) (lf 1007709) (lf 3514795) (lf 1008900880973955116)) (node (node (lf 97318524477583) (lf 1107976775717404704) (lf 97318524477583) (lf 97318524477583)) (lf 7315726437) (lf 1135014318951071772) (lf 1130500272888872972))) (node (node (node (lf 13221798021) (lf 1130512369932877872) (lf 13221798021) (lf 13221798021)) (node (lf 581699) (lf 1153055660595642472) (lf 581699) (lf 581699)) (lf 13724904574675183108148) (lf 94562295316504)) (node (node (lf 46732801155093) (lf 1107960283042938888) (lf 46732801155093) (lf 46732801155093)) (lf 7449665551) (lf 3326217) (lf 117659287601196)) (node (node (lf 15503581351) (lf 738671705165398036) (lf 15503581351) (lf 15503581351)) (lf 8389402717) (lf 3309941) (lf 1135030259721961524)) (node (node (lf 4362477613) (lf 114362497417248) (lf 4362477613) (lf 4362477613)) (lf 15369543845) (lf 16913031292) (lf 792718756098211854))) (node (node (node (lf 10134610055) (lf 1130531062973005892) (lf 10134610055) (lf 10134610055)) (lf 1035945575462789314) (lf 16577896681) (lf 139646432968728)) (node (node (lf 14362534034) (lf 1071971069651173384) (lf 14362534034) (lf 14362534034)) (lf 121510330671253) (lf 3391789) (lf 524342)) (node (node (lf 15637717129) (lf 747680004065984534) (lf 15637717129) (lf 15637717129)) (lf 6510338135) (lf 3539327) (lf 137997836353544)) (node (node (lf 516157) (lf 1108016358136594464) (lf 516157) (lf 516157)) (lf 16577781959) (lf 116559171977268) (lf 140754333892628)))) (node (node (node (node (lf 1597573) (lf 129749620097051) (lf 1597573) (lf 1597573)) (node (lf 8389140541) (lf 1153056756349190192) (lf 8389140541) (lf 8389140541)) (lf 1957999) (lf 1008922875703066708)) (node (node (lf 1171471) (lf 140754334580840) (lf 1171471) (lf 1171471)) (lf 128106595147913) (lf 9445872513900345131228) (lf 7379472334386467536924)) (node (node (lf 103914386137229) (lf 8560172032700990390284) (lf 103914386137229) (lf 103914386137229)) (lf 1108007568553853078) (lf 3293509) (lf 139652339056726)) (node (node (lf 6936768500368374268044) (lf 792723697592205344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1892581) (lf 774708756574732316) (lf 1130537656016338952))) (node (node (node (lf 4630618117) (lf 1130500274633703462) (lf 4630618117) (lf 4630618117)) (node (lf 8523341879) (lf 1153049061244076102) (lf 8523341879) (lf 8523341879)) (lf 7315726385) (lf 1144000075715018776)) (node (node (lf 3288440841) (lf 666607513789169672) (lf 3288440841) (lf 3288440841)) (lf 13624713357) (lf 141304291885280) (lf 7822320292945868685340)) (node (node (lf 1351843) (lf 1107963581577822222) (lf 1351843) (lf 1351843)) (lf 1810587) (lf 3178857) (lf 9372080991117006307372)) (node (node (lf 7010555477762724118670) (lf 1044931877552914464) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7315693637) (lf 11678277678) (lf 114359612309516))) (node (node (node (lf 1543577607) (lf 1130531061630828592) (lf 1543577607) (lf 1543577607)) (lf 1728707) (lf 16980549861) (lf 1144009971319816216)) (node (node (lf 117108525670547) (lf 8560081958509419560968) (lf 117108525670547) (lf 117108525670547)) (lf 15034097864) (lf 3391773) (lf 11677466670)) (node (node (lf 1368229) (lf 1044916484389994516) (lf 1368229) (lf 1368229)) (lf 8389369885) (lf 3449251) (lf 1008922871206674496)) (node (node (lf 11879702701) (lf 1107994367903711264) (lf 11879702701) (lf 11879702701)) (lf 7047274567) (lf 94568939159596) (lf 1062934733740933134))) (node (node (node (lf 13355901063) (lf 1130537660042870852) (lf 13355901063) (lf 13355901063)) (lf 1035945575395639430) (lf 2023657) (lf 1135023662652096536)) (node (node (lf 13745439023113) (lf 1153049057083326472) (lf 13745439023113) (lf 13745439023113)) (lf 1098999269653364884) (lf 3408183) (lf 17046683702)) (node (node (lf 1908873) (lf 114359275880470) (lf 1908873) (lf 1908873)) (lf 1040479) (lf 1335320) (lf 1130494775062216712)) (node (node (lf 1548467) (lf 1153018272636338212) (lf 1548467) (lf 1548467)) (lf 1908841) (lf 138549404860468) (lf 1071941933532561430)))) (node (node (node (node (lf 1597575) (lf 135248185573408) (lf 1597575) (lf 1597575)) (node (lf 4094009373) (lf 1153030369411907652) (lf 4094009373) (lf 4094009373)) (lf 909359) (lf 1144030864524427348)) (node (node (lf 9597698182) (lf 1130537662727225452) (lf 9597698182) (lf 9597698182)) (lf 1044949476249747652) (lf 14093884496544902398014) (lf 900805692213329948)) (node (node (lf 2214830105) (lf 1107999866938638348) (lf 2214830105) (lf 2214830105)) (lf 6510272537) (lf 3342663) (lf 7822203208151649861676)) (node (node (lf 8707709974640019669132) (lf 140748494503968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1990887) (lf 107212853215260) (lf 140754333794312))) (node (node (node (lf 9463472261) (lf 1062940781927301158) (lf 9463472261) (lf 9463472261)) (node (lf 11806208975238779502624) (lf 1153055658313941062) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16577896691) (lf 524312)) (node (node (lf 1543675923) (lf 8707538817509052563464) (lf 1543675923) (lf 1543675923)) (lf 15906513037) (lf 3318163) (lf 9371900838335818137628)) (node (node (lf 1351717) (lf 8781442890692871716878) (lf 1351717) (lf 1351717)) (lf 1826971) (lf 3342697) (lf 116553870213172)) (node (node (lf 8781505959783715618958) (lf 1107982273275625504) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6778560549) (lf 13423108168) (lf 1071941932861472780))) (node (node (node (lf 2617368583) (lf 1130534360165761072) (lf 2617368583) (lf 2617368583)) (lf 14295834821) (lf 69826975031351) (lf 138546787024920)) (node (node (lf 116558702747794) (lf 8707745983091911983112) (lf 116558702747794) (lf 116558702747794)) (lf 8929188018558074372242) (lf 3195173) (lf 138550143057966)) (node (node (lf 15637815463) (lf 140747420729364) (lf 15637815463) (lf 15637815463)) (lf 15101304989) (lf 3416479) (lf 9298122893429356281928)) (node (node (lf 64324987412501) (lf 130855843250208) (lf 64324987412501) (lf 64324987412501)) (lf 7986798631) (lf 954857689941966892) (lf 1130538755930636302))) (node (node (node (lf 9740205143286557491204) (lf 1062958374113345606) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 7047028807) (lf 2105577) (lf 1144052852273938456)) (node (node (lf 1677910025) (lf 1153052355618258952) (lf 1677910025) (lf 1677910025)) (lf 1761367) (lf 3473723) (lf 15033172032)) (node (node (lf 11745468587) (lf 140747554947094) (lf 11745468587) (lf 11745468587)) (lf 1843297) (lf 10939269144) (lf 1130511267736879112)) (node (node (lf 1564843) (lf 9076861023945032040484) (lf 1564843) (lf 1564843)) (lf 1908937) (lf 123156241842230) (lf 90170355646496))))) (node (node (node (node (node (lf 286727) (lf 96765278027808) (lf 286727) (lf 286727)) (node (lf 2056363) (lf 7305793455477668479024) (lf 2056363) (lf 2056363)) (lf 8389500973) (lf 123156241842240)) (node (node (lf 1946263563) (lf 140754334302278) (lf 1946263563) (lf 1946263563)) (lf 57729259970569) (lf 2089211) (lf 10469507100)) (node (node (lf 1286299) (lf 738667307118886924) (lf 1286299) (lf 1286299)) (lf 118211661586583) (lf 3440961) (lf 139651399532616)) (node (node (lf 26941055082509) (lf 1153030366324899862) (lf 26941055082509) (lf 26941055082509)) (lf 123709958095056) (lf 117658683621400) (lf 1044920334828765192))) (node (node (node (lf 7158066364012550996100) (lf 1130500274499485732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16980091037) (lf 9076861041537218084932) (lf 16980091037) (lf 16980091037)) (lf 139654017663206) (lf 1144052856904466556)) (node (node (lf 1006739465) (lf 1108016360619688046) (lf 1006739465) (lf 1006739465)) (lf 876619) (lf 9445881521099733975230) (lf 1144000075715231772)) (node (node (lf 53330676293661) (lf 747675606019473422) (lf 53330676293661) (lf 53330676293661)) (lf 6510157849) (lf 3375457) (lf 900814488306450476)) (node (node (lf 61026184060943) (lf 1044926379994693664) (lf 61026184060943) (lf 61026184060943)) (lf 1990851) (lf 1008892084880695324) (lf 747682759690207244))) (node (node (node (lf 11074117765) (lf 882802294390292528) (lf 11074117765) (lf 11074117765)) (node (lf 1441187618913386528) (lf 1108015264664830060) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 68727329169461) (lf 17046683672)) (node (node (lf 29139004465171) (lf 891787497707929608) (lf 29139004465171) (lf 29139004465171)) (lf 990906280788394124) (lf 3178761) (lf 11543248940)) (node (node (lf 10847144907794593103878) (lf 1107999867072856078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1663131) (lf 3482023) (lf 1144030862041055284)) (node (node (lf 4362477615) (lf 1098986069003108384) (lf 4362477615) (lf 4362477615)) (lf 15906676901) (lf 15033720928) (lf 140747891376140))) (node (node (node (lf 9597689991) (lf 140754334122032) (lf 9597689991) (lf 9597689991)) (lf 6912794631) (lf 17114783975) (lf 117653516058648)) (node (node (lf 47832447000599) (lf 1153030365385375752) (lf 47832447000599) (lf 47832447000599)) (lf 7852433429) (lf 3260711) (lf 15033172020)) (node (node (lf 11879620745) (lf 1153030366190682132) (lf 11879620745) (lf 11879620745)) (lf 1810589) (lf 3383707) (lf 698136016694919176)) (node (node (lf 65424633159703) (lf 140753058463776) (lf 65424633159703) (lf 65424633159703)) (lf 16577847527) (lf 10939269172) (lf 1130500273425743892)))) (node (node (node (node (lf 1138821) (lf 138001997414432) (lf 1138821) (lf 1138821)) (node (lf 4362575925) (lf 1153049059767681072) (lf 4362575925) (lf 4362575925)) (lf 15906676909) (lf 954873085252239432)) (node (node (lf 10537246853) (lf 1062977065811017832) (lf 10537246853) (lf 10537246853)) (lf 110514274869385) (lf 14020088513050675347516) (lf 123155772080156)) (node (node (lf 85835946946058649289785356) (lf 140746883858444) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 999917328870719638) (lf 3547567) (lf 139652204838996)) (node (node (lf 90673421238059478307651620) (lf 8707908120375079010326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140752589652176) (lf 139648916504600) (lf 1071941932593037320))) (node (node (node (lf 2483101701) (lf 1130537657895387172) (lf 2483101701) (lf 2483101701)) (node (lf 4362592303) (lf 1107999870830952518) (lf 4362592303) (lf 4362592303)) (lf 1144045712696983726) (lf 85766202163224)) (node (node (lf 3288457225) (lf 936825697433911304) (lf 3288457225) (lf 3288457225)) (lf 15906513099) (lf 141304359002337) (lf 1008892084880932892)) (node (node (lf 6510092321) (lf 114358739009550) (lf 6510092321) (lf 6510092321)) (lf 1827037) (lf 3539297) (lf 9371846803936382615596)) (node (node (lf 131403519221927) (lf 882802288551657504) (lf 131403519221927) (lf 131403519221927)) (lf 7852597349) (lf 1144021518205829148) (lf 882790748511567884))) (node (node (node (lf 7231862348606289805445) (lf 114361021718576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1614019) (lf 1153056760107286632) (lf 1614019) (lf 1614019)) (lf 13724936101521842143284) (lf 954857684640038936)) (node (node (lf 29139004465157) (lf 8707610875103090622472) (lf 29139004465157) (lf 29139004465157)) (lf 1504262754990112782) (lf 3457297) (lf 123156845821996)) (node (node (lf 15503515783) (lf 792714901499150356) (lf 15503515783) (lf 15503515783)) (lf 6510321693) (lf 3162487) (lf 1144052852273938484)) (node (node (lf 4362477613) (lf 1044943972181000224) (lf 4362477613) (lf 4362477613)) (lf 1892455) (lf 17046986878) (lf 891797947900542990))) (node (node (node (lf 11208351879) (lf 1062957274601717828) (lf 11208351879) (lf 11208351879)) (lf 963880284776317062) (lf 2023669) (lf 954873077803057176)) (node (node (lf 117657878806662) (lf 1107999866670202888) (lf 117657878806662) (lf 117657878806662)) (lf 134704470204565) (lf 3457327) (lf 14227767350)) (node (node (lf 1450121) (lf 792716001010778134) (lf 1450121) (lf 1450121)) (lf 794719) (lf 116561319460899) (lf 738675560167014408)) (node (node (lf 516147) (lf 140753461166112) (lf 516147) (lf 516147)) (lf 16577781927) (lf 116561319460916) (lf 792718756635082774)))) (node (node (node (node (lf 1138823) (lf 129752774836256) (lf 1138823) (lf 1138823)) (node (lf 4094074925) (lf 936857587298123844) (lf 4094074925) (lf 4094074925)) (lf 909415) (lf 1008922877850550356)) (node (node (lf 122887) (lf 1071986464089030764) (lf 122887) (lf 122887)) (lf 128107132035269) (lf 9445872513900345000124) (lf 7822194192156302082076)) (node (node (lf 990878240020267148) (lf 8560181039900245147660) (lf 990878240020267148) (lf 990878240020267148)) (lf 6510272597) (lf 3342661) (lf 138553498501216)) (node (node (lf 8707709976289488486564) (lf 891802890870751264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1876163) (lf 783715955829489692) (lf 1107970729612066824))) (node (node (node (lf 2483200005) (lf 891803996086911014) (lf 2483200005) (lf 2483200005)) (node (lf 8523341871) (lf 9003074066341757288518) (lf 8523341871) (lf 8523341871)) (lf 202317522370608) (lf 11543085080)) (node (node (lf 3288604685) (lf 8707529810309797806088) (lf 3288604685) (lf 3288604685)) (lf 14832771269) (lf 3187075) (lf 9371846795140289593372)) (node (node (lf 1368227) (lf 140747018076174) (lf 1368227) (lf 1368227)) (lf 1827027) (lf 3211625) (lf 1144009971319963694)) (node (node (lf 8781505959783715651750) (lf 1062946276330831904) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315693605) (lf 1335348) (lf 1044920335097200652))) (node (node (node (lf 2617319431) (lf 1062946279485440048) (lf 2617319431) (lf 2617319431)) (lf 1613893) (lf 16980549845) (lf 4295393304)) (node (node (lf 117108525670533) (lf 7305793433487435923464) (lf 117108525670533) (lf 117108525670533)) (lf 14430150867) (lf 3490077) (lf 116559910174766)) (node (node (lf 11208532105) (lf 1062930883167911956) (lf 11208532105) (lf 11208532105)) (lf 15101305045) (lf 3187075) (lf 1135023662652096576)) (node (node (lf 11879694508) (lf 140750776483872) (lf 11879694508) (lf 11879694508)) (lf 7047274535) (lf 94568939175980) (lf 1071941932995690510))) (node (node (node (lf 13356032135) (lf 140754334285892) (lf 13356032135) (lf 13356032135)) (lf 1646665) (lf 17248985321) (lf 1144030862041055256)) (node (node (lf 1677910037) (lf 9003074032256896827400) (lf 1677910037) (lf 1677910037)) (lf 1098995421161226388) (lf 3424567) (lf 13422362688)) (node (node (lf 1044931881714614408) (lf 1044917583901622294) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15101321431) (lf 1597464) (lf 792718755695558664)) (node (node (lf 1548459) (lf 8707755005684329529380) (lf 1548459) (lf 1548459)) (lf 1621353597059760200) (lf 138551552344116) (lf 1130538756467507222)))) (node (node (node (node (lf 1204363) (lf 138005219033120) (lf 1204363) (lf 1204363)) (node (lf 8389107757) (lf 1044949475913433156) (lf 8389107757) (lf 8389107757)) (lf 8523735147) (lf 1144030866671910996)) (node (node (lf 95667109314694) (lf 1108015258624950299) (lf 95667109314694) (lf 95667109314694)) (lf 1044945627757707400) (lf 14093884496544365527102) (lf 963856087936040988)) (node (node (lf 35736342732825) (lf 1153049057351761932) (lf 35736342732825) (lf 35736342732825)) (lf 5839069209) (lf 3359055) (lf 94562295382060)) (node (node (lf 8707709976289488437388) (lf 792724797103849504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1892547) (lf 900809546141335580) (lf 698136016963354636))) (node (node (node (lf 10000343173) (lf 1071947981182058534) (lf 10000343173) (lf 10000343173)) (node (lf 1441187619047702576) (lf 1153056757825585222) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9224480056519836713138) (lf 14227767320)) (node (node (lf 10134659219) (lf 9076473698983914684424) (lf 10134659219) (lf 10134659219)) (lf 15906611397) (lf 3326211) (lf 9371909845535072895004)) (node (node (lf 10773348923200854310916) (lf 7305793436785970806798) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1728715) (lf 3285391) (lf 123151745286196)) (node (node (lf 8781505959233624260750) (lf 140749299908640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15906709733) (lf 13423370312) (lf 1130534357749841932))) (node (node (node (lf 4764852231) (lf 1098975076504469552) (lf 4764852231) (lf 4764852231)) (lf 13490495621) (lf 13798732086116386390102) (lf 139646432870424)) (node (node (lf 116558232961156) (lf 1153029265873731592) (lf 116558232961156) (lf 116558232961156)) (lf 1744981) (lf 3260709) (lf 139649654702126)) (node (node (lf 1368201) (lf 7231916391796985692180) (lf 1368201) (lf 1368201)) (lf 1810645) (lf 3441021) (lf 9371909869724328706120)) (node (node (lf 64325524299813) (lf 135253889826848) (lf 64325524299813) (lf 64325524299813)) (lf 6912794663) (lf 963864889196724268) (lf 140747891392526))) (node (node (node (lf 13490004101) (lf 1130533262130511942) (lf 13490004101) (lf 13490004101)) (lf 4899528713) (lf 140753999134952) (lf 94568469331996)) (node (node (lf 2214797333) (lf 1153055654153191432) (lf 2214797333) (lf 2214797333)) (lf 7986667591) (lf 3506491) (lf 16912449600)) (node (node (lf 15772016811) (lf 1153018271696814102) (lf 15772016811) (lf 15772016811)) (lf 1585320401457348640) (lf 13086752792) (lf 891797947497889800)) (node (node (lf 1564827) (lf 8707745999584586399782) (lf 1564827) (lf 1564827)) (lf 16040960235) (lf 139651063988278) (lf 137999715434528))))) (node (node (node (node (node (lf 548871) (lf 138000520839200) (lf 548871) (lf 548871)) (node (lf 2056347) (lf 8560172052492199690288) (lf 2056347) (lf 2056347)) (lf 16980484331) (lf 138549404860480)) (node (node (lf 3020005387) (lf 129756331991148) (lf 3020005387) (lf 3020005387)) (lf 7047028745) (lf 2056435) (lf 109961632350236)) (node (node (lf 1269907) (lf 792710503452639244) (lf 1269907) (lf 1269907)) (lf 135804653068487) (lf 3473729) (lf 117661971955796)) (node (node (lf 59926672416805) (lf 1044949472826425366) (lf 59926672416805) (lf 59926672416805)) (lf 140752589668572) (lf 123156241842200) (lf 1130531058946473992))) (node (node (node (lf 1089541) (lf 1130512369127571492) (lf 1089541) (lf 1089541)) (node (lf 138551150084252) (lf 1153051260133146692) (lf 138551150084252) (lf 138551150084252)) (lf 131407344877742) (lf 10469212184)) (node (node (lf 2214715405) (lf 140754334629998) (lf 2214715405) (lf 2214715405)) (lf 1925323) (lf 9445881521099197104318) (lf 900805692213428252)) (node (node (lf 4362346521) (lf 792711602964267022) (lf 4362346521) (lf 4362346521)) (lf 1549285556453179416) (lf 3408225) (lf 954857684640202796)) (node (node (lf 61026049777679) (lf 1062940778772611104) (lf 61026049777679) (lf 61026049777679)) (lf 1990819) (lf 1008895937198424092) (lf 1130494775330652172))) (node (node (node (lf 11074183301) (lf 1130511270421233712) (lf 11074183301) (lf 11074183301)) (node (lf 1597507) (lf 9003074085033454960744) (lf 1597507) (lf 1597507)) (lf 13724936101522781798484) (lf 94561490010136)) (node (node (lf 29139004497941) (lf 1044909887320227848) (lf 29139004497941) (lf 29139004497941)) (lf 1062970472298791052) (lf 3211529) (lf 109962706092076)) (node (node (lf 10847144912192639614982) (lf 9076861011850404134926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 9224371956932425629850) (lf 3195253) (lf 1008923970718318644)) (node (node (lf 4362477615) (lf 1107993268392067104) (lf 4362477615) (lf 4362477615)) (lf 16443547845) (lf 15033983072) (lf 85221680873486))) (node (node (node (lf 10134560903) (lf 891820488761327684) (lf 10134560903) (lf 10134560903)) (lf 98531217821732469624815622) (lf 17114783959) (lf 123151745286168)) (node (node (lf 84023517546404981246148614) (lf 1044949471886901256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 64327135043605) (lf 3309863) (lf 16912449588)) (node (node (lf 1351817) (lf 8707908119275567382548) (lf 1351817) (lf 1351817)) (lf 16980353181) (lf 3441023) (lf 698139315229851656)) (node (node (lf 11437260579116744491030) (lf 1108015258624950304) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040911047) (lf 13086752820) (lf 1062934734143586324)))) (node (node (node (node (lf 1204357) (lf 13959913504) (lf 1204357) (lf 1204357)) (node (lf 4362575917) (lf 9076861030542101807152) (lf 4362575917) (lf 4362575917)) (lf 16980484269) (lf 1135017070347386952)) (node (node (lf 11611119757) (lf 1130533264412213352) (lf 11611119757) (lf 11611119757)) (lf 128107132035271) (lf 14020088513050675216444) (lf 138548935098396)) (node (node (lf 85837127663781805736280084) (lf 8781442889593360089100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1108007568553951382) (lf 3178821) (lf 123159664394326)) (node (node (lf 130304007577741) (lf 1153049058022850582) (lf 130304007577741) (lf 130304007577741)) (lf 942181) (lf 139651063988248) (lf 1130534357481406472))) (node (node (node (lf 4630585349) (lf 140754334023716) (lf 4630585349) (lf 4630585349)) (node (lf 8523358271) (lf 140751448621126) (lf 8523358271) (lf 8523358271)) (lf 7449976937) (lf 900805692213133336)) (node (node (lf 3288604687) (lf 936826796945555464) (lf 3288604687) (lf 3288604687)) (lf 14027415693) (lf 17249067233) (lf 1134992876326354972)) (node (node (lf 303139) (lf 1044913185855111182) (lf 303139) (lf 303139)) (lf 1810643) (lf 3162467) (lf 9371900847131911159852)) (node (node (lf 131403519221903) (lf 891809487940616224) (lf 131403519221903) (lf 131403519221903)) (lf 7047258181) (lf 11544059948) (lf 891797947766325260))) (node (node (node (lf 1105927) (lf 138002669371440) (lf 1105927) (lf 1105927)) (node (lf 1630403) (lf 9076870070726705397868) (lf 1630403) (lf 1630403)) (lf 16980549875) (lf 1135001672419213336)) (node (node (lf 46732801187861) (lf 1153012773199069192) (lf 46732801187861) (lf 46732801187861)) (lf 1504262754990080014) (lf 3277077) (lf 138550008840236)) (node (node (lf 1035923583015338118) (lf 882786895388737556) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8389369941) (lf 3277175) (lf 963880277192015926)) (node (node (lf 401453) (lf 1062958370958917664) (lf 401453) (lf 401453)) (lf 7449944167) (lf 783720904101576748) (lf 1130512367651176462))) (node (node (node (lf 13355835527) (lf 1130533261996294212) (lf 13355835527) (lf 13355835527)) (lf 1035937878814244998) (lf 17249001705) (lf 963880277192015896)) (node (node (lf 14362534022) (lf 140751448113160) (lf 14362534022) (lf 14362534022)) (lf 1098999269653364932) (lf 3391797) (lf 14362001462)) (node (node (lf 1908913) (lf 882787994900365334) (lf 1908913) (lf 1908913)) (lf 8523620447) (lf 89620666875928) (lf 1130493675550572552)) (node (node (lf 94905178124558540946620442) (lf 1108019656671526944) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15503777959) (lf 123156241842228) (lf 1130500273559961622)))) (node (node (node (node (lf 1204359) (lf 138004682096672) (lf 1204359) (lf 1204359)) (node (lf 4094074909) (lf 8560181070686570725444) (lf 4094074909) (lf 4094074909)) (lf 1040495) (lf 1135023665269669972)) (node (node (lf 385039) (lf 1130534364192292972) (lf 385039) (lf 385039)) (lf 114912455598217) (lf 9445872513899808129212) (lf 7822203199355556839452)) (node (node (lf 990895282651873428) (lf 1153030365653811212) (lf 990895282651873428) (lf 990895282651873428)) (lf 5839167513) (lf 3162439) (lf 139653010145376)) (node (node (lf 8707655931444491223180) (lf 1062939679260966944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1876131) (lf 89620667072540) (lf 1130538755527983112))) (node (node (node (lf 4630683653) (lf 1130512369261789222) (lf 4630683653) (lf 4630683653)) (node (lf 17114325167) (lf 9076861042636729712710) (lf 17114325167) (lf 17114325167)) (lf 7986913395) (lf 11677319192)) (node (node (lf 3288604681) (lf 675614713043927048) (lf 3288604681) (lf 3288604681)) (lf 15906513093) (lf 3195139) (lf 7896161312436369653788)) (node (node (lf 1400995) (lf 7231916388498450808846) (lf 1400995) (lf 1400995)) (lf 1827019) (lf 3260777) (lf 9371846805035894243374)) (node (node (lf 8781442908838841073806) (lf 1071953475719790624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7852564549) (lf 1335350) (lf 1130531059214909452))) (node (node (node (lf 4764803079) (lf 1130533260654116912) (lf 4764803079) (lf 4764803079)) (lf 11953940559313576148996) (lf 16443547861) (lf 109955995041816)) (node (node (lf 85771907383428) (lf 936856483759947784) (lf 85771907383428) (lf 85771907383428)) (lf 16309215443) (lf 3522845) (lf 117659421818926)) (node (node (lf 15637733541) (lf 1098959680723746836) (lf 15637733541) (lf 15637733541)) (lf 1843421) (lf 3219847) (lf 1008923970718318656)) (node (node (lf 3691421747) (lf 127557308317728) (lf 3691421747) (lf 3691421747)) (lf 7449927719) (lf 94568939257900) (lf 1130534357884059662))) (node (node (node (lf 1122313) (lf 138002669551686) (lf 1122313) (lf 1122313)) (lf 4899528773) (lf 2105589) (lf 1008923970718318616)) (node (node (lf 18143619768329) (lf 9076861008551869251592) (lf 18143619768329) (lf 18143619768329)) (lf 9003002017000365523092) (lf 3359035) (lf 14227767360)) (node (node (lf 1400875) (lf 1098960780235374614) (lf 1400875) (lf 1400875)) (lf 17114603743) (lf 94568939094040) (lf 1130500272620437512)) (node (node (lf 1548443) (lf 1153030367264423972) (lf 1548443) (lf 1548443)) (lf 15638257865) (lf 139648916504628) (lf 140747891458070)))) (node (node (node (node (lf 1335435) (lf 17181925408) (lf 1335435) (lf 1335435)) (node (lf 8389107741) (lf 8707908145663846449220) (lf 8389107741) (lf 8389107741)) (lf 8523735087) (lf 1135030262339436640)) (node (node (lf 11678113930) (lf 1108015261108060268) (lf 11678113930) (lf 11678113930)) (lf 1044949476249747592) (lf 141304358953199) (lf 1008892084880834588)) (node (node (lf 53328528777241) (lf 9076861010750892507148) (lf 53328528777241) (lf 53328528777241)) (lf 6510256201) (lf 3457359) (lf 900814488306352172)) (node (node (lf 1433647) (lf 882796790993436704) (lf 1433647) (lf 1433647)) (lf 1892515) (lf 900827138327379996) (lf 698139315498287116))) (node (node (node (lf 11074084997) (lf 1107976778201088038) (lf 11074084997) (lf 11074084997)) (node (lf 1441187619047702560) (lf 1062977069367787624) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 2007157) (lf 14362001432)) (node (node (lf 14161191059) (lf 1153003977105915912) (lf 14161191059) (lf 14161191059)) (lf 14832672909) (lf 3482023) (lf 9372080982320913285148)) (node (node (lf 10773348927598900822020) (lf 8560172033800502018062) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 2056403) (lf 3375473) (lf 954873077803057204)) (node (node (lf 1450033) (lf 891820483057057824) (lf 1450033) (lf 1450033)) (lf 15638241477) (lf 14228414548) (lf 1098963530625744908))) (node (node (node (lf 2617434119) (lf 1130537658700693552) (lf 2617434119) (lf 2617434119)) (lf 8412670170696942895236) (lf 13798700558169410289718) (lf 4295409688)) (node (node (lf 954848892909928580) (lf 936857583271591944) (lf 954848892909928580) (lf 954848892909928580)) (lf 6241820741) (lf 3309861) (lf 524340)) (node (node (lf 1908903) (lf 8560081965106489327636) (lf 1908903) (lf 1908903)) (lf 16980353237) (lf 3506557) (lf 9298122900026426048596)) (node (node (lf 64324987297813) (lf 17181573152) (lf 64324987297813) (lf 64324987297813)) (lf 16040927463) (lf 1008900885470511148) (lf 140754333843470))) (node (node (node (lf 109960357789828) (lf 1071965573368102982) (lf 109960357789828) (lf 109960357789828)) (lf 57729259986953) (lf 1024123) (lf 95667980976156)) (node (node (lf 1677893641) (lf 1153056753664835592) (lf 1677893641) (lf 1677893641)) (lf 5839052823) (lf 3350935) (lf 17046683712)) (node (node (lf 1417261) (lf 8707745990788493377558) (lf 1417261) (lf 1417261)) (lf 141302345490641) (lf 109962102112280) (lf 1130512367248523272)) (node (node (lf 2056383) (lf 8707908129171172032550) (lf 2056383) (lf 2056383)) (lf 9224444023324234301610) (lf 116559171977280) (lf 137999849668640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107762541953056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9224227824150015983770) (lf 1153029268558086192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906726061) (lf 138551552344128)) (node (node (lf 3020136461) (lf 138004682899566) (lf 3020136461) (lf 3020136461)) (lf 114912455614661) (lf 2056427) (lf 116558702215196)) (node (node (lf 1269899) (lf 1062926485121400844) (lf 1269899) (lf 1269899)) (lf 135804116066455) (lf 3506497) (lf 123159530176596)) (node (node (lf 59926672416781) (lf 1107999867609726998) (lf 59926672416781) (lf 59926672416781)) (lf 1153045214564942032) (lf 138549404860440) (lf 1062934733338279944))) (node (node (node (lf 872488965) (lf 1130531060825522212) (lf 872488965) (lf 872488965)) (node (lf 1564735) (lf 1044949476047650886) (lf 1564735) (lf 1564735)) (lf 139654017663150) (lf 774704900767711256)) (node (node (lf 3288457229) (lf 140754334679156) (lf 3288457229) (lf 3288457229)) (lf 1663115) (lf 9408965512754617893054) (lf 954848888547180572)) (node (node (lf 6509830169) (lf 882783596853854222) (lf 6509830169) (lf 6509830169)) (lf 761931) (lf 3490145) (lf 963864884029161516)) (node (node (lf 91277957943850287122169870) (lf 1071947978161569824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8929278100447367282850) (lf 1008892084880957468) (lf 792718755963994124))) (node (node (node (lf 13221666949) (lf 891809493645049904) (lf 13221666949) (lf 13221666949)) (node (lf 565315) (lf 9076861061328427384936) (lf 565315) (lf 565315)) (lf 13724936101522781667380) (lf 94561624227864)) (node (node (lf 46731190542357) (lf 1071931485487104008) (lf 46731190542357) (lf 46731190542357)) (lf 1062970471896088716) (lf 3293449) (lf 116559775957036)) (node (node (lf 11745419399) (lf 675621310113693716) (lf 11745419399) (lf 11745419399)) (lf 6510321749) (lf 3277173) (lf 1144031961552699444)) (node (node (lf 401455) (lf 140750642249760) (lf 401455) (lf 401455)) (lf 16443547813) (lf 16912769148) (lf 747682759824424974))) (node (node (node (lf 13355786375) (lf 1130512371275055172) (lf 13355786375) (lf 13355786375)) (lf 127008023044231) (lf 1144050111280365782) (lf 138546787123224)) (node (node (lf 10134634630) (lf 1062963870396416008) (lf 10134634630) (lf 10134634630)) (lf 117112149942421) (lf 3326247) (lf 17046683700)) (node (node (lf 1908901) (lf 9076861015148939018260) (lf 1908901) (lf 1908901)) (lf 1826911) (lf 3473791) (lf 85221278220296)) (node (node (lf 11437512784544503578646) (lf 140753326932000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16040911015) (lf 109964249595956) (lf 1098963531162615828)))) (node (node (node (node (lf 1335429) (lf 138004279394336) (lf 1335429) (lf 1335429)) (node (lf 4362575901) (lf 1153052358302613552) (lf 4362575901) (lf 4362575901)) (lf 1135037413930598572) (lf 963886881576763476)) (node (node (lf 774704907278172292) (lf 140753058881640) (lf 774704907278172292) (lf 774704907278172292)) (lf 114912455614601) (lf 14020088513050138345532) (lf 139648446742556)) (node (node (lf 85837127663781805736280076) (lf 7305793435686459179020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1108003719927611542) (lf 3195205) (lf 138552827412566)) (node (node (lf 130303739076749) (lf 9076861016248450646038) (lf 130303739076749) (lf 130303739076749)) (lf 106994141370981130044981282) (lf 10940022812) (lf 1098963530357309448))) (node (node (node (lf 2483134469) (lf 792724804284579878) (lf 2483134469) (lf 2483134469)) (node (lf 4228309039) (lf 8707908146763358076998) (lf 4228309039) (lf 4228309039)) (lf 7449944113) (lf 1008892084880637976)) (node (node (lf 2214699017) (lf 5534689829625983565832) (lf 2214699017) (lf 2214699017)) (lf 15906463941) (lf 17249050849) (lf 1144000075715313692)) (node (node (lf 319523) (lf 1071934784021987342) (lf 319523) (lf 319523)) (lf 2056413) (lf 3195235) (lf 8265105209906579554348)) (node (node (lf 131403384938639) (lf 114361020842016) (lf 131403384938639) (lf 131403384938639)) (lf 7047258149) (lf 13087637548) (lf 1130512367516958732))) (node (node (node (lf 1006706695) (lf 1044931880975925296) (lf 1006706695) (lf 1006706695)) (lf 1663171) (lf 16443662549) (lf 1144008871808172056)) (node (node (lf 83418980840614172431630340) (lf 7231916385199915925512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 15101206729) (lf 3277079) (lf 139649520484396)) (node (node (lf 11879637157) (lf 114359141662740) (lf 11879637157) (lf 11879637157)) (lf 6241820701) (lf 3342711) (lf 963886874261880896)) (node (node (lf 532529) (lf 1071965570347876384) (lf 532529) (lf 532529)) (lf 7986815079) (lf 878297596391964716) (lf 1130531059349127182))) (node (node (node (lf 11208417415) (lf 1130534361507938372) (lf 11208417415) (lf 11208417415)) (lf 8486466154191170060422) (lf 2105591) (lf 1144024264971190296)) (node (node (lf 117657878806662) (lf 8707908112678497615880) (lf 117657878806662) (lf 117657878806662)) (lf 990909030104334484) (lf 3424565) (lf 15033172022)) (node (node (lf 15637815433) (lf 891795194289324054) (lf 15637815433) (lf 15637815433)) (lf 8523604055) (lf 107212852920344) (lf 747682759421771784)) (node (node (lf 1564861) (lf 140753998102560) (lf 1564861) (lf 1564861)) (lf 9076870068535266164902) (lf 123158389325876) (lf 1062934734277804054)))) (node (node (node (node (lf 1335431) (lf 135247849324571) (lf 1335431) (lf 1335431)) (node (lf 8389107765) (lf 8707755023276515573828) (lf 8389107765) (lf 8389107765)) (lf 8523735087) (lf 1135023667417153620)) (node (node (lf 95667109314694) (lf 1099008061853302892) (lf 95667109314694) (lf 95667109314694)) (lf 128107132035209) (lf 9335178535360133824700) (lf 85766202359836)) (node (node (lf 990895282651873420) (lf 1044949472155336716) (lf 990895282651873420) (lf 990895282651873420)) (lf 6510272585) (lf 3211591) (lf 139654889193596)) (node (node (lf 8707709976289488486540) (lf 1107975676205760544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1925351) (lf 89620667170844) (lf 140747891343368))) (node (node (node (lf 4630814725) (lf 1130531060959739942) (lf 4630814725) (lf 4630814725)) (node (lf 17047216302) (lf 1153051260267364422) (lf 17047216302) (lf 17047216302)) (lf 7852679219) (lf 426008)) (node (node (lf 1225005489071439884) (lf 936831194992132104) (lf 1225005489071439884) (lf 1225005489071439884)) (lf 14027366541) (lf 3219847) (lf 9298113862040845713436)) (node (node (lf 1466531) (lf 8560081961807954444302) (lf 1466531) (lf 1466531)) (lf 2056415) (lf 3309929) (lf 9371909855430677545006)) (node (node (lf 8781505959783715651726) (lf 1098975073886666784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7852564517) (lf 1335360) (lf 1062934733606715404))) (node (node (node (lf 1543626759) (lf 1071953478740197424) (lf 1543626759) (lf 1543626759)) (lf 97926681115941660810297348) (lf 1135041812513980628) (lf 116553870114840)) (node (node (lf 954848892909928580) (lf 8560172030501967134728) (lf 954848892909928580) (lf 954848892909928580)) (lf 14430134419) (lf 3178789) (lf 123156980039726)) (node (node (lf 1450151) (lf 1107966880112705556) (lf 1450151) (lf 1450151)) (lf 16980386013) (lf 3391869) (lf 7896161336625625464904)) (node (node (lf 64324987412517) (lf 129756331606048) (lf 64324987412517) (lf 64324987412517)) (lf 7986798663) (lf 900814494413422636) (lf 1107970730014720014))) (node (node (node (lf 4899020807) (lf 1130531063107223622) (lf 4899020807) (lf 4899020807)) (lf 57729259987013) (lf 2007273) (lf 1135024762163740696)) (node (node (lf 2214797335) (lf 1153051256106614792) (lf 2214797335) (lf 2214797335)) (lf 1098999269653250196) (lf 3391803) (lf 14362001472)) (node (node (lf 3154485291) (lf 1107967979624333334) (lf 3154485291) (lf 3154485291)) (lf 17114587351) (lf 10939170840) (lf 882790748243132424)) (node (node (lf 2056381) (lf 1153049058962374692) (lf 2056381) (lf 2056381)) (lf 1908965) (lf 116559171977270) (lf 140754333909014)))) (node (node (node (node (lf 1335443) (lf 1130494776941264932) (lf 1335443) (lf 1335443)) (node (lf 12684992669) (lf 1153049061109858372) (lf 12684992669) (lf 12684992669)) (lf 140203773485231) (lf 1144037461594194016)) (node (node (lf 11678113926) (lf 1108015258960576620) (lf 11678113926) (lf 11678113926)) (lf 1044949476249731208) (lf 9445881521099734106334) (lf 1134992876326256668)) (node (node (lf 4362346525) (lf 675618011578810382) (lf 4362346525) (lf 4362346525)) (lf 6510256153) (lf 3277145) (lf 954857684640104492)) (node (node (lf 26941189316623) (lf 891803990382395424) (lf 26941189316623) (lf 26941189316623)) (lf 1925315) (lf 954852741669879836) (lf 85221546655756))) (node (node (node (lf 13221568645) (lf 1130538757541249062) (lf 13221568645) (lf 13221568645)) (node (lf 11806208975238779502624) (lf 1108013065641574504) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 68727329415221) (lf 15033171992)) (node (node (lf 7748434236364146507923) (lf 792708304429383688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906414733) (lf 3514795) (lf 95669054717996)) (node (node (lf 1026915284114751620) (lf 8560181040999756775438) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728667) (lf 3408241) (lf 963880277192015924)) (node (node (lf 3288719405) (lf 114362363183136) (lf 3288719405) (lf 3288719405)) (lf 16443613413) (lf 14362632278) (lf 1130537656284774412))) (node (node (node (lf 4764917767) (lf 1107982275759226928) (lf 4764917767) (lf 4764917767)) (lf 1630279) (lf 17114783987) (lf 109955995140120)) (node (node (lf 116558702747780) (lf 8560181037701221892104) (lf 116558702747780) (lf 116558702747780)) (lf 7852433477) (lf 3162407) (lf 14227767348)) (node (node (lf 15637733513) (lf 1153018271562596372) (lf 15637733513) (lf 15637733513)) (lf 14832803997) (lf 3539325) (lf 9371954913417183887446)) (node (node (lf 11363464594523139899412) (lf 1071984262045827104) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15638257863) (lf 95668450885678) (lf 85222083526676))) (node (node (node (lf 9597722763) (lf 1130534361642156102) (lf 9597722763) (lf 9597722763)) (lf 7047028805) (lf 1040507) (lf 10469408796)) (node (node (lf 2214797321) (lf 666609712812425228) (lf 2214797321) (lf 2214797321)) (lf 7986667543) (lf 3375425) (lf 123158724870216)) (node (node (lf 24741897609229) (lf 1153029266813255702) (lf 24741897609229) (lf 24741897609229)) (lf 141302345474257) (lf 116559171977240) (lf 114359612276744)) (node (node (lf 1466523) (lf 1153049059096592422) (lf 1466523) (lf 1466523)) (lf 1941613) (lf 116561319460928) (lf 96760244731931))))))
set_option maxRecDepth 524288 in
private def p15761 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137c28a8ae90289134e26981ed0a5213ea57fc3e70845139e27e84e695fb092428a826505f203aa12ac03104a901de1bb807695f700d44cf8a7d057524ae1b6892a939f273c1f94ad18016026a15dc247075a2b42157c2bb055d0c1602983f3060a2bd2573c24915cd0ba605e834485cf0ba41734af9848e095a57bc12f02892bd601480fd00f12b560978ad495e70f4c56f4af187562b02558c3fb156114e653e8ac0860b14e426440e5817203cc0724301860a0c02577c06d15650c1e1268071060e09ba576c35b05e109b6126806704d92bae1da82e50891158e00d80a089eb158c27a81ec95bf04bc56f4ae981c60992573c2fd04c9144612683df052209b217bc45d0a22139a179c2f3065a0bda12ec24b04b915561af81128a9f02e407242bd87360e7401142b1857a0ac41a2430186020d12157c2af0689117e22f83a68a5f01541eb451189fa153a1c7c5550a5e0e3a25cc4b90a21152e2a9854a95cb091c016825695030fec212450f9502143a571c02d13912b8609783d903c6051256fc19f02852b760ce80a087af09241eb82fb04c92b6e29b83f295b30cd416043a987520fca56bc9a50a612b560d081429393091c1da82df04ad0c46126828b13910c3e18783330621159e039856695a70b4c1864ad185c2095a296c24b0a592b3e0f18ace8cdb03e417e866c8a432b0402a853700f2131e29084c6959f04bc566400d801a00240734acd87a601740a24269849a09a2565c4e3099f14ec2674ac980da09b2563c3530e430dcc1c140ed8422082c106872081d303b400a80e8958b02ec06a4ac3822602ec5324ac187a20fca55fc3c9027d0b9e1738344957b15c409285b694bf120c04e4565834e11fc52f41178206045a29cc4fd0a71045e1b18116827704b401781890275025e03f809687172944312438987160cac1c4455183ce1594279c55109e52aee55d8abd025618e255ec63f1577049c09286f89573040c08b46259572049408f8624957318e408c8682956f12dc24a4ab5888a14cc2a2c5550a892ace03f8098956312742114aaf833a1092550c017074d2a6e124806104c92a3e26d85478a76151a546c13307ce0e9a26cc4d91503155426249cf884e14c24e6c5150aa6130a29fc47d0a7d272601f825c934f091c12a49a58aa614524d1c12d0275122e23e848a934306c4212499f875a09fc1f9499d8176035a253c22b094d264e1bd823f12d3149c29485068c5f12041ae8453092d12de09381210c49125624a862f023e199224ac119024a1aaa06fc3610929036606c800d01bd12d600384b7096909c60388270925f120c22f84a3066610ea495c37b093624a652b852284e3093418383e904e101de11a8076813f0ebc09d4005835e027a000c00500022a82491c35b0589247e02380da894f084411f43e18aa614c20d5c17d03a5053605d80ea80ef120c2534003816202bc0288053009e013400181ab123e25a44b581a9151d000e05880af00ee014c02a804f009a000c00089c9125226b44cf81a9026605341e583e707c2053c4e789cb13260ebc54683f3153614cc25b84d90276062415a89cc835702bc029804f009a06ac491809f0356014c057804d1342013c4918aa5134602c44cd8077035a269c495899d056a10b44d2492b809a2a944d1824d125e09c41f4892a925f013455289a3060e24ae54089a8835702c4057804f009a2a3c0d589af035224aa0d5c04d151e0fb405880af00a6013c0d5899d050e2a7a0d5c04d151e02bc03b804f155e06ac0d48159125e2a344964aaf87da093405880af00ee0134552827113620c1c54089b8955b092c098804900451f5616983448a930a2455144b9897215223e9c7d50fa60d12555caa70a652aa62908510954f155426c4aa5851a2a8e1ef8a9e95430eb41f98a7d04ad147e29d851e84d709341354a9f849a09b254ec3ed0365159e1268a9c8a3b159c28e4a81879e2a024cec927135606a44ce4a9d87da09b254dc9bd151e267254cc0bb01cd12fe167838281a70d6425f40d181a603440114a9786b60bba54ac3e9152709341384a91950a0dea547c13307da0532546c3cd1501146e2b1851a899b14ec2664a8b89021252544c5550a1d2a1e268852489d315642744a858aae14922adc1030ab52a0e288852109b929461b18a508ab70d942ad44a189061282540c00500020eb412a8a7f87e629f628785550a65158608380988ab7088c08b453d8a7a10ca277c4ef0aa2156a2a0c2430ab914f62b085630a7912f625e854094d708645354a7b826a04dc1034a5588fe105452a4a79854e0d1253bc4810442103424b4a6188fa2982531c22914c529d6533823c94e71404268c55909a113b62ac84ec94e3093c128834494df073c11f4a6d818210f41784a6b86a2100c2474a6982020d440864a678aae1402532c0db0225298e0ea81e694c30d44246452d878a0972214c4d7084f154c26f409d884e0e5c2144013813a004c04f45098ad208ec260c4c10a1112ce259852d071d297e52f849a8acf150c2b34a5f8ace13ae2a184ea94bb02ec0114a5b85a60bc229fc433091e14fc2abc5590aad2966031809894af158c2b04a55845a0dc424d8a53847e15842b184fe94a3040c04684bf843e045a121c4bf09a509061b5837a822b040c08a41e9848607a41204a4f82020d2c10781230219) (q (ReplayFast.packedGroup 6 0x2643cd4503869229d424741e58452079411e84f389e6140a59bc34b0a392cd62ad804103f10b06125824f058115960bb80950ac92cce1a58121165915960df8233083a1592598c36b165f0d2c0908b2d150e0dea19ac33b066a0c32596c219010e043a595c1210b2d2ca61af84af08a62c96111849295170d9454541f986ca2c920dcc46506ee128a0dac1b903f206d2593c40303962c3a252c23509492c9611181149647088c2ad82b901bd2c860378a9894bb29743794b1d8462280252eca5d0d8a047c09586850dfe0d6458e870303922c3c1ac83ff08061c042578a8b84462a2a58ec375095a0e1258dc46f061d2c561ba8384961f08b429ec41506e214f2585c23b160713fc52b8a0095fb0dd425683550709297652e8a510d09297608f86f294030dc45004a47842e110c2464a3594ce123a277c21709de1232506c3750705280620a849a93f30b4c185453d8a7a126a4c7c3e904d1247620e849a8a3b031408644ef89de0782165c49b0a3a0b2a47ac4530925227e22c849891370dcc1c2454386a60e12264c35915710a46038826a83db014c13d83db00f227340a1416d8772259a04bc2910a85015e02b816d012d06a60348a5c82730f6c097400580d6001204bc097027227e20d3c19d01df01a42b180ee80af283402b8b2111e904e602b88f502c22c8a04bca47099202440d4841100ae23d444d889f027200ac57e8a3500aa09f404b806b140205cc0de81a703da01e20d3c3af005613142618aa7084e027c09e8553042605dc0d341ed899201a458a898e812f025c0f6891c812f015c09c84c9012e06a257ec139099206a402b806d03da247404bc07f012e05cc275c1af0141000e001807883db015c58188f4834f0f4c029855315ee075411781a709d607b2577c19d0025143e03684fa857700a457a850f05752b6e1728afc95a30f4c1f94aaf87a6267a541c3d3050a0fca526caaf025d03861e480e084af0ee412b4a4384b20b424a2c3af12cd1326264894493cb00b403c44b584fa2b020d4c05711ea06a458740e180920972042c249025a014401385330a6214dc55389a5098e027c0a1807901c2021425a41a9964a291c02b88f5050a06a2067c0cf027914662638ada835306a451a84c915de2512264c05715a223d20d4ca4d1506015c47a8a43163a2794264807f00ae23d402a8a4d164a291c1e680ff00be01e44c784c300d2026c5858a0103522c6a264ca4300ae23d402a851909922c9c07f8078964f015c47a8b1d805a2c72592c05711ea05b4591ca0d164302d44f24a65808e299256ac3b712cd0f561ea8ad4963f01cc2a44b1780e22a8a587cb0312392b9e1dc89a6899b0f7c57343fd854a0ff2067c4cd019d2c0e05789e495cf0a345644ad181522792541c2c91289288e568807c92cf00bc0c189a289cf2b9c26b41ad86560c320a9c2e103062a0a02bc05709ce28d40a981ad02e2291a278c2e115f106b64fc81ad02d62834012803f007600e45118967123a0b840c184f0835b0ebc032807d02b62804030827907a2019458183e1144602ec0d6415389ce28d402b8169148e2c3c0a98a00961f00f413c806500c22c3c4b380bb00fa0f8458183ad14452c3e1e8816b141a2b3451189e514860adc059891c96070a5452144f184fe2a0a02bc057146a139e0338b17123a00e45874057931e13c44a28057162e247417e84e71402057c523815307a209e44fc8143075e2c0a273c05702d628341ed8b1f0a32139c56f4b1f85fa050c13a8a43163b0adc5114b1b885e2832278cb1709e2247258cc03d03292a0e1dc89a315062be258bc16b141a02cc4f24b1581ee2792587cb0f00f92c4e1d689a68a23019c2884b119552269a266c4cd09b52c3e1478a4295670d8c08a44f180c62aca0d6cacd12cd025e0d6809684af00dc12b41e7897613c40f34b0d80a62bd2585c3db00c22b9e2138add025d017e02f8ae6961311341d34b0785fe1172582c3e515252c0e4d2853115812c065448533133d2bf61da8af895e70d8c0894ac385de0cec1614a6b83962952532c2eb0a5919b6033826a8a87019c2a1455980b22bca2a9c3d3025d153619982f084df0fb4137454387be09ba29dc063153d148613e85208a53040c561425582062992123c24704a9149e13d866c84cb09e4578409f825a027a086c101021904f6096813c821f0404087410b8202042a0a1c24904c904be0978142893311fc24c450b88fa29aa246c47d0919123e23e848e893711fc24d44fd84fe154a26ac50b09a913e62948526800f13f400344c989fa1322265c543099512ee2ac84ba89ef14ec2a641ed89f207b225dc4f703d9001e25d80068aab040c2aa4afb87ca09a2297c27b0a5d2b261268ac8957f04c455f413b876604ea06fc48101bd034e08180d2817f041405f443b890a10ea24fc483093d128e24184a2894b120c25241138206044a09fc131027d0ff624383fc89271204249449189021242137c24d04dd0b6612882d8892f120424b4a61843a2982183c3e9060d29de1b08a76959b09fc57d4acb88a612c212bc24704ad05161e9812f139e05120cdc0bb01b506560ca81f30335095e12b82db01b5039602e812f01ca2b2c56642bb84fe0aea574c3e9153d154e01a82ba8a2b019c27dc3e5153d0f861e88afd07c22b0226fc12f07a2092456085310aa6) (ReplayFast.packedGroup 6 0x2cc406400383fe000c3bf41ff804a13f4001c003004a07fc138433992d209020ffc19f004a0ad4275802503fe1d8419c84730f2d0ce60ae87770f1e0ed43c5820103f61dbc0d98b110ec601640b3876f0ed6259c21483d4866310a409741ff833e0fec0ff833f0776103c1ee81f5067207ec19884230952124c23484a2867f000c01282718f6602c43c141ff8006009426e81ff01621eca0ffc3dd033e0fec0fa82010322145c19c81fb08e209c419f83dd020e04140fa820103222ab40cf83c302620fec19881ff08e60bb421d83a70846004423984a9020a040c06e83f90c1618342f3854f0b39137600181f50402064428b878307f2137228bc107020a2ab413984fb09be1dec13a877689bf0a0413d88648007067c00184df0a2e0ad413984fb050a1dec13b87768a2f1dfc27e802489bf000c14284de814308040fd810701422a7456444fd81621ec2275c0b501621e7a26fc78b085e009226eca5d0ecd09c62518422800700940828107000613743b08777155a1dac4a2842f154e1e2c2998107020a2ab43b583af15821dec138877e89bb173c01243cb808e2b12138c28709f505b655581a080070094001819e800b01540a14003800613142638a890a6e137c4cf400382da00b41d684dd151214cc217899f03422b041e583d300061eb443e8833014600143e54003820e000c41e88a30f8213ac05187d6800709c427e8ab10f72000c3f844fd8fea000c3e144dd805a0eb427e8af905b602c408180d90f3905b63b0816d07a61dbc0a8876b128a137455484de82db00c41d6810502060fcc56685330eca2a245538af902da0b6c3b5804501b9137e1e783cd07960eb426f878b0f262ac43cb44df805a269a21cc3fb1519012e1e8899e804b04140738105020e1fac01284390496012c0118133105d10e60828331067e041c421825b0fc20bbc17080f30b0215fc011425b820a040c06a404b8fd60174025884f033e009412d87a7040204140fa8103020e092c5568023032220841d785b9087203e43b9828b09be211a21cc575010e15b212dc27f0bb6210a012c7eb0096213c3d3825b105e0094142827f0ee600fc421402587a610e43d383f3004a14cc29b8a89098e1a543b9800381f2000a12dc15b04b6211c1f6884f004a1fac19c833f0ee60a1407c85171086149c1868a928a4f000c2628a89139211ac42d451780a20a1421c80250092011c41087e115ea13142638aa70a6e04f40ee885b034211ac42f425b8fd6213c19c833f04be0f4413c805f0616145c54486950ee6149c12d829a8d2b00fc01d884309fa1f8221cc3ad075e210c024882083430f3c1f9404b90961e9c0838105009610e4011824b108600c4126884704ea059c41083b9134e14344d281a10ee614bc238885e83430a5c0d04439833e04c40fa820103220e841dd8331081e11e423b8492857b041408382bc8097012c0b887728097012c1ee819f0776003c00883fb074e1c7c42180250f4e0a044258aa5108e1c6402a8281098a130c54489a515c60f5c42d843910bd012e38f88430d2a1dcc14080250f4e012c022882107721c642628a89134d1c6600180ff1001012e38f86950ee61e9c10081fb009605540d987a08d2b1c7c42187a7040207d4198833f007a00ec0c887e105de0b840af88570402040c0fd882f03662c443e481a50e32021c34a47a1820e028c4d0471f833e176e15a884a83432974400419f833e068442987a71676210c01f87730e3e09cc13d82850bb51c7e01f8773008e1f8407e8049104200942d7c5af0275176e4278aa3108d06860d087b7014e0d0e2b087d08347297440941a1833e0d0c19881a1007e0b1a0d0c5cf033e07d410081970342041c05380990ec506863b0803f007a00ec0d084310f66068c23987c283471e743d087ab06620cfc3de82f50345173e0588a748b5f137426380028a9f110c06687e683470b940ee871e81e30144078854e833f1e8c0cf41a183422ce43db419f95ba16bc0fa8201032e0d0c08281fb0662041c163824b004604cc0d98b11033e173c0d085db0f6d06860c181871051067e0d081a3033e20ea0d0c34306720cc419f87c703421f4a588c10701412b762d781f50402065c1a1810503f60cc408388530f4e215c4108189058e092c0118133036620bc2e781a5134302843e445af83ea08040cb8343020a0cc408385af10a61e9c3d1882103122c4416347a3868604141988107155a0b1a2edc7a30f361e840cf81850b9d16be2ed8b3d020a041c2d78185030e1e8409880230ac20e7c1cd820103f626822d7c1f50402065c08281070b5e2b72588c24b15bb16b401145db83ea08040cb8b3d020a0ce40fd81070f6e20e4588802302620e741d0882903062cec4358b4110f22d0c2eb826115ba176c2708aa7128a259c44583b7112e108c232847309452d0e098834306620b14149829502e52d0654f8b3f85160a240b94b3b86860cc412982c695bb041c1ed806115b92c4659e88390f6e041c125824d10d621e401883db00c22c4441481830772268c59f84d696232c44445816916752cfe2138add95be2b72588c839049a21e4125886b006209dc1d68b1100c20f6c08384e50ab22b760978add0fa12cf61a181050662041c099802304960b1a59dc0b10f0d173e08281070b9e17340114b39830a1e8253ac1070156))) (q (q (ReplayFast.packedGroup 6 0x13fc28084d10aae0804534852114c202041ff81d909ea05d40b081988f3b1c5434586e3042a1be452a879b839e1be22b0c22d0ac11e4e147807c83cb07540f2478f873a0e84211434d88860d3406484ee8bb7114c53b455194d2298406085508a83082c52a4493869e150415e44918bb60d0a146c35d11e9030e07180c284331b2c34586f909e21b8c0438219051a1404268810b018a18fa204c3610811114652a873a88131024228849081bf0d8406f8493080a1024584478b87be0e9a3c3c4530921154621e8a5a819708a414640c3846211642a88292800f030c065800689e713cc531445588aa113c24c44f389e608e23c1c1dd14c10d3e10a834f019a0432225c455074d111e128824b05d90e36225838d088d1dfe1168a008933107c24c47738012035a17ac35b058e0cec17a476f87fe14f2394c1cf039a1ca23b5c0e30e191d9e169876584b22a5a2b0c561093505260a481b48ec70b4c1ad825905d91d861cb840e8e3f0d6c3ea471985ae0d1234ac20d047d1836116823e8c1701a407345e794ce08fa2edca73047902de04a80b685970dc4165439f869e083c063810c87370e6c1cf84228baf087453441a5933624940d289b48b9f00e403e45cd8fb61e5c05187c28b7309cc1f945af845208f22cec20f14a9166e54784488b2708442464565839e29522b0c45f0ad1154e196833b058d153e2a082008a4f0204491452186a2123a28ec351043a04342a08a60845708ac36b44dd839e137228bc9eb13c610b44f34027804e00d203bc46500ed142e0e88503839e26ea27ec3510d1513c611486ee89d729cc0f444dd8026249404a86d689730d8c4ee82b91571129e1b18ab9057226ba24cc421074d11fe0e184a688bf130411e443b843e02340cb42f384b20bca214c50b06a21504596427788fe24aa0ffc27703fd0fee1088502805f00bc2d742bb84fe0aea1eec23312390f361d581a0828f0edc0a3436f823a2cda1b2c3710ac90d0e10a851c867f0a14586405980b22b7a149c2310525080610e8200866300dc573413980c204e215ec34d148d00d601a8ada80870f0c021426f86ca2c92039c07304dd0a5e0248abe85270dbc44f428d841a072411c42718a66068212dc34f1659095e494849884030d44087418f881a037a09fc46308bd010e021818f027d07fe01683ad0a420f441d68ac1005a14cc2988a89134a2be418a800483f7014c2a941f59512095a0dbc3fb03470f94211414783ba04f2054c259053d02161ed8061084e293203ac0370772268a037c019154101560a381b0807b2a44247402789722baa001c003110a01543c3828f10f20a5c445802710d600f441483b904e614e400180550f0e009c435803d10520ee401b8273020a040c57c84f105b61f9401d80dc80ab01bc43c8055004e21ac01e8829006e000c13980850fde03e403c800300ea01bc013829b10f221ac13984c509862a244d28ae30a5e09c2042c0850fa201a42b040858152204a037c02710d600f44148037000609cc037808500f203fc4094085810a1f9401e88290006009c43583b9006e09cc08184c515122be416d80d8810b2214001828d1116009c4358273057601be026804f068500f6037803d0f0e010c19887b680df01bc0b3888a80df000c442806f0f0e0a3c43c83d1004e21ac12d8acd0fc901be013886b075a04c40018273020a040c083802d00de21e41268023009a01c415d87ef0fca03e403c84c515122be416d80dc80df009c03a83f10006097c14d4027910a009c15b87b6804f221400182950f0e068c3f280fd010a20a40838105155a009c143887900aa0a4c44583d104e601e42618427134a017c3f7806900de1f4441c855902c2214a0d1c0851052012412d4085910a000c14a8787004e068c3f28047110a000c14a8787004e068c3f2829311160a1c43c83d104e6040c0db889704ca021456287ee836f068c3f2810502060bac06b41a3910a000c14a87870526222c1d7828710f203f429040038006068c0db87d100da018c0fa40cf876e077406741b7836e21ac44282b70f6e029440941f590f209ec3c341b7834606dc1408786836f000c033827510f1000e001888b036e21ac13f81a2836f06dc3db80031116080408281f50206041c1258aad033207fc011856103f613ec43c82790b36021c2eb41fb8fa204cc41c8201020607ec44981bb034a164c04385cc83ff00fc3c381b70f6e158405187d0836f000c4458885056e21ac0db80390f0e0a0c0d141b78006222c442833f10f213ec44983cd049a0adc43583ad020a040c08382bd011e07fc0118ac902fa20e409887d1105201640d28037036d0eee21489a2867f000c44581a3110a09dc15b886a8007221455288791026297413d80030f0d0cc60578812800708040fa8103020e05a40b78003032600e40474271912e11a444e41ff820a041c0998073004506de19889a2833f0d4410e848e82a70f9454040a1856a065a03dc4650611009607c82fd03d9000e001816503fe000c050819f056a01ec13980250206096c312879f100e1fe43ef803102a5028601280a10166009405080a70ac21f12050c79f004a29740508b11015a1e6a050c19f000607fc15a820103f60cfc0db81b3014209c219fc19f000607fc15a820103f6158427d81b104e3057c3d587b304ee1eb20ffc7b1004a) (ReplayFast.packedGroup 6 0x53e1c184b0816b212417d886080972c044e4404594ba207201ac2790ef900060008155006a012c43b814f109201143e4404b809600040a7815502620fb405083c30fde065c24384830169065e42a8487090610b42118858816b10c42178423112902862438485049a1d72025c0350002053c0aa8165090e121409887850eea1df412683ed00960e9a01ac165006a00040aa8785029e1dd42438483085e2bfc3c6404b878610c43c44035806a00040a781550fdd0116243848315fd00d6000814f090e12141e8827d006a092c1e48a8d008a0ea43e387d310a9011600080350fa20fac0a78531134a1fe429889a50a5e02d440d403583fe00d443883c70002053c4228485090610c4436842f10de0e6c21c40358002053c01a8845016a202201ac03504fa00b45894035875609f429c40018002058441881650ee202d43fe4001806a05940258531084e05843ba80010efa01841ea878d0f7604e2000c03502ca1fc40258531084e0f4c243848502620934050819707ca01143e883a7033a1de41e3812f00020b7c3c84197806a05943c681610eea10bc3f840a1806a05940b087f1040607dc13f87790f020adc0508296809700d40b2804b0ef205843ba87f108621e0407ac2b50f11012e0b28161006a1dd43f883d3075a012c1f9877d04e610bc0d8878c806b1fc401a84e11512065c3d487f1032e1f143f88035084e14c425a80f4832f1fc407a827d006a109c29884e5098e05840cb82eb15e22172175c7f1006a139426384270a6203d40cb80b1086209943df80431131065e1e484850902115c1758475067d03d601a84270a62138454487f102c2065c07a87d4867f0cfc3f440f581ea1f420cbc1970fab1ea43e28a828f53121424083c708ae0b6c23a887305070eb41418ae4832f0ad40cb442b886221ea0cbc20303ee0adc0cb829681eb213443a83e50fbd00d63f882850069011624384830fa900d60b087f1085600d40e381fa806b0f4c0298845005a0eb43d4885d07e60eb429985371512131c57280350fce0b6c3f1804501b602ec3f680f510091ea61d6848509020f1c22b82db15f229f4568442b82c210ac3d447f98a5e21823d4c84d056e1ea405788048857014c1ea842b110e1fe43f8442b8fe2014c1ea80b108561fe60fd87bb833a297a215c2b70f7506c6243820303fa120c1f2850f036210aa3f8c16702ca05843c287ef90a202d4407478b890e1214126878a8e6b105439a47eb805200920d1c4870906068a3f3c28313c91f963f2877904f6219a3f2c27505021df23f0c42f10291f7e21788868fb709e413f88668faf10d458347d587ca10aa3e9c2b510991f4624384850262092c1e483a68f8f10bc3e388948f970f441e988348f9310bc43f47c7856a221a3e2c3ad075621c2273c2cf01c101d62738074882f105c13b47c38436100c01e4433830a10ca3e0c7c111c60a0450c47c184ea09ec46d47bd80c601f23dcc05100f11ede1ed8a9a8f67134429282408f630d5444d47ad86e627e23d5c3330701095e1b682568f4f0d6c17647a3895e09ba061c1d501851e761b68211045a117e1bd845f0a5508ee0e5823a894308d4250479b87be09a21fec40507f91e1e10a810c8ee713040f441478066051a1b7c21506dd0f8603083e0807b0d2401e476f86920d2c2d4476b86da0da4388475d87da0e9a395c64f06461caa12bc25706f51d3e1b6822d1325035e05e80d6832704c40c94749845a09da0c9c1350325185e1a483470c2d1836108860c8e530ef412e46a186920d1c3a946778d720c7c31846718ce2198418c874e8ce30c7c18986628c17182c33883190eb9182e18f83130ced168e542848c837f168c0df45e794ce07a20dfc6c3037e1b422d3c2110bce164a2d1c1c903861afa29ec3791575113e00a87728897113c22544f386ba1e1a24ec43d0939136620c893882eb1e6c0ba445189e61bba219c07909b2268a0bacabb13762aec0ba41b9880610ca0bac17508a208d40dc86ef01d213cc4bc401b8036182a0bac1750a4329440e944f38ed618fa24ac22909e505d624a817489fb169408f860288a31c5427e818f09fa114454583ff0df208b4394853c88a31254228450986ba0bb227ec71308a213f45288494877f0efc22b44fd8e521be411684fd0d95140e284829289fb100c29e44518e2a1be40ba8451045a073c3b78a8a88a31be40e784fd0e92084422844fd8df213a60e78540897713fc52b877e893b03040f0444183f22cd406d418b89d212ec0eb818a831f08840c7421989d60d0a0bac5030f3a12a438986e302ea08640e8879d0a061be41088521039e13c4377863f093a26e420885a31336078c27e84910881168e0a0815b03ca03e445f45218df207442788211047a14042ab84fd091e073c4da84790a411106108850302ea08640e885a30b4e1a840e781e5135e26e40f482d107b2141423c847504e612f44d889b7079a10cc220843f0a6610041c7450382ea08640e885030df11376576833b09b905d634586e3043205d411082090df208ac3898351092218fa3c1c78314d113761ad82c714860b120bac6f902ea13723d0c0c501aa252a3cfc9b3136a148621689b082eb08643ce852102e9006e00d801501351486254818e82eb05d434541d988ca2b4a0bac7130dc6087423e8101043206f437c822b047e)) (q (ReplayFast.packedGroup 6 0x212404287b707c602d200cc0eb0282080c0fe848310b206cc00c40eb84f209fc424884503460ad442c842d10a90286002806f0142025c0758121050a05ac13c827f0efa1de40d1878d085a03d2090c3d307e614cc2988aa7084e048452e816b0ed1048601581fb013e06740d540eb81d629740ab87fc81d70a140ab816b0ee1028600088230ff62974000828502d61db204bc4750105024e0008172810700041d783ab105501ce56883f3079e20fa037c005066e0cbc2408483029d011610181fd0a1e06cc1f6853a806f11e400240278832105439b401988321cd2002c00511220064441804504f605c43cc4021806e2a2455381ff088604f2002c01911060cdc241833d04f20084452800511520c2417d84150eb5001601088a50032220c13c83d1000220b41d7846b07e6229c2998531154e26940a3805f05921fa43fb87dd017601a41f080eb10820be40ad80050f31008600c888304f20f442428483004221041f3802702b611ac2338799114e0be40028ad704c9009e0038485090e0064441802110822a341f3813304f20fc419b8481067a22a418482fb0eb211ec21e844b078a1cfc3ab887305ba0b8427781d50e99008613c8001105a0ebc03080211152068456b83d680430184000882d04f20f441d78ad10a6226940134019812622a419b833d004221cc00c87f7061a0bfc039884103c61d3413f82811122025c3cc40198042024c4548019162e224200cc001105a21cc1dc8037090a12041e7827f00962b344cf88a70fd214cc05d8a8903ea07fc02082db077e0062010c02107be0f9444888a500de0a143cc816b085e218a037c09300420fb41ef806f108206c4090879880df22a444888410fee0bfc0f180e5010611ea010c093115200044168337067a01bc44883af00420684298842701421fdc1868acf00e62102050c093115201bc4488001105a0ebc01081a10a662a9c09087990056027c0d88841026602840ab83c105c906c6000882d115222441d781a1005614dc263805300f203fc40e412180e200fc03e402180de224414287991112019c010406f890e12141de806f153d024e022809311220fa45748487090a019c0378799077a0a04439409387d2024c136879881270c1c3fb80f9000220b4015828500a201e42638537075e2b442b38840810729943f4402787c61214241846705f2050c13c84711121008627d82b50362229200cc341065e0b1a008c6710ea21d5418a8664800f006400382cd053200442b7831f0b42009c09085ab0ede1e742d440118532004416f809303f2008430b8027049e08b41b682cd08bd0086108820b0be5004621e8393004200441d1808301b607e422b4083810617240138299059a0d242c9855d0abe13e4260826307620db42fd43b1859a0dea14cc2cd000e15ec2cc831f004e17fc304808305be0db42f28607087a085c1a4824b95221232090c021002203541254007800e04842bd831f0bfd048600380270242083c2b2824f8b1a0c7c30d4007804e0484003834b02120ec410780830532093c11684910be50ec609080070106181a1d4c20b04790d9e1ba849e846708cc20b435d86d61f0a185c233083a025416542e5914206144314277846209da127c24f0c450b7e1af844685331624003856e804f009c14c42cd824e15ca160c4a9031d0a662b983190b81094654582230971086608d82188497092c128835d05dd098e10885ae849f001c2d5401980321712126ca51081d006612783f9003216ec126824b059e0a62127c0190b7501ee1b9830a80330064008827300fa01ea049c0210022092c128809301b5091e13d828505022852122c27504f2235a041c4530105024e176835f01a9020e12582510a1101ee041827305a201ea013c377004d020e125824d0fca01ec041827504f61ddc049424384fe237a041c07b049609343f280830ef6024a041c07b049609343f284df0502020c50c40938f82020e127825106fa0dfc1a24007800e09341258083012626f413c89c08127001c13a8007049a020c13f89ca81070934041847913a5020e13a824b08f2271a03dc07b049a092c46a827511b901ee14083a8800f090c003807b01060b7c3094083858216ea03dc24b04a22a5c16183c8804f0934128807a800f0d441208243048a092c29185250a3613442ab82e50bae0804530819f01820204123843d07fe143428982f50ad61004041836b000e10fc2f54007876a009c25980070826024c13182cc84870f1c1d885bb06a209441b38a610aba090c27c85d701821d94120861286cf092c4e383b1078e10f41e4861306ce093412883d50632183c237830887ab0f1c21e858107930d6c22343c787620d4424985ef06d60dec29284d10aae175c1718a6086cf093c125836706a20cac1e3837b0a4a155c0cf83ff09a2080404082c6878f0ec412582510bde124c30983c7088d0ec61e483b104960df41bf8809100e29c21e4c24b137d0b06167835505810b9626885570bae0b9453043c785de0b0e21e80c10a390b06127824b05820b0c1ff80810787153c0cf42df85be0b8428e43b18496271a1d4c24d049609ec509439b876610ca1c1c21b08060d2424742478762091a19fc33f12de0bfc4e8433f85fa0bec4bb42eb85d6253416f895485d70b8c17089c283ff00dc57c41b1885a22820cbc28b0cd9) (ReplayFast.packedGroup 6 0x5e10781b1047a14042ab84d10f06005c00f813101ce03ec4cc82d301d611bc0d640fb8696140428384d109f20dbc2c1836906f503462c780d10b8e16cc09184930b79034604d858f0c3a17b4308811f0925023e19c81e880430d24120401d8266003c00b801f02620074010808f01aa026c55b80fb08ea11bc23c80d102e601f4139811512aa25444a4895711fe0edc0b68ad4822b07240c340fb803e003c06a8131133226ec4ac818312150346010809b022a26dc010809b022a007c00780d51296034416d8187100204c44c888030ffe201407d83b703ba051c2ca84db0a8e0e34224848902f610dc11289b3029e29ec0c08201044e134a08ac1150ada048c2c240cb932226dc4dc894b076e10d417181dd0b36051a042c14f0286241a010c133001e005c00f8131010a06ec06581931376266c4db899108de11e41db89b902e626c403e8273079a14cc2988021084e26ac5678b3f12d60f844d6418586920ce2065c0cb03760b6c04281930266003c00b8131137626dc4c8846f08f20edc4dc8173136210d403e844504e6151413841438286240c0c289048377026c09b40cb810a026c00f8441019606ec2b840cb803e110407d81eb019615dc2f6831f0bd107ae30e8587063e1852065c0cb088607644db81c90ae9032e23e81310bee17643088229019607540e483fb09fe1ffc4c8818109e907660fc81eb069906ee09485ed0c3a18442fc81d5069904de092812b0b09021600f808508a61102042c395074a115c23a846b08ee04dc139800f003e04c412c8193010a284450389f114160ee40fa827083670d242c941b1845216d20d2c373070103ee105820d0ba102164af8a0b1422021450340d181a203ec2bf40d1836603442f44193839e07342ea417b87420e5420741378266003c00b813108ee07f208ec40d0442064a07dc0fb0aed045608a8129023a165a08ac5a50236180a07dc0cd0ad9034e07d80ff01ee22ba068c0c50b3d026e2db81b100e612b455e809b073a003c00b801f03fe034c1aa8721059e2a7c12480db01a2045410481cf047e093c13240d3840616ca04dc5770af213a42c54073826604d400b801d00e607dc1ba80990f1e026c06984c903de06ec0bd409b813601cc0fb8375066e0ccc1ac889b03620e243c78017073a2a4c00e8099020604cc0078135026e29440d182b700fa2a5c14c8111040e08dc0da81bd0b6e003c00b807d073a2a4c07681d90f82080c2be409b80e607dc1ba878f002e0d6444d839d1526007404c81b1072a04cc0078135003e0e9422b80db04aa04540f7821f0376074c1c4809b06ea1e3c00b801d013204cc00782cf056e01f414c81a505d6178214cc7c114b907de1ac889b0206003c00f83a50a860e1c06d825505b204540fb82ad068901ce57e8625071203442a1878f06a6007c00780d506660bbc0398477056a145a0ecc5e314aa17d2068c01f001e03540d88395074a115c0ec80d105d60b3c12e40d18bfa03442f441d983b215fa131c2630b6d09962f885410c41098e08f858e8137177c0e383a1073a005c00e809b084a025426c424f89fe140452b855704c60af412742638bee2c7430c424f8efe17d2068c6150b3e034430c424986e6005c00f80e713f1080e2df85cb018616d20ffc22d0b9507f603e817283f30af453383a883b306c42bb8587092615b20d9c0c7019216520d2c1c3034906c62578357113606c42b885bd062a16fa0d8c4af06ae003c00f84531652035403941838306061a0d4c37703b1068e16783888343040c240822314f5061e2e88575018a16420bdc5ad0b620d942e5414f828626540c189b2828706240c3899082831434198413f848a234a096c40d087504860bd83fc81eb108425040a1895a0282077c211146a08fa075c4d10aae154206fc2f107960bb2068c22d0236082c1a88490816b13442ab85d714da1232050c3591629025e015805307762bda049c3750139001e03f8041000d020e0e484eb165901d6036826a80e715342a14007800e06a2037c0070895016e00380de809b001c24c4045800e115201cc007027d00de00380d08047001c1d34019800e008a002c02b0f71000601b806f000a00643c2803902d621dc00c878510a201140318001104e173c03e815b0f6a002c01f8837030621a41ed806100e9011642880450f9d00e6002803700de00643c280390f9e05ac4288045815a203a01cc16b008a013200cc80f14ba0a0443480af056e1ed2002c01900de001401c81a314ba1f82026c067144500e60d1842f0862225413f82b510dd00d603385ce800b006403780050fb60ad413c842a800b006401a8037000a1f2c19b833d08ea11bc041830900e614c421389a5007220fc44085590272017c3ec819d01de1fca01cc05b000201cc2998531154e109c0268825106a25142ac87af0f9a00e43de404d934a000417d83d70f6e013440f85cf128a1e9202dc1bd012500d6002800108de056c2b380970eda1e543be812d075e0f3c124803508ea2b043c885330a6210d417d89a50a960e3c22e845b028608c402d841b05460b2a04bc567050a2974002846f00021fec40d880b075e14bc56b81a0810b0f3c566401980de00140508019106202140ad8774810b11bc04b8861050a068429889a50a5e159c424401987a6025c07583f30a6200644d284870346)))) (q (q (ReplayFast.packedGroup 6 0x3c00c401f80ba2b8200ec2e30066018200bc20b0e9d003e00b800f028600742db400f80822af400b800f003e04c406a803108ea00740be808d08de032a018c017006226ea020c0870b2e2af400b83a1072a04c43028041002e05f404680b6808317542078403029e0f0a018c1cb011900be11181088057114c3b140298692100c29f4017802e021c2e34017805600a42db80870b1e026c2d980d1002e170a014c02914a2098a015ca51005300a40398029010e0e541d0840f02ea00bc108812b13ce100c015402f8baa100c08a89e6805300a40e98087072a0e84207809b096216dc2418103046a29ec104802b080600bc11485f902560dac01e402f8806120c081823514f606f408a820908fa04c44ca8811047e03bc28083490aae17b4245816d03ba05fc4a98111120d00ae2ee85d3069204ac114836b08bd00a604d8137005217542148596805308442c78351085217742e9822906d603ea012c06f00370d7c01b8a5a800f0d8424b4005800e278400289c504fe00944dc800713c205cc00289c5000e27841d689cf000e278400d88c9004a26e4014893102ae26a457781fa8053001c4f08005138a006c46483ad00520a0c16d85190036232400389e1000a271402782bb12ae028c3f3890901f201040cd89768053001c4f08005138a0eb453f4025800e278421789e900c6001c002801b004a0a6c01489a91192054c0d780aa805300144e2800713c20eb4568801b119200144e2800713c201644cb813100a614c429b8427098e15643f380b11262062c48440258052001c4f08005138a006c464802d004a14ca014c005138a001c4f083ad15820fcc4e8800713c20f4c0a0401b8036056c4d4401b8036015c00389e1000a27144ed82b9121200c45898a890a662aba00dc01b132e001c4f08431019d00965448b12803701640aa400788f227ba002c0051192001c4f0801b02be26a200dc00713c20014464816f02d226e402c8996800f0014464806b000d001600289e10036059c4cb401b800a278400d89d105122c7c4d4802f01722a8a00dc01b135200140ae89e0803700ac012897713b60adc15a890900ae04ec26b8427014604e4498819d003500160148005135100a600382590086130c21381fb033a00a40238051132e058414b89b914a2156406e844f0ac624c2028c0430986109c0fd819d098a2a9c02c802b013e06ac4dc404380a6001c13980290086265c015807913b603e44bb80bb008e096415b82b304aa2672021c161137202c4484804300ae058421889b8800b01444e883d1000e09cc0a8899700d225dc07c805f139a0012034cb21005101460cc8007805229944f683ab00a2265c09880e105b605840b28151137223244d4828515a210bc298853513d2109c28f8559016224c4484850f000e062c19f832480a301b44d4815b119200ac0ab89b900d200a4590897700a203e4058839b032501b6034802914ca27b41d5881710320f4c02c89b902d62324015805315a2051429985310a6e2a9c21384c7013e04f4097807903ae076c117817701f2079a034c069135201644dc816b050a2322034c15b119209f4034402980da26e40b1802913c201b44dc817302b223241428957075e064418289a8832301b40ab89b882e70f4c0ab89a882c705844cb415980da05560b589b88283159c4d440cf82c626e2036c02913c2018c15a89da80d70a544ed40698ace2742031c43100ad00a603189b9005224c44ed82b7014e2422031c06302de2322031c029005f276c49882b701462422014c957005201a4031806d00d625dc46489d10fd626a2014c54913a200bc4cb8169119205544d4895701fa00a4029802503da09ec4bb82f900f2130c21381a7027100be4ab802f135205644dc89db056e2424058815f119100be0a08059137205bc46489db056e242407e827b005e0ad402b40b980b226e40b788c9005601a40368977004a2742030c0b9019d016602c89d100c2232403389db02e627a4552842f13c10186030819113c1018602c89d1086201842178057033a054c4f44199850e276a0c9c909057e015a0c8c191015702ac498419180b205064e884cd13b501860fd84270321016602c806104ea2712030c9db07b601840a0405987b601844ed8059138a050615a82b700ae242409d84d7084e071c097405982820f6c0308427025e01640ce80131261064601583af09ae07344d1418b81fa03e44ab800712ed061e10d81cb0bce123a01ac28f0069060e13d824483030d4c0d2417b82360e7a0b9c28f0a2905b6109818a828f082c24a413584160792091c2bf0ab504762ad84530c5e0afc176410989520a32046cabd039e003c00f808d021204743028579024613542af8a61087a178c06a84930bfa0d6c04d8a5b0c060c64300412386a20d0c2f1408d839e048c09a8131037a02342cb4143826a04c4046c21f011a0642091c1bd003a175205bc5970bc6003c00f87a10af1021e2db809b022a073c043855b0102068405b820d010e29442d640b7844e08fc27f850514ae132c05b85b10efe08d42e540878b1e16dc0a1809b026e0d2c10780870f66043a043c1350262020404385ad0442048a0a1c09b026e05d42d28603023a1674254861e826f13f40958b2a826708341a3874e823b06f408e8192824710340cc4115826e16da07dc1bd1325) (q (ReplayFast.packedGroup 6 0xac454b4193833204f40178a5102731bec3e186c28203004c09c8100827b04f40d5804d0d42064c12085250aae0af437d41ab827a01ac52883130325069e160816c827b03ec00984a902790696598864c834329440be410183a606fc49240c9812a1b4a063c0cd018e031606280c90d4d0166069810080670acc02c402580660092077c37b0a4a13442ab80ef01690676597867c83370db4597419986d21bda094c419025100a601486da83271d4c1ae872483231a64599871c831b261c17e8a2a811f072c047418b96621cb20c3cb2f0d1d02c634180b10d1d060e3e186b682430db4116812082fb05f4319413f827e091c0c1824282ff191c149864e805300a4367417d86ba19020bdc67b07061a320bcc349068e1c22077c201033e0204077417786320c4c339416d83a606fc4dd416986920d2c34f402180421af20a0c45904ad04861a5820f02a902c610680b0801f0ddc03b8465084204c4007410d87fe149a085c14102d104064a380f911610356472827911b9010e00480d4808308a410682390a02040406281d509da1344086810b03be0784194818902fe05b201bc2350952102401b804303e205dc0208121004505de254844d125d00de1cb8421006d05ce1168502823f047c31340b5843a02d20b1c16304d105a650d828111c9058e03a8160827f091c09f40cd8c561984066865282c30f942b381b4804b0edc01240e381c61ba20afc20d0cf500a620c802882bb190c191870282b70c7c3854159882a10643284129882a1b6a084c1290211055e026806a80c70a2c03140eb843a03aa0aac12b08bd020e08f8082809709fc02540c7818e1ce2014c1c10051054e237830c80b70f6402d415186562b6201dc2d30076054403e403b807e00ec177415180ca019c4fc414f80a61c5a0a5c2b70329051658b8308828727644d7842f13a90506142827f11a904f64998139812a1b42098c2d3061201c456940a1845a08a43784097863e18d2026c04d14a2028404b813902621a0c1a582410a4a13443c380c10ecd04c604b8a5101421a0c1a582410a4a134409841398dba025e0268a510142025c09c834b048214942688a4f069e0dbc06087670c7504ee3b182c30ecd04e609d822102720d1c343840d0c5d04ee09c83490d1904e61b5837b0a56130405b8680812f013452880a10cfe0d2c120852509a2155c52781390dca063c25480970dcd04e61a580c10ece1b7c171859282631bd436e834f0d05013602685db009a0de40508130826f0d241a586ac82630b4c00082d113ba2034258837708ca06a41848b1700e2275427d89d9085a10bc4eb89af031a0d6c1578a991585013652880a106f20b4406c804c825f1c2c18f8642820b041438c404d929e013418e83230c7504b648c88eb0146250a093c8e511d210b447341158816101c0114109845a0ea207ac2a70061036e16a830c8173099c0a583ee816f082c2d740ab80ce1e4a050c37914a22ada044c0150012036a035c06b011202e437b408994a2009c07a81090dee12bc0508a8b0e220ffc587406b8dee03d4013808900d602aa044c1150dee03d401384ab031e0dd40e78409026202dc3448239024e0a3427981ef080a0222093c50109a21b2412d8704822b03d401384af04a100de01b84a081f7088c254826f0812010c226804108c6128207ac0f50eaa045408481270e8a1cbc109812f01ea05d4254802681eb049c08a86f701ea02ae055810901f61b2207ac6f7022a042407a863d0d120d2c10c86e081eb04540938027044604242548b23008626bc23180f503a5045608a870d14a2049c01386f7025a04dc1a583470bb61ad209bc0ab0ed6264c098c20f0d1104be52a875e824f049c33a81250ea9049e09581270cc504b61608026821304240e68726822b073c37b411186aa0df4167806c81df0ffc2a940b9823e1a22013c70f0c7a03bc01386f7017204443648125039202ac07dc0fb0d2904463648211024a07240888505097a0dd425684a5082206e2088c0b7047d04260e486c881df02e437b802701de073c10880ab024a08fc07dc4ff14ae1dfc38840ef824a12b428540ab845a1c42013c0ef0dee074c09282110172009c0e789bb14aa12b439b402781de1bdc0e981250172070c055809d004e26d2055c1c303a6049405540ef8dee02e436a8125038603bc1088a550e2103be092847f0a021344077817b06ea12b42a1870481df294434440e586aa0b3c50640dd839e0862068c12706920232067c7730a55032e5438020817714940104029843600a205cc70d0e1e2aec37b836b04220d2422f80b784521bb2028c22d00a102c611681c514a60f72055c4ad1375027e0c78acb14ed026e1068a6a812f10543a4408b82f207440964089806e128a028c4bb00a10066044808b003102362018186810f00c42aa4079896205d2039c1e301c901be1b98ad280db00041a2406b895e063a034c071153d018e01f806700f9018620a856080bf1054165405d86aa12fa02dc1e3012d016615482e9123d014e1198327061500f610e803c80a3083411d404f895a0d9a026c04d009e18b4066866a809f031406486b0809b1a6432a80c70e7900960ee859b0279003e00780248037003c00d4045801e1e2a021c00f00b50106007804c8073003c0224037801e00e2018c00f006d008e00780228033) (ReplayFast.packedGroup 6 0x73c1bb800f002500860088079157600ac014808703b2020a009c0130042148449240dd805200f41a885a681b72b4c169814481ab12b43d840d3864200da068c46101b5033e1aa819509ce0b1204fc125013d032e085829f006d02d6130803681630a740588036804b10d4012409b827e00da04ac35b06a208742688557016a043c0cf833b021900de37980950e062bf401b4095845a02543428b03041e08b452e8a6e812b29443628a5d013501e6254801680c30cb43d5405380c201e4107805280c3082c10a80608043025401040c782c209b2062c0c7018a1a5a061c8f7085a23e205dc5cf163102de52b8a010c8502c606a828504f6289a02cc0d300b203f407988b4813f105420c8732809f09a44c783e5009d017e116805e811f0e443b04007800e08aa046c00708a1022e00384f0810f001c31f4083800e1c1a040c0070ddd01e6003873a80c3001c3554053800e1a72026c0070d9500f6003868a806f001c37f4031800e01e2017c0070e2900ae00386e28053001c38940278252283a010c0070dad005e003817480231be4003c53d002200ac013802906da0d240108017000e10a41bd803d0c8a14941ff84d10aae175c1008a610182020421e82f504b20c8c0c840118056009c014801102ad00ae00b80c2805300a401080170056066c0188157011a0c6432c402b805e1d2c32d832306321d0401587468063048438d4029802e001c34f8017000e008431483230632114c34c87630d350086010836d002e009c36f8017063e0c4c0ab8b2f0c89009e00b80070cfd008601780170e860c7c32d4017809a008400b80290022009c018835b01d602ea018c01102ae124c0438b310c95004618b831906da004401881210cbd00c61ad834b00c1004617c837902420042014c34b0052055c06781a480530c640908666802f00841b6804d0052085c0188157004e001c01b831f002e014c19187c30d21014e1a48763087a092a00bc007002d00de00387c30c4d00c618c8349000e00c43154021809a001c0178021006e124c0418157004e014c09d8b310e55020e1a5802f06d20c6418b81770cde0d6c0304037805e19e418c80368043001c01786770c621af418c83230692085c01386b30ec610f42d1802080c30964077404d809a020c105836d00c10136041836d01160d2c0268453013e055c0358763011e0c8c5978722813f0c6432e82310281022e003862b0632022a026c37900220134047831f165e1c92047cb2f0c91022e354862b063e0c8c04786a68107022c1a580cf01160d2c017809f02ae020c334409f81160d2c017866902ee0234041c0830c9d022e003802f0d461abc0ea820b016e140427686770c620c6419186bb01161aca014c0070d19005e0c18692800f005c00380c306da1f0c52886c0800f001c00b86e5013e02c40354007800e005c01440c3805e1b9a00bc017000e032c06e804d000e005c061802f0d9e034438b40c3818600bc06e837904a20574565876281bb027c03540c3800e030c00b80cb89760422061c007005e056a045c767093a1d8a00bc08b002e001c244836d0632055c09c408b81161bec00b8007016201ac06186e88163088c16983630239027e18c80068117005c37486f5082a0d1c13b4017805e1bf2003c1a1002e18e404f80070116088c229862f016201ac16981230f4d02c611681cf016213fc52b802f013605fa058c695016208fa00bc639000e022c0e7809f002e19140998656802f18e4003808b039e027c00b83470136192a058c20b0c89027e0178642812f0bcc168403186da08b4018408f80561a92046c02f06f2027a043c0cb06dd014e017818b0d7100de0ab8b310e6100a618f86de800f014c0ab802906da001c01b86bf0f861b6201bc02f04660d240a7400780520db40298157000e00dc0ce86be806f0db40178233069602c433d400780a6055c0438007006e1afa014c05302ae00bc367808f011a00a438b408f805e0dac0c3408d805e1b6c003c05302ae071c003808680a7023402983190c69023601783190c85021e0438053012e1b4a043c02f025d00de0e68007844600bc1bc81d304a2129c56580068063082c0aa402f806200bc09586dc806300bc0188037010e00bc018808d02ae0da433f86e5007a0ffc01b802f006205a41b4837b0a4a155c37281b3087a134433f8a4f0182080404083790626137436f408d806200dc0178a51010d003e03b841f0206120c38f82a7001d021e31b86c101a21b9201bc6dd005f00dc043802f06960372017c087011a00bc18c806b00ee023c1ad82d3035200e406f408f863e1a1a046c037010e02341a583190432055c0df408d810e00dc01784b70632055c0df816d03d214042ab84a902f500de043802f096e023c01b8137011a033e3d9836e811f00bc04384b70632055c080408d805e1a0a043c02f06f22adc0438489011a055c0be408d810e18e41b48349039e033c1bd40878c8200c625482c1006e05b2017c0310a7a00bc0e7818503d100be043802f0206120c3208319064601ac380837708ca1c7c3b3813101e9021e07d804d0a7a00c4043808f069205f418f808d0d8d03ee29e806b0062021c07d831314a205f406886c681f7021c305408f8d9a05e40474087895203ec0d340318a7a040c241813d03260ddc23282d30e3e04c41538031010e))) (q (q (ReplayFast.packedGroup 6 0x10c06188f0808701044fb891b13fe0ecc0c4805a806300dc17f8030806f23f40208a4a8063159c018804113fe04f4524403191f60344466401d803a097c01182fd00d611c4187401d804600c401b88e3026e03e4023804912c627d4021806b0276238c07c801c8087008c187801d88d2007451c403780620024552403180621ca415b803711c6245409a806b015e02f201bc72905520adc00084cd0f36173403d4031806204da011c7f70fea2624045804f131a010c4c183df154a14443cd8009117a025c011871f006e1ca44bf40439312022c02180771179010e027898d1312022c0b7897b008625fc15b803f12021ef40538920809f262404580cd009e01044bf898300c622f2019c103056e2bcc08d8032815b01ac03f82b5056e031406e806b00fe0a5c05a8a3713ea24540c4863280ff03ac06a80ad0166035c07d807f01e9035e00b80ad14b203ea06ac0d502d6005a068c2ff027902f64e982fd12f1028e4d6804f1361027e08e88c500ee272a04dc62501f901a61cc806901a101ce039814f143101ce021814880af0424096814105fe028c45b403d824a00e2017c09f005d009e3128a5103a606fc013402583a606fc01e401f80e601dc00f8a290007007c0958003003e048a001c01f00e6000c2368077146d000e0b3807300ee007c02b809b13e6009403b887b000604e40268a36804b0b6c4b08477004a28ca04dc07701c21ca44f98047013628cc2398a3681372584097802480e7007c095847911ed011602380bd04aa035a00fc045003e094c094404588f200c6060879a803f01cc022803101de026c2b389fd0096000c51e82a90266015c00f829100d60bfc4c5401f87b2000c17c8097068a0c0c4c581e3003e138c26784f701e21f5c4b28a651489026e0778073008a000c3cd8aa300121ca403d82a9013503be0398a1d07be2c5c4be879b05f2159c4fd804b008a000c011830100ae03bc21a8a2108e62892011c09701a20a941fb8022808b223443683bd008900c603988d911de0ef43c480030f362a8c004825d00f60aa401840738006010446c878911ce05744798a651166012c15481330ace015c465815b05f2025c1a2830300e622e20aec8e70f12000c0ae80570267012c154813282bb239c3c4800300960aa42b388cb02b60be404b8345060604f445c415b80d60a4417f88b882af28fc02088ea82ab23b403b8a2c827b10d40774101827a040201ec03d140a00dc46840fd81fa010401b89c0823b010408e409593be0104463403b812e025401d4147924e033449640c1809603020a2c145028e286a0a7c0cd146105260278a1e828f010c5134145809e033450941078096041c53c41419282010445640db8096036a036c937019a24d2002c06d000904d63d6800480c30184002407b80f60012067c0cf0009004e009800480df01bc002405d80ba0012049c093000904460d1800481e7139c00240e38f46001206dc7210009030644d800481372b1c002409786e6001204ac353000902361ba800481170b3c0024087895e0012040c389000901e61c2800480a70e04002404d86fa0012025c355000900f602080cd119d00c60028373030211b406d402f882a043a016c005066e0cbc1c28341040a0cf4088402b824a038a014c06716090086062806a802f0a6c04d401180ce019458d4005810e005c008806b1576031404680e9004211bc23c8475062a00c4002897312ea12241e7843507562ad42dc4011800e00bc55d801109d200aa010c03d01e62aec0438017000e01ac03c8011005200ac10881d9004207a4280855714a20134201848b01d20234040896b026a051c062847907b209640b5897312da22d4016804a807b03cc55d8053007a01e4008808b047e1404268855700560d3c01080290bae2984060843d012e025209fc1d1029104f60208037143d04ee4c182ff147504e6154804705ce1ca209bc13700ee00dc50c413791c6010c46d40ef87b203ba099c301131d01b61bf806c8243048452a412f85c62582095c12b009e0104470412b91de01dc51741298252236406688ee825300dc0208a1c8247048c470804311b1048e01b8077142d0486107815e823b013c46140fd81fa231206ec0dd0c860dc40c7838b0c8618e432084150c8608b424d85690982073c306411b85520b9a087c64301bb2bf404340d581ba033406a410d839e0734324410b831a0bfc17d8980821322ac0208916820323c406688da81fb033446040fb81f624ec066893e81f7010c027893c81ef23c402788e281eb03d44898043122103d602780cd121d03ce0e7801080f70dcc38f406180c201ea077c01f03c60bda072c00501fe03dc45d40838dea008607983ff039e18ec04180e5095e063c54586df0d8e1a1c01086ea81cb1c2407780e50e1503be10880ef0ac903ce0e780f301cb039431d40f3961e1c2a077c1250c750396041800701ca031438240eb81d6272c02189c081d7013c06689bc81bb28140218a0881ab013c5014037850200da066c27f006d031618d803680ef09ec01b404f84f200da021c275006d0106142803680730314066402182360102009c007009d003e00a8042800f03541bb846500f200440108ad305a6073c55d835b001e037c21e800700420b4c1ad846506ee2b4c00780df007201da003c00701b9003e55d80110042) (ReplayFast.packedGroup 5 0x2040118001000602c4002806b028a00fc03e806508de042a002c0230002000c0588145007e01f4032801100c1000e0118001000e05940b5800900fe000c086800501450026062806b0076034c04140078002008c00b809f000b00b43128033012e01340564003856a052a000c023000a0024000866d004a0e2c07e400180120014003802300c6004c1488afb04d60004001804d0066003c3128059005d00260058063000a001c03a8001056a0a441348afb04d6000c09f804d010e00cc00780088017001401180750cda09a457d816307220e5c09f81bd00d60404043840f003e0314087803701da01440b98646800f008c00380cb000a01ac1488afb00ea263c00582bf00ad002e093815705fe01044c240078cda001606d80070046030423784750002006c002800d002a002c155833500e2026c0b580bb0155002e0118007018211bc000847500360014006801501b2025c0348027036e045405c809b02d602ac00586250132051c17580c70191009e0118007018211bc000847500360014006801500960b1c01a809a802b012c04b8063056a0adc15480cf020a074404e801500e2009c312802f82b2025200ac09d00c618940738095004e0562006c005018211bc23a8001003600540388a9f072200bc018800d04b900c6011809a805f005403884fb00460304043846f08ea000400d800500860364025800702d6018c0b28035058e0a84017809100620214175872d00be1c92018c0d9007200c408680d3039e04643534039807200f402f810e805f018c06381bf0f3e01b401780a51219005601180c1010e11bc23a80010036001402180d9012e00540a94043856a023c136809a802b002403180350aa5002602c801f021e043401b8051023e0482002c0c108de11d4000801b010e012c0038a51000a0054004806700e2022412a8ab300b20ae4104810f021a007c01b80a1161500de33384030c9100160608001012e00cc528846f08ea006c0438a9f011e00140a982d70032154a002c0970206012c1818005055a0034294401b8096025c169806f0262041c00d80de8063256c066895c804f025c186806f008a0162011c479004611e4060402381d2000a00ec003051e0202001c023003a000c025807900e6025c336402382e2000a00ec081000600fc3de807d00c6012c15b8079011a025c03580bd0c4a02b408b816f03de07cc02a8093004d000e0018155003a290402088ec803b1e6c04b804b00a5000e00e8003004603dc02080771461008e0118101000204ca011c7970082223a001c01d0202008c01b82ff00d6025c1878ad301e60ad415b8003006214b4004856709f6)) (q (ReplayFast.packedGroup 3 0xcac199819700160bb423a801c800b000c004809706560ccc3cd828908ee0bb2001c003000211d408840038012001c04b806b001a038c0078089029a2a4c54a826b07220e5c1fa847b049a01340a88311000a001c04b800300d5003e004800706560ccc559811303e2002c02c80bf00ce0062006c009000e025c31280d901d2025c02c866d0a2200a4147816b0285002e04b80e880130024045809700d6020423780e90215002600380970041001e00381110001001e0038639010e1904046864307162c9c3194007810e18e43208211011a190c11680b709fe29ba002c46f01ca0bfc4b84003805603fc45b40018006) (ReplayFast.packedGroup 0 0x300ba0002001c009000600140038001011602a40004007812e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15761 : (runProg 6 (evenMask 217) (s15761,get4 s15761 0) p15761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h72 h79 h80 h84 h92 h102 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6302 u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1496 93),Z7625,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u56 Z2736 56),(R Z4530 u96 96)⟩,⟨⟨Z247,Z6596,Z247,Z247⟩,(R u44 Z1833 44),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5061 u15 15) u79 79) u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6931 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2229,Z3615,(R (R Z5275 u15 15) u79 79)⟩,⟨⟨Z1102,(R Z7362 u40 40),Z1102,Z1102⟩,(R Z2482 u108 108),(R Z4096 u76 76),(R Z6000 u40 40)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6354,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1535 93),Z7760,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2831,Z4730⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z6688 u64 64),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1871,Z3259,(R Z5133 u91 91)⟩,⟨⟨(R u8 Z792 8),(R Z7067 u64 64),(R u8 Z792 8),(R u8 Z792 8)⟩,(R u44 Z2257 44),Z3756,(R Z5441 u90 90)⟩,⟨⟨Z1155,(R (R Z7415 u40 40) u80 80),Z1155,Z1155⟩,(R u113 Z2517 113),Z4164,Z6046⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6448 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7807 u40 40) u64 64),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2964,(R (R (R Z4935 u15 15) u76 76) u79 79)⟩,⟨⟨Z459,(R Z6783 u80 80),Z459,Z459⟩,(R u102 Z1971 102),Z3339,(R (R (R Z5209 u15 15) u79 79) u90 90)⟩,⟨⟨Z936,(R Z7146 u40 40),Z936,Z936⟩,(R u109 Z2325 109),Z3829,(R Z5616 u90 90)⟩,⟨⟨(R u56 Z1205 56),(R Z7447 u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u113 Z2554 113),(R (R Z4232 u15 15) u79 79),Z6094⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6488,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u39 Z1770 39),(R u124 Z3028 124),(R (R Z5005 u76 76) u96 96)⟩,⟨⟨Z516,Z6851,Z516,Z516⟩,(R u44 Z2151 44),Z3500,(R (R (R Z5241 u15 15) u79 79) u90 90)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z7260,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u109 (R u102 Z2363 102) 109),Z3880,Z5954⟩,⟨⟨(R Z1330 u28 28),(R Z7477 u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2605 113),Z4394,Z6186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6312 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1500,Z7654,Z1500,Z1500⟩,(R u102 Z2777 102),(R Z4552 u96 96)⟩,⟨⟨(R u102 Z282 102),(R (R Z6628 u40 40) u64 64),(R u102 Z282 102),(R u102 Z282 102)⟩,Z1847,Z3158,(R (R Z5067 u15 15) u79 79)⟩,⟨⟨Z671,(R Z6944 u80 80),Z671,Z671⟩,(R Z2236 u108 108),Z3619,(R (R Z5296 u15 15) u79 79)⟩,⟨⟨Z1114,(R (R Z7376 u40 40) u64 64),Z1114,Z1114⟩,(R (R Z2486 u80 80) u108 108),(R Z4116 u76 76),Z6012⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1554 29),(R Z7771 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4908 u76 76) u90 90)⟩,⟨⟨(R u8 Z358 8),(R Z6712 u64 64),(R u8 Z358 8),(R u8 Z358 8)⟩,(R u102 Z1951 102),(R u124 Z3291 124),(R Z5142 u96 96)⟩,⟨⟨Z796,(R Z7073 u80 80),Z796,Z796⟩,(R u45 Z2300 45),Z3763,(R Z5459 u96 96)⟩,⟨⟨Z1180,(R Z7421 u80 80),Z1180,Z1180⟩,(R u49 Z2523 49),Z4184,Z6056⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7841 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2970 u60 60),(R (R Z4955 u76 76) u96 96)⟩,⟨⟨Z475,(R Z6791 u80 80),Z475,Z475⟩,(R u39 Z1996 39),Z3359,(R (R Z5216 u15 15) u79 79)⟩,⟨⟨(R u84 Z969 84),(R Z7188 u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u45 Z2332 45),Z3848,(R Z5645 u90 90)⟩,⟨⟨(R u8 Z1215 8),(R (R Z7453 u40 40) u80 80),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u113 Z2558 113),(R (R Z4248 u15 15) u79 79),Z6122⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6548,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1812 u103 103),(R u124 Z3080 124),(R (R Z5011 u76 76) u96 96)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R Z6859 u40 40),(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,Z2180,Z3528,(R (R (R (R Z5247 u15 15) u79 79) u91 91) u96 96)⟩,⟨⟨(R u84 Z1031 84),(R Z7294 u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z2383 45),Z3886,(R Z5972 u80 80)⟩,⟨⟨(R u29 Z1468 29),(R Z7484 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2615 113),(R Z4442 u90 90),(R Z6232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6329 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1504 29),(R Z7687 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2787,Z4654⟩,⟨⟨Z300,(R Z6672 u64 64),Z300,Z300⟩,Z1854,Z3205,Z5092⟩,⟨⟨Z714,Z6995,Z714,Z714⟩,(R Z2240 u108 108),Z3639,(R (R Z5302 u15 15) u79 79)⟩,⟨⟨Z1142,(R Z7399 u80 80),Z1142,Z1142⟩,(R u113 Z2506 113),Z4130,Z6020⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6404,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1566 29),(R Z7786 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u56 Z2853 56),(R Z4920 u76 76)⟩,⟨⟨(R u8 Z365 8),(R Z6749 u80 80),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u102 Z1957 102),(R (R Z3314 u96 96) u120 120),Z5150⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7080 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2317 109),Z3793,Z5508⟩,⟨⟨Z1195,(R Z7428 u80 80),Z1195,Z1195⟩,(R u49 Z2528 49),(R (R Z4198 u15 15) u79 79),(R Z6070 u40 40)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6472,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z2983 124),(R Z4978 u76 76)⟩,⟨⟨Z492,Z6823,Z492,Z492⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3452,(R (R (R Z5224 u15 15) u79 79) u96 96)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z7196 u80 80),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R u45 Z2339 45),Z3861,(R Z5733 u96 96)⟩,⟨⟨(R u84 Z1228 84),(R Z7459 u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u49 Z2578 49),(R Z4318 u90 90),Z6150⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6560,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1817 u103 103),(R u124 (R u92 Z3087 92) 124),(R Z5040 u76 76)⟩,⟨⟨Z567,(R Z6873 u64 64),Z567,Z567⟩,(R Z2185 u108 108),Z3574,(R (R (R Z5257 u15 15) u79 79) u91 91)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z7299 u40 40) u80 80),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,(R u45 (R u39 Z2396 39) 45),(R (R (R Z4054 u15 15) u76 76) u79 79),Z5980⟩,⟨⟨(R u93 Z1485 93),(R Z7511 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2628,(R Z4462 u90 90),Z6278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6343 u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1508 29),(R Z7740 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u56 (R u39 Z2797 39) 56),Z4670⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6680,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R Z1865 u108 108),(R Z3234 u64 64),(R Z5117 u90 90)⟩,⟨⟨(R u8 Z788 8),(R Z7014 u40 40),(R u8 Z788 8),(R u8 Z788 8)⟩,(R u44 Z2249 44),Z3651,Z5424⟩,⟨⟨Z1146,(R (R Z7410 u64 64) u80 80),Z1146,Z1146⟩,(R u113 Z2512 113),(R Z4148 u96 96),(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6430,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1627 u28 28),(R Z7795 u64 64),(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R u113 Z2921 113),(R (R (R (R Z4926 u15 15) u76 76) u79 79) u96 96)⟩,⟨⟨(R u1 Z408 1),Z6774,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u102 Z1966 102),Z3326,Z5177⟩,⟨⟨Z883,Z7114,Z883,Z883⟩,(R u109 Z2321 109),Z3800,(R (R Z5601 u90 90) u96 96)⟩,⟨⟨Z1199,(R Z7432 u80 80),Z1199,Z1199⟩,(R u49 Z2532 49),(R (R Z4214 u15 15) u79 79),Z6086⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6480,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u102 Z1749 102),Z3018,(R (R Z4989 u76 76) u90 90)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6843,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z2133,Z3489,(R (R Z5233 u15 15) u79 79)⟩,⟨⟨(R u84 Z1022 84),(R (R Z7201 u64 64) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u109 Z2359 109),Z3875,Z5777⟩,⟨⟨Z1317,(R (R Z7464 u40 40) u80 80),Z1317,Z1317⟩,(R u49 Z2590 49),Z4342,Z6164⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6582,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u44 Z1826 44),(R u124 (R u92 Z3096 92) 124),(R Z5056 u76 76)⟩,⟨⟨(R u44 Z574 44),(R Z6880 u64 64),(R u44 Z574 44),(R u44 Z574 44)⟩,Z2189,Z3594,(R (R (R Z5263 u15 15) u79 79) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7306 u64 64) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2435,(R (R Z4078 u76 76) u96 96),Z5992⟩,⟨⟨(R u93 Z1490 93),Z7559,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u124 (R u84 Z2674 84) 124),(R Z4494 u91 91),(R Z6294 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6303 u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1497 93),Z7643,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u56 Z2749 56),(R Z4534 u96 96)⟩,⟨⟨(R u8 Z249 8),(R Z6600 u64 64),(R u8 Z249 8),(R u8 Z249 8)⟩,Z1834,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5062 u15 15) u79 79) u96 96)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6932 u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2230,Z3616,(R (R Z5276 u15 15) u79 79)⟩,⟨⟨Z1107,(R Z7369 u64 64),Z1107,Z1107⟩,(R (R Z2483 u80 80) u108 108),(R Z4098 u76 76),Z6006⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6356,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1536 93),Z7761,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2834 u103 103) u120 120),Z4732⟩,⟨⟨(R u8 Z354 8),Z6694,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u45 (R u39 Z1885 39) 45),Z3260,(R Z5137 u91 91)⟩,⟨⟨Z793,(R Z7069 u80 80),Z793,Z793⟩,(R u44 Z2260 44),Z3758,(R Z5454 u96 96)⟩,⟨⟨Z1158,(R Z7417 u80 80),Z1158,Z1158⟩,(R u113 Z2518 113),Z4169,Z6050⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7810 u40 40),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2965,(R (R (R Z4936 u15 15) u76 76) u79 79)⟩,⟨⟨Z465,(R Z6784 u80 80),Z465,Z465⟩,(R u102 Z1972 102),Z3351,(R (R (R Z5211 u15 15) u79 79) u96 96)⟩,⟨⟨(R Z959 u20 20),(R Z7150 u40 40),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2326 109),Z3830,(R Z5637 u90 90)⟩,⟨⟨(R u8 Z1209 8),(R Z7450 u80 80),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u113 Z2555 113),(R (R Z4234 u15 15) u79 79),(R Z6098 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6492 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u39 Z1784 39),(R u124 Z3030 124),(R (R Z5006 u76 76) u96 96)⟩,⟨⟨Z522,(R Z6855 u64 64),Z522,Z522⟩,(R u44 Z2152 44),Z3503,(R (R (R Z5242 u15 15) u79 79) u90 90)⟩,⟨⟨(R u84 Z1027 84),(R Z7264 u64 64),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u109 (R u102 Z2364 102) 109),Z3881,Z5958⟩,⟨⟨Z1380,(R (R Z7478 u64 64) u80 80),Z1380,Z1380⟩,(R u113 Z2612 113),(R (R Z4426 u90 90) u96 96),Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6316 u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1501 29),(R Z7677 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u102 Z2779 102),Z4564⟩,⟨⟨(R u102 Z291 102),Z6654,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1848,(R Z3180 u64 64),(R (R Z5068 u15 15) u79 79)⟩,⟨⟨Z692,(R (R Z6945 u64 64) u80 80),Z692,Z692⟩,(R Z2237 u108 108),Z3620,(R (R Z5297 u15 15) u79 79)⟩,⟨⟨Z1117,Z7383,Z1117,Z1117⟩,(R (R Z2487 u80 80) u108 108),(R Z4118 u76 76),Z6014⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1555 29),(R Z7774 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2839 u103 103),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u8 Z359 8),(R Z6723 u40 40),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u102 Z1953 102),Z3293,(R Z5143 u96 96)⟩,⟨⟨(R u8 Z797 8),(R (R Z7074 u40 40) u80 80),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u109 Z2313 109),Z3764,Z5472⟩,⟨⟨Z1181,(R Z7424 u80 80),Z1181,Z1181⟩,(R u49 Z2524 49),Z4188,Z6062⟩⟩,⟨⟨⟨Z87,(R Z6462 u40 40),Z87,Z87⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7842 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2972 u60 60),(R Z4959 u76 76)⟩,⟨⟨Z476,Z6813,Z476,Z476⟩,(R (R u39 Z2001 39) u40 40),Z3395,(R (R Z5217 u15 15) u79 79)⟩,⟨⟨(R u84 Z972 84),(R Z7190 u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,(R u45 Z2333 45),Z3850,(R Z5652 u90 90)⟩,⟨⟨(R u56 Z1216 56),(R Z7455 u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2575,(R (R Z4250 u15 15) u79 79),Z6134⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6550,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1813 u103 103),(R u124 (R u92 Z3082 92) 124),(R Z5014 u76 76)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z6861 u40 40),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z2182,Z3540,(R (R (R Z5251 u15 15) u79 79) u91 91)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z7295 u80 80),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u45 (R u39 Z2384 39) 45),Z3946,Z5974⟩,⟨⟨(R u29 Z1473 29),(R (R Z7485 u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2616 113),(R Z4444 u90 90),Z6246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6330 u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1505 29),(R Z7733 u40 40),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u56 (R u39 Z2793 39) 56),Z4656⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z6674,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,Z1856,Z3207,Z5095⟩,⟨⟨(R Z719 u80 80),Z7003,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u44 Z2243 44),Z3641,(R (R Z5305 u15 15) u79 79)⟩,⟨⟨Z1143,(R Z7402 u80 80),Z1143,Z1143⟩,(R u113 Z2509 113),Z4134,Z6022⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6414,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1568 29),Z7788,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R (R Z4922 u15 15) u76 76) u79 79)⟩,⟨⟨(R u8 Z367 8),Z6759,(R u8 Z367 8),(R u8 Z367 8)⟩,(R u102 Z1961 102),Z3318,Z5156⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7081 u64 64) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2318 109),Z3794,(R Z5541 u96 96)⟩,⟨⟨Z1196,(R Z7429 u80 80),Z1196,Z1196⟩,(R u49 Z2529 49),(R (R (R Z4202 u15 15) u79 79) u90 90),Z6078⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6474,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1712,(R u124 Z2984 124),(R (R (R Z4980 u76 76) u90 90) u96 96)⟩,⟨⟨Z503,Z6839,Z503,Z503⟩,(R u109 Z2110 109),Z3456,(R (R Z5228 u15 15) u79 79)⟩,⟨⟨(R u84 Z1018 84),(R Z7197 u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u109 Z2356 109),Z3866,(R Z5736 u96 96)⟩,⟨⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z7460 u64 64) u80 80),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,(R u49 Z2579 49),(R Z4322 u91 91),Z6154⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6568 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1818,(R u124 Z3089 124),(R Z5041 u76 76)⟩,⟨⟨(R u44 Z569 44),Z6875,(R u44 Z569 44),(R u44 Z569 44)⟩,(R Z2186 u108 108),Z3575,(R (R (R Z5258 u15 15) u79 79) u96 96)⟩,⟨⟨(R u84 Z1038 84),(R Z7301 u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z2409 109),(R (R (R Z4056 u15 15) u76 76) u79 79),Z5982⟩,⟨⟨(R u93 Z1486 93),Z7534,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2652 u20 20) u60 60),(R Z4464 u90 90),Z6288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6344 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1509 29),(R Z7742 u40 40),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u39 Z2801 39),Z4672⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6681,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1868 u108 108),(R Z3235 u64 64),(R Z5121 u90 90)⟩,⟨⟨Z789,(R Z7026 u64 64),Z789,Z789⟩,(R u44 Z2251 44),Z3680,(R (R Z5432 u90 90) u96 96)⟩,⟨⟨Z1147,(R Z7411 u80 80),Z1147,Z1147⟩,(R u113 Z2513 113),Z4150,Z6030⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7796 u64 64),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2942,(R (R (R Z4930 u15 15) u76 76) u79 79)⟩,⟨⟨(R u65 Z434 65),Z6777,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u102 Z1967 102),Z3327,Z5182⟩,⟨⟨(R Z906 u20 20),Z7128,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z2322 109),Z3823,(R (R Z5603 u90 90) u96 96)⟩,⟨⟨Z1200,(R (R Z7433 u64 64) u80 80),Z1200,Z1200⟩,(R u113 Z2549 113),(R (R Z4216 u15 15) u79 79),Z6088⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6482,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u102 Z1751 102),(R Z3020 u60 60),(R (R Z4990 u76 76) u90 90)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6847 u64 64),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z2136,Z3493,(R (R Z5234 u15 15) u79 79)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z7228,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R u109 (R u102 Z2360 102) 109),Z3876,Z5778⟩,⟨⟨Z1325,(R (R Z7466 u40 40) u80 80),Z1325,Z1325⟩,(R u49 Z2591 49),Z4346,(R Z6166 u64 64)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6584,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u44 Z1827 44),(R u124 (R Z3099 u108 108) 124),(R (R Z5058 u15 15) u79 79)⟩,⟨⟨(R u44 Z578 44),(R Z6882 u64 64),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u44 Z2197 44),Z3595,(R (R (R Z5266 u15 15) u79 79) u96 96)⟩,⟨⟨(R u93 Z1083 93),(R Z7342 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2459 u40 40) u64 64),(R (R Z4080 u76 76) u96 96),Z5994⟩,⟨⟨(R u93 Z1491 93),Z7592,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2708 113),(R Z4512 u91 91),(R Z6296 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6304 u80 80),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1498 93),Z7646,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u102 Z2768 102),(R Z4546 u96 96)⟩,⟨⟨(R u8 Z250 8),(R Z6610 u40 40),(R u8 Z250 8),(R u8 Z250 8)⟩,(R u44 Z1838 44),(R u109 (R u93 Z3150 93) 109),(R (R Z5063 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6934 u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2232,Z3617,(R (R Z5292 u15 15) u79 79)⟩,⟨⟨Z1108,(R Z7371 u40 40),Z1108,Z1108⟩,(R (R Z2484 u80 80) u108 108),(R Z4102 u76 76),Z6008⟩⟩,⟨⟨⟨Z35,Z6368,Z35,Z35⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z7762 u64 64),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R (R Z2836 u103 103) u120 120),(R (R (R Z4904 u15 15) u76 76) u79 79)⟩,⟨⟨(R u8 Z355 8),(R Z6700 u64 64),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u109 (R u102 Z1905 102) 109),Z3261,(R Z5138 u96 96)⟩,⟨⟨(R u8 Z794 8),(R Z7070 u80 80),(R u8 Z794 8),(R u8 Z794 8)⟩,(R (R u44 Z2266 44) u60 60),Z3759,(R Z5457 u96 96)⟩,⟨⟨Z1167,(R Z7418 u80 80),Z1167,Z1167⟩,(R u113 Z2519 113),Z4170,Z6052⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6456,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1659,Z7834,Z1659,Z1659⟩,(R Z2967 u60 60),(R (R Z4953 u76 76) u90 90)⟩,⟨⟨Z471,(R Z6787 u80 80),Z471,Z471⟩,(R u102 Z1974 102),Z3352,(R (R Z5212 u15 15) u79 79)⟩,⟨⟨(R Z960 u20 20),Z7165,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2328 109),Z3843,(R Z5638 u90 90)⟩,⟨⟨(R u56 Z1210 56),(R Z7451 u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u113 Z2556 113),(R (R Z4236 u15 15) u79 79),(R Z6110 u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6534,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1789,(R u124 Z3031 124),(R (R Z5007 u76 76) u96 96)⟩,⟨⟨Z536,(R Z6857 u40 40),Z536,Z536⟩,Z2156,Z3505,(R (R (R Z5245 u15 15) u79 79) u90 90)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z7278,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u109 Z2365 109),Z3883,Z5962⟩,⟨⟨(R Z1381 u28 28),(R Z7481 u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2613 113),(R (R Z4428 u90 90) u96 96),Z6214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6318 u40 40) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1502 29),Z7680,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u102 Z2780 102),Z4584⟩,⟨⟨(R u102 Z293 102),Z6656,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1850,(R Z3181 u64 64),(R (R Z5071 u15 15) u79 79)⟩,⟨⟨Z694,Z6978,Z694,Z694⟩,(R Z2238 u108 108),Z3632,(R (R Z5298 u15 15) u79 79)⟩,⟨⟨Z1137,(R Z7387 u64 64),Z1137,Z1137⟩,(R u49 Z2492 49),(R Z4120 u76 76),Z6016⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6400 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1557 29),(R (R Z7775 u40 40) u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u56 Z2841 56),(R Z4911 u76 76)⟩,⟨⟨(R u8 Z361 8),(R Z6740 u40 40),(R u8 Z361 8),(R u8 Z361 8)⟩,(R u102 Z1954 102),(R u124 Z3296 124),(R Z5146 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7076 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2314 109),Z3765,Z5493⟩,⟨⟨Z1184,(R Z7425 u80 80),Z1184,Z1184⟩,(R u49 Z2525 49),(R (R Z4194 u15 15) u79 79),Z6066⟩⟩,⟨⟨⟨Z88,(R Z6464 u40 40),Z88,Z88⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7844,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2973 124),(R Z4964 u76 76)⟩,⟨⟨Z478,(R Z6817 u64 64),Z478,Z478⟩,(R (R u39 Z2002 39) u40 40),Z3417,(R (R Z5220 u15 15) u79 79)⟩,⟨⟨(R Z988 u91 91),(R Z7192 u80 80),(R Z988 u91 91),(R Z988 u91 91)⟩,(R u45 Z2335 45),Z3855,(R Z5666 u91 91)⟩,⟨⟨(R u56 (R u8 Z1217 8) 56),(R Z7456 u80 80),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R u49 Z2576 49),Z4314,Z6136⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6552,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1814 u103 103),(R u124 Z3083 124),(R Z5015 u76 76)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R (R Z6862 u40 40) u64 64),(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,(R Z2183 u108 108),Z3564,(R (R (R Z5252 u15 15) u79 79) u91 91)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R Z7297 u80 80),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u45 Z2385 45),(R Z4050 u76 76),Z5976⟩,⟨⟨(R u29 Z1483 29),(R Z7486 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2617 113),(R Z4450 u90 90),Z6248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6336 u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1506 29),Z7735,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u56 (R u39 Z2795 39) 56),Z4666⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z6676,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,Z1857,Z3208,Z5108⟩,⟨⟨(R Z720 u80 80),(R Z7008 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u44 Z2246 44),Z3642,(R (R Z5306 u15 15) u79 79)⟩,⟨⟨Z1144,(R Z7406 u80 80),Z1144,Z1144⟩,(R u113 Z2510 113),(R Z4138 u90 90),Z6024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6416,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1594 93),Z7789,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2895 49),(R (R (R Z4923 u15 15) u76 76) u79 79)⟩,⟨⟨(R u8 Z370 8),(R Z6764 u80 80),(R u8 Z370 8),(R u8 Z370 8)⟩,(R u102 Z1962 102),Z3319,Z5172⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7108,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2319 109),Z3797,Z5550⟩,⟨⟨Z1197,(R Z7430 u80 80),Z1197,Z1197⟩,(R u49 Z2530 49),(R (R (R Z4206 u15 15) u79 79) u91 91),Z6080⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6476,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1735 u38 38),(R u124 Z2986 124),(R (R Z4981 u76 76) u90 90)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6840 u40 40),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u109 Z2121 109),Z3458,(R (R Z5229 u15 15) u79 79)⟩,⟨⟨(R u84 Z1019 84),(R Z7199 u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 (R u102 Z2357 102) 109),Z3868,(R Z5738 u96 96)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7462 u40 40) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2588 49),(R Z4326 u96 96),Z6156⟩⟩,⟨⟨⟨Z141,(R Z6572 u40 40),Z141,Z141⟩,(R u44 Z1820 44),(R u124 (R u92 Z3091 92) 124),(R Z5042 u76 76)⟩,⟨⟨Z570,Z6876,Z570,Z570⟩,Z2187,Z3589,(R (R (R Z5261 u15 15) u79 79) u96 96)⟩,⟨⟨Z1042,(R Z7304 u80 80),Z1042,Z1042⟩,(R u109 Z2411 109),(R Z4062 u76 76),Z5984⟩,⟨⟨(R u93 Z1487 93),(R Z7538 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u124 Z2662 124),(R Z4466 u90 90),(R Z6290 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6348 u64 64) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1510 29),Z7754,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u39 Z2807 39),Z4702⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6682,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R Z1869 u108 108),Z3242,(R Z5122 u90 90)⟩,⟨⟨Z790,Z7029,Z790,Z790⟩,(R u44 Z2253 44),Z3684,(R Z5433 u90 90)⟩,⟨⟨Z1148,(R Z7413 u80 80),Z1148,Z1148⟩,(R u113 Z2514 113),Z4152,Z6034⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6442,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7803 u40 40),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2946,(R (R (R Z4931 u15 15) u76 76) u79 79)⟩,⟨⟨(R u65 Z441 65),(R Z6778 u64 64),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u102 Z1968 102),Z3335,Z5192⟩,⟨⟨(R Z907 u20 20),Z7131,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u109 Z2323 109),Z3826,(R Z5610 u90 90)⟩,⟨⟨Z1201,(R Z7444 u80 80),Z1201,Z1201⟩,(R u113 Z2551 113),(R (R Z4226 u15 15) u79 79),Z6090⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6484,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1762,(R Z3023 u60 60),(R (R (R Z4991 u76 76) u91 91) u96 96)⟩,⟨⟨(R Z510 u90 90),(R Z6848 u40 40),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u44 Z2147 44),Z3495,(R (R (R (R Z5236 u15 15) u79 79) u90 90) u96 96)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z7232,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R u109 Z2361 109),Z3878,Z5841⟩,⟨⟨Z1327,(R (R (R Z7467 u40 40) u64 64) u80 80),Z1327,Z1327⟩,(R u113 Z2602 113),Z4350,(R Z6168 u64 64)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6586,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1828,(R u45 (R u29 Z3115 29) 45),(R (R Z5059 u15 15) u79 79)⟩,⟨⟨(R u44 Z580 44),(R Z6883 u64 64),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u44 Z2198 44),Z3613,(R (R (R Z5267 u15 15) u79 79) u96 96)⟩,⟨⟨Z1095,Z7357,Z1095,Z1095⟩,Z2469,(R Z4082 u76 76),Z5996⟩,⟨⟨(R u93 Z1492 93),Z7618,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2731,(R Z4526 u96 96),(R Z6300 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6310 u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1499 93),(R Z7651 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u102 Z2770 102),(R Z4548 u96 96)⟩,⟨⟨(R u8 Z261 8),(R Z6616 u40 40),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1845,(R u109 (R u93 Z3151 93) 109),(R (R Z5066 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6941 u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2235,Z3618,(R (R Z5293 u15 15) u79 79)⟩,⟨⟨Z1111,(R Z7375 u40 40),Z1111,Z1111⟩,(R Z2485 u80 80),(R Z4114 u76 76),Z6010⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1553,(R Z7770 u40 40),Z1553,Z1553⟩,(R (R Z2837 u103 103) u120 120),(R Z4906 u76 76)⟩,⟨⟨(R u8 Z356 8),(R Z6708 u64 64),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u109 (R u102 Z1906 102) 109),Z3263,(R Z5141 u96 96)⟩,⟨⟨(R u8 Z795 8),(R Z7072 u80 80),(R u8 Z795 8),(R u8 Z795 8)⟩,(R u45 Z2299 45),Z3762,(R Z5458 u96 96)⟩,⟨⟨Z1172,(R Z7419 u80 80),Z1172,Z1172⟩,(R u113 Z2521 113),Z4171,Z6054⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7835,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2969 u60 60),(R (R Z4954 u76 76) u91 91)⟩,⟨⟨Z472,(R Z6789 u80 80),Z472,Z472⟩,(R u102 Z1975 102),Z3357,(R (R Z5215 u15 15) u79 79)⟩,⟨⟨(R u84 Z968 84),(R Z7173 u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u45 Z2330 45),Z3847,(R Z5642 u90 90)⟩,⟨⟨(R u56 (R u8 Z1211 8) 56),(R (R Z7452 u64 64) u80 80),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,(R u113 Z2557 113),(R (R Z4246 u15 15) u79 79),Z6118⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6536,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1811,(R Z3051 u91 91),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R Z6858 u40 40),(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z2171,Z3506,(R (R (R Z5246 u15 15) u79 79) u90 90)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z7285,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,Z2382,Z3884,(R Z5970 u80 80)⟩,⟨⟨(R Z1383 u28 28),(R (R Z7482 u64 64) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2614 113),(R Z4432 u90 90),Z6222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6328 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1503 29),(R Z7684 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2782 u120 120),Z4652⟩,⟨⟨(R Z294 u72 72),(R Z6670 u64 64),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1851,(R Z3182 u64 64),(R (R Z5072 u15 15) u79 79)⟩,⟨⟨Z695,Z6992,Z695,Z695⟩,(R Z2239 u108 108),Z3633,(R (R Z5301 u15 15) u79 79)⟩,⟨⟨Z1140,Z7390,Z1140,Z1140⟩,(R u49 Z2505 49),(R (R Z4122 u15 15) u79 79),Z6018⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6402,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1564 29),Z7782,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2847 56),(R Z4916 u76 76)⟩,⟨⟨(R u8 Z364 8),Z6748,(R u8 Z364 8),(R u8 Z364 8)⟩,(R u102 Z1956 102),(R u124 Z3302 124),(R Z5147 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7078 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2316 109),Z3767,Z5494⟩,⟨⟨Z1193,(R (R Z7426 u40 40) u80 80),Z1193,Z1193⟩,(R u49 Z2526 49),(R (R Z4196 u15 15) u79 79),Z6068⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6470,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z2975 124),(R Z4965 u76 76)⟩,⟨⟨Z483,Z6819,Z483,Z483⟩,(R u102 Z2067 102),Z3427,(R (R Z5221 u15 15) u79 79)⟩,⟨⟨(R u84 Z1016 84),(R (R Z7194 u40 40) u80 80),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u45 Z2336 45),Z3857,(R Z5732 u96 96)⟩,⟨⟨(R u56 (R u8 Z1221 8) 56),(R Z7457 u80 80),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u49 Z2577 49),Z4316,Z6148⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6556,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1815,(R u124 (R u92 Z3085 92) 124),(R Z5020 u76 76)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z6869,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R Z2184 u108 108),Z3566,(R (R (R Z5253 u15 15) u79 79) u91 91)⟩,⟨⟨(R u84 Z1034 84),(R Z7298 u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u45 Z2394 45),(R Z4052 u76 76),Z5978⟩,⟨⟨(R u93 Z1484 93),(R (R Z7488 u64 64) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2626,(R Z4452 u90 90),Z6274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6341 u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1507 29),Z7736,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u56 Z2796 56),Z4668⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6678,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1863,Z3209,(R (R Z5116 u90 90) u96 96)⟩,⟨⟨(R Z721 u80 80),(R Z7010 u40 40),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u44 Z2247 44),Z3644,(R (R Z5312 u15 15) u79 79)⟩,⟨⟨Z1145,(R Z7409 u80 80),Z1145,Z1145⟩,(R u113 Z2511 113),(R Z4146 u96 96),(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z7790 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u49 Z2902 49),(R (R (R (R Z4924 u15 15) u76 76) u79 79) u90 90)⟩,⟨⟨(R (R u8 Z377 8) u40 40),(R Z6771 u40 40),(R (R u8 Z377 8) u40 40),(R (R u8 Z377 8) u40 40)⟩,(R u102 Z1963 102),Z3320,Z5176⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7112,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2320 109),Z3799,Z5576⟩,⟨⟨Z1198,(R Z7431 u80 80),Z1198,Z1198⟩,(R u49 Z2531 49),(R (R (R Z4210 u15 15) u79 79) u96 96),Z6082⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6478,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1736,(R Z2997 u90 90),(R (R Z4984 u76 76) u90 90)⟩,⟨⟨(R Z507 u76 76),Z6842,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u109 Z2122 109),Z3488,(R (R Z5230 u15 15) u79 79)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z7200 u80 80),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,(R u109 Z2358 109),Z3874,Z5768⟩,⟨⟨Z1316,(R (R Z7463 u40 40) u80 80),Z1316,Z1316⟩,(R u49 Z2589 49),Z4330,Z6162⟩⟩,⟨⟨⟨(R u8 Z148 8),Z6580,(R u8 Z148 8),(R u8 Z148 8)⟩,Z1821,(R u124 (R u92 Z3093 92) 124),(R Z5045 u76 76)⟩,⟨⟨(R u44 Z572 44),(R Z6877 u64 64),(R u44 Z572 44),(R u44 Z572 44)⟩,(R Z2188 u108 108),Z3591,(R (R (R Z5262 u15 15) u79 79) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R Z7305 u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2420 109),(R (R Z4070 u76 76) u90 90),Z5990⟩,⟨⟨(R u93 Z1488 93),(R Z7556 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u124 (R u84 Z2669 84) 124),(R Z4486 u91 91),(R Z6292 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1534 93),(R Z7758 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2828,Z4706⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6683,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R Z1870 u108 108),Z3258,(R Z5125 u90 90)⟩,⟨⟨(R u8 Z791 8),(R Z7053 u80 80),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u44 Z2255 44),Z3729,(R Z5436 u90 90)⟩,⟨⟨Z1154,(R Z7414 u80 80),Z1154,Z1154⟩,(R u113 Z2516 113),Z4162,(R Z6042 u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6444,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1630 u64 64),(R Z7806 u40 40),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2953,(R (R (R Z4932 u15 15) u76 76) u79 79)⟩,⟨⟨Z455,(R Z6781 u80 80),Z455,Z455⟩,(R u102 Z1969 102),Z3337,(R (R Z5208 u15 15) u79 79)⟩,⟨⟨(R Z934 u90 90),Z7139,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u109 Z2324 109),Z3827,(R Z5611 u90 90)⟩,⟨⟨(R u8 Z1204 8),(R (R Z7445 u40 40) u80 80),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u113 Z2553 113),(R (R Z4230 u15 15) u79 79),Z6092⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6486,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1765,(R u124 Z3026 124),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6850,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u44 Z2150 44),Z3498,(R (R (R Z5240 u15 15) u79 79) u90 90)⟩,⟨⟨(R u84 Z1025 84),(R Z7237 u64 64),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u109 Z2362 109),Z3879,Z5856⟩,⟨⟨(R Z1328 u28 28),(R Z7475 u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u113 Z2604 113),(R Z4378 u96 96),(R Z6174 u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6588,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u44 Z1832 44),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5060 u15 15) u79 79) u90 90)⟩,⟨⟨(R u44 Z583 44),(R Z6902 u80 80),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u44 Z2199 44),Z3614,(R (R Z5272 u15 15) u79 79)⟩,⟨⟨Z1101,(R Z7361 u64 64),Z1101,Z1101⟩,Z2475,(R Z4094 u76 76),(R Z5998 u40 40)⟩,⟨⟨(R u93 Z1494 93),(R Z7622 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2734,(R Z4528 u96 96),(R Z6301 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15761 ok15761)
