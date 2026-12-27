import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039055815114819) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 1130485978969063432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 7674728322658879438870) (lf 14430134419) (lf 14430134419)) (lf 1040507)) (node (node (lf 110512261111943) (lf 819747494782369822) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239992635415) (lf 138005085290612) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 936857585956028486) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 100065692762246) (lf 963862685006004264) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592311) (lf 1153003977105915912) (lf 4362592311) (lf 4362592311)) (node (lf 68727060930667) (lf 8560226107782356140102) (lf 68727060930667) (lf 68727060930667)) (lf 3260777)) (node (node (lf 8486285992611741450374) (lf 9298059832039456702516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 1062926485121859596) (lf 57730333810761) (lf 57730333810761)) (lf 9445818464107210014896) (lf 138546787147806))) (node (node (node (lf 1597587) (lf 1134999473395925008) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 138001058463756) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116164807) (lf 1107967979624792086) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609606910140)) (node (node (lf 9887652990688889487364) (lf 819754091852234782) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 100617327796375) (lf 1130531062973005892) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 1071986465498316908) (lf 7449944167) (lf 7449944167)) (lf 3457327)) (node (node (lf 12617678988) (lf 1135001672419377196) (lf 12617678988) (lf 12617678988)) (node (lf 175926223028284) (lf 882806691161735176) (lf 175926223028284) (lf 175926223028284)) (node (lf 9298240007368016167084) (lf 1044949469739286608) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309941)) (node (node (lf 128104984289447) (lf 8855337975369133785142) (lf 128104984289447) (lf 128104984289447)) (node (lf 936859236700815496) (lf 7674737325460087685134) (lf 936859236700815496) (lf 936859236700815496)) (lf 1675403390463279156) (lf 98966985769012))) (node (node (node (lf 13221568645) (lf 98961147199504) (lf 13221568645) (lf 13221568645)) (node (lf 97318457409704) (lf 1130531059885998102) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728715) (lf 9076689887159191650340) (lf 1728715) (lf 1728715)) (lf 17249067249)) (node (node (lf 95667109314694) (lf 138546787123230) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717040857256) (lf 138004279394392) (lf 101717040857256) (lf 101717040857256)) (node (lf 16040911015) (lf 1098992670636671056) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 29139809902597) (lf 8855247898978539700270) (lf 29139809902597) (lf 29139809902597)) (node (lf 11953940559313576148996) (lf 8707754990291166740488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194287) (lf 1108016358136594520) (lf 16175194287) (lf 16175194287)) (lf 3408255)) (node (node (lf 8560118009301034123400) (lf 117653516156992) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827885064449117683724) (lf 140749837598740) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826975260727) (lf 5100822592))) (node (node (node (lf 4765048839) (lf 139646432968720) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785684) (lf 1130517866820010022) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1990885) (lf 1107976775717814310) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 1220629) (lf 783718698434543656) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 792710509358055432) (lf 2056363) (lf 2056363)) (node (lf 15638241449) (lf 936856480538820676) (lf 15638241449) (lf 15638241449)) (lf 3244369)) (node (node (lf 30239724216359) (lf 8855401021365870575662) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9076861008551869251592) (lf 44535120453701) (lf 44535120453701)) (lf 1657386792662138960) (lf 95668450738206)) (node (node (lf 11068532865973856059404) (lf 1080981565829988428) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130855441318030) (lf 7305658333195195957270) (lf 130855441318030) (lf 130855441318030)) (lf 16577896681) (lf 1080973874818842696)))) (node (node (node (node (lf 1138821) (lf 95660598870032) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 138001058430984) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 7674737329858134196246) (lf 16443400341) (lf 16443400341)) (lf 2056435)) (node (node (lf 900812293645844612) (lf 1080956277062172702) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424633159703) (lf 138001998348358) (lf 65424633159703) (lf 65424633159703)) (node (lf 6778560549) (lf 114361021169744) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 117659959222406) (lf 783720897457799212) (lf 117659959222406) (lf 117659959222406)) (node (lf 4228309039) (lf 1153011673687425032) (lf 4228309039) (lf 4228309039)) (node (lf 68727060930637) (lf 1044943972181147718) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 22542605918217) (lf 1144013269854945332) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 1153051256375050252) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7986913395) (lf 1080956277062172707))) (node (node (node (lf 1409359877) (lf 963864884028997648) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 138000521609230) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211594469526) (lf 9076861016248450646038) (lf 118211594469526) (lf 118211594469526)) (lf 14093884496544902398014)) (node (node (lf 11610988677) (lf 1080962874132037662) (lf 11610988677) (lf 11610988677)) (node (lf 135802505322663) (lf 140754334285892) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986864231) (lf 140753998577782) (lf 7986864231) (lf 7986864231)) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 9298059827641410191404) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1044936277747367944) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 1107999865461997648) (lf 1957999) (lf 1957999)) (lf 3342711)) (node (node (lf 101716705222821) (lf 1080963973643862070) (lf 101716705222821) (lf 101716705222821)) (node (lf 1044949476249731208) (lf 8707908115977032499214) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443662517) (lf 1135006070465912884))) (node (node (node (lf 13221666949) (lf 1144013269854748688) (lf 13221666949) (lf 13221666949)) (node (lf 131953275011240) (lf 138000521789476) (lf 131953275011240) (lf 131953275011240)) (node (lf 8389369933) (lf 9076734923155465437220) (lf 8389369933) (lf 8389369933)) (lf 2105585)) (node (node (lf 44531361882121) (lf 1080973869248479262) (lf 44531361882121) (lf 44531361882121)) (node (lf 516139) (lf 1130533264412213352) (lf 516139) (lf 516139)) (node (lf 1908841) (lf 135252279214168) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 900815587818078254) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504451858498) (lf 8560226073697495678984) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 17114718439) (lf 8781713156148537688168) (lf 17114718439) (lf 17114718439)) (lf 10938990608)) (node (node (lf 7181033515) (lf 1080981565829988416) (lf 7181033515) (lf 7181033515)) (node (lf 16040730827) (lf 8560226080294565445652) (lf 16040730827) (lf 16040730827)) (lf 16577880279) (lf 131948912074816))) (node (node (node (lf 13355786375) (lf 1135017065582231568) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 1130534359494672422) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990887) (lf 1153056755678101542) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 12147925125) (lf 9371756729744811786280) (lf 12147925125) (lf 12147925125)) (node (lf 4362575917) (lf 792711608869699592) (lf 4362575917) (lf 4362575917)) (node (lf 8855486620552901755048) (lf 9076734940747651481668) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391835)) (node (node (lf 88859811120685952419553314) (lf 9372026949020989390894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852103) (lf 792711609138135052) (lf 48933703852103) (lf 48933703852103)) (lf 132507192074449) (lf 4295254046)) (node (node (lf 130303739125925) (lf 1144046255204073548) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 891809493309505558) (lf 62127843418129) (lf 62127843418129)) (lf 16577798329) (lf 1144024264971190339)))) (node (node (node (node (lf 1138823) (lf 5100519440) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 137997836812296) (lf 61026049777679) (lf 61026049777679)) (node (lf 16376283284) (lf 936831191771381782) (lf 16376283284) (lf 16376283284)) (lf 14020088513050675347516)) (node (node (lf 1006739467) (lf 900814488306286622) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957911) (lf 138004548485228) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241445) (lf 1107999869354557520) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 5972860937) (lf 9297969755648862617644) (lf 5972860937) (lf 5972860937)) (node (lf 8523341871) (lf 8707610875103090622472) (lf 8523341871) (lf 8523341871)) (node (lf 68726792233005) (lf 140750776631366) (lf 68726792233005) (lf 68726792233005)) (lf 3342703)) (node (node (lf 1333088032240467976) (lf 900819985864589366) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128107132035271) (lf 7305586271203111387150) (lf 128107132035271) (lf 128107132035271)) (lf 16577880275) (lf 1080958476085461027))) (node (node (node (lf 2483134469) (lf 819750793317302288) (lf 2483134469) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 1130494775867523092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973401673) (lf 8707610890496253411364) (lf 5973401673) (lf 5973401673)) (lf 140204310388927)) (node (node (lf 17043571204103) (lf 100060658843678) (lf 17043571204103) (lf 17043571204103)) (node (lf 9076653869361651925142) (lf 1130534361642156102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986798631) (lf 140750643200068) (lf 7986798631) (lf 7986798631)) (lf 3473723)) (node (node (lf 352291) (lf 8855401020266358947884) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 882780299661443080) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 9076843033735778336848) (lf 69826572574767) (lf 69826572574767)) (lf 3375485)) (node (node (lf 128105521160357) (lf 9298122883533751631926) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663115) (lf 7674521155976508391444) (lf 1663115) (lf 1663115)) (lf 2072821) (lf 900819985864507427))) (node (node (node (lf 1543577607) (lf 963870381587218448) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 2105553) (lf 8707908128071660404772) (lf 2105553) (lf 2105553)) (lf 3293443)) (node (node (lf 1225023080250851336) (lf 131948912148510) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548467) (lf 140754334580840) (lf 1548467) (lf 1548467)) (node (lf 108807456308923179341512744) (lf 140753327554668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227975)) (node (node (lf 125906229469349) (lf 1135002771931004974) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052551) (lf 1044909887320686600) (lf 14430052551) (lf 14430052551)) (node (lf 9372026984762366017710) (lf 1153056760107286632) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 109955995164688)) (node (node (lf 11745452171) (lf 1144046255204073536) (lf 11745452171) (lf 11745452171)) (node (lf 16040681671) (lf 8707908119275567382548) (lf 16040681671) (lf 16040681671)) (lf 17114783927) (lf 139646432993344))) (node (node (node (lf 11208417415) (lf 138546787221520) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 16845832368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925283) (lf 12349472856) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 2080563219) (lf 900812289283194920) (lf 2080563219) (lf 2080563219)) (node (lf 8389107757) (lf 8707529810309797806088) (lf 8389107757) (lf 8389107757)) (node (lf 109412288176133265261412394) (lf 1107993268392230980) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3514795)) (node (node (lf 100617059377319) (lf 98961147297844) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 7674584201973245181964) (lf 48933166964745) (lf 48933166964745)) (lf 141303419347177) (lf 109955995164702)) (node (node (lf 103915728511117) (lf 9372081028500401651824) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948553) (lf 140749300744214) (lf 16174948553) (lf 16174948553)) (lf 17248886969) (lf 117653516156995)))) (node (node (node (node (lf 1204363) (lf 139646432690192) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 1130538755527983112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 9076734915458884042774) (lf 48934106488855) (lf 48934106488855)) (lf 141304224719085)) (node (node (lf 909820592747806859) (lf 1135001672419213342) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802505339063) (lf 17181925560) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443547845) (lf 17181311064) (lf 16443547845) (lf 16443547845)) (lf 3375405)) (node (node (lf 253979) (lf 900814488306450476) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 891809492369981448) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 1153051260267364422) (lf 132507057823917) (lf 132507057823917)) (lf 3482023)) (node (node (lf 92919941079177) (lf 1135007169977516086) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 936845489046421518) (lf 114912455598217) (lf 114912455598217)) (lf 68727329415221) (lf 95662612439086))) (node (node (node (lf 4630814725) (lf 1080959575597105168) (lf 4630814725) (lf 4630814725)) (node (lf 97318524526761) (lf 140754333892628) (lf 97318524526761) (lf 97318524526761)) (node (lf 761883) (lf 140749837729828) (lf 761883) (lf 761883)) (lf 1148555360443678910)) (node (node (lf 9961448974183116652550) (lf 109955995140126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107974313) (lf 1130531063778312272) (lf 101717107974313) (lf 101717107974313)) (node (lf 15638257863) (lf 140750777417798) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 1400995) (lf 9372026947921477763116) (lf 1400995) (lf 1400995)) (node (lf 55530505183301) (lf 1153029265873731592) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192090799) (lf 1108013059601662040) (lf 132507192090799) (lf 132507192090799)) (lf 3506557)) (node (node (lf 128105521160329) (lf 963880277192015936) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 96766956077076) (lf 44535388872717) (lf 44535388872717)) (lf 2007221) (lf 1135007169977540662))) (node (node (node (lf 2617368583) (lf 5100797968) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 140754334023716) (lf 1482805) (lf 1482805)) (node (lf 942187) (lf 1044936279760633894) (lf 942187) (lf 942187)) (lf 3482023)) (node (node (lf 12013707411) (lf 1135024762163740702) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 140754334629998) (lf 1564843) (lf 1564843)) (node (lf 15638257865) (lf 891820484265033796) (lf 15638257865) (lf 15638257865)) (lf 3457353)) (node (node (lf 8412490009117514285188) (lf 9298059828740921819182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 8707908112678497615880) (lf 15503909063) (lf 15503909063)) (lf 62129856913489) (lf 117658683621392)) (node (node (lf 1417261) (lf 9371909869724328706120) (lf 1417261) (lf 1417261)) (node (lf 130855844004038) (lf 738672808166719510) (lf 130855844004038) (lf 130855844004038)) (lf 140204310323415) (lf 963880277192015939))) (node (node (node (lf 2751602697) (lf 1144031961552699408) (lf 2751602697) (lf 2751602697)) (node (lf 9002839869819446395028) (lf 16845766744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7315726437) (lf 891820490170613828) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 5838921751) (lf 7896107275837910876200) (lf 5838921751) (lf 5838921751)) (node (lf 1548461) (lf 828744803935240200) (lf 1548461) (lf 1548461)) (node (lf 16040943819) (lf 1153049061109858372) (lf 16040943819) (lf 16040943819)) (lf 3260771)) (node (node (lf 127005875364007) (lf 1144013269854847028) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 140749837533196) (lf 44535120437257) (lf 44535120437257)) (lf 141303419347121) (lf 117658683621406)) (node (node (lf 130304812884133) (lf 138005084799003) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761491) (lf 101165136805910) (lf 1761491) (lf 1761491)) (lf 140753999036600) (lf 1080981569252753494))))) (node (node (node (node (node (lf 548871) (lf 1144046255204073539) (lf 548871) (lf 548871)) (node (lf 8707709976289488486540) (lf 1130493675550572552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309182611) (lf 882787996242837526) (lf 16309182611) (lf 16309182611)) (lf 1007723)) (node (node (lf 92368171745412) (lf 92363272028190) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424633258023) (lf 138005219508342) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693605) (lf 108863463030854) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 117657878806662) (lf 9298122875837170237480) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362592303) (lf 828752500516749320) (lf 4362592303) (lf 4362592303)) (node (lf 62129722712141) (lf 8707800060372300988486) (lf 62129722712141) (lf 62129722712141)) (lf 3309929)) (node (node (lf 8486322021408760414342) (lf 9371846808334429126708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 1107962482066653196) (lf 48933703852041) (lf 48933703852041)) (lf 8892402629997261095088) (lf 139648916504606))) (node (node (node (lf 7158066364012550996100) (lf 810742494416699408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 1130531059214909452) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 140747555405846) (lf 118211661586583) (lf 118211661586583)) (lf 1139548161054703804)) (node (node (lf 9887797105876965343236) (lf 98960341893150) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135801968418983) (lf 1130533261996294212) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986815079) (lf 1108015262517346412) (lf 7986815079) (lf 7986815079)) (lf 3391797)) (node (node (lf 52228882882575) (lf 1144008871808335916) (lf 52228882882575) (lf 52228882882575)) (node (lf 21475369022) (lf 891813890416492552) (lf 21475369022) (lf 21475369022)) (node (lf 1080994218402152620) (lf 1062963868517204048) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211639)) (node (node (lf 101716168335497) (lf 9298059833138968330294) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 8707800029585975410702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1675407238955302964) (lf 900818886352863267))) (node (node (node (lf 11074117765) (lf 963869282075574288) (lf 11074117765) (lf 11074117765)) (node (lf 1080961229026328744) (lf 140747555692566) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2056403) (lf 936838888352776228) (lf 2056403) (lf 2056403)) (lf 17249050865)) (node (node (lf 9346855575561) (lf 139646432968734) (lf 9346855575561) (lf 9346855575561)) (node (lf 516157) (lf 138004682096728) (lf 516157) (lf 516157)) (node (lf 16577781959) (lf 1107999869891428432) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 88255274414894044227608610) (lf 819750793988456494) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369576645) (lf 9076689871766028861448) (lf 15369576645) (lf 15369576645)) (node (lf 17114718443) (lf 140753461166168) (lf 17114718443) (lf 17114718443)) (lf 3441023)) (node (node (lf 8560118009301034107016) (lf 131948912148544) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947084) (lf 7674728321559367811092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 117658683621440))) (node (node (node (lf 9597689991) (lf 109956263641104) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 137999850078246) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876163) (lf 140748629147686) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 12147925139) (lf 7379481348182792060968) (lf 12147925139) (lf 12147925139)) (node (lf 1126004373065187498) (lf 9076428662987640897544) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16175145161) (lf 8560226106682844512324) (lf 16175145161) (lf 16175145161)) (lf 3473751)) (node (node (lf 56628540153895) (lf 9298122879135705120814) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 1153051256106614792) (lf 48933166964805) (lf 48933166964805)) (lf 1657386792527921232) (lf 95662008287262)) (node (node (lf 11068532865973856010252) (lf 1135024762163740748) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1712209) (lf 7674593214670058078230) (lf 1712209) (lf 1712209)) (lf 16577896633) (lf 1135017068199903304)))) (node (node (node (node (lf 1204357) (lf 100059182252048) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 1130511267736879112) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 8560181045397803286550) (lf 16443285653) (lf 16443285653)) (lf 2056427)) (node (node (lf 109962438189190) (lf 1134999473395925022) (lf 109962438189190) (lf 109962438189190)) (node (lf 11437260579116744491030) (lf 138002669437008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15906709733) (lf 1044949474571255888) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 1543675913) (lf 810742495222071340) (lf 1543675913) (lf 1543675913)) (node (lf 4228309023) (lf 828753600028393480) (lf 4228309023) (lf 4228309023)) (node (lf 68727060930605) (lf 1062958370959065158) (lf 68727060930605) (lf 68727060930605)) (lf 3162479)) (node (node (lf 57727112241189) (lf 8855401024664405458996) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 792716007318929422) (lf 114912455614661) (lf 114912455614661)) (lf 7986896947) (lf 1144006675268616232))) (node (node (node (lf 2483101701) (lf 1080958476085461008) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 138001058480142) (lf 131404458745999) (lf 131404458745999)) (node (lf 135254360342678) (lf 9076897045045469675542) (lf 135254360342678) (lf 135254360342678)) (lf 14093884496544365527102)) (node (node (lf 94567463469188) (lf 1135006070465789982) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968320663) (lf 1130517868967493702) (lf 135801968320663) (lf 135801968320663)) (node (lf 7449927751) (lf 936856486981271620) (lf 7449927751) (lf 7449927751)) (lf 3506487)) (node (node (lf 10551960982613777399822) (lf 9371846803936382615596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 140749837500424) (lf 614467) (lf 614467)) (node (lf 69826572574827) (lf 140751447720016) (lf 69826572574827) (lf 69826572574827)) (lf 3449251)) (node (node (lf 97318121808009) (lf 1135007169977614390) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 9076861011850404134926) (lf 1663051) (lf 1663051)) (lf 139104664576181) (lf 1144013272338382900))) (node (node (node (lf 13221798021) (lf 100059853537296) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 138001058660388) (lf 3691421747) (lf 3691421747)) (node (lf 8523604055) (lf 1153035864822644772) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 1224988445433233416) (lf 1135017065582231582) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 417835) (lf 1130534363923857512) (lf 417835) (lf 417835)) (node (lf 62129453998121) (lf 17181376600) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)) (node (node (lf 99517413531813) (lf 95662612414510) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 8707800026287440527368) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140203773452463) (lf 9003074085033454960744) (lf 140203773452463) (lf 140203773452463)) (lf 4496539664)) (node (node (lf 11745468587) (lf 1135024762163740736) (lf 11745468587) (lf 11745468587)) (node (lf 16040730823) (lf 1153035863748902932) (lf 16040730823) (lf 16040730823)) (lf 16577880247) (lf 138549404860480))) (node (node (node (lf 10134610055) (lf 1144024264971190288) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 1130537658029604902) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892515) (lf 107764488994884) (lf 1892515) (lf 1892515)) (lf 3244303)) (node (node (lf 1220741) (lf 819747495453573160) (lf 1220741) (lf 1220741)) (node (lf 8389140541) (lf 792714907404632072) (lf 8389140541) (lf 8389140541)) (node (lf 1925227) (lf 1044942872669519940) (lf 1925227) (lf 1925227)) (lf 3473755)) (node (node (lf 88859811084653856798556166) (lf 7379517383576880857140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 792716007184711692) (lf 57729796874311) (lf 57729796874311)) (lf 132507192074417) (lf 10939269150)) (node (node (lf 103915728511141) (lf 9298239994716249522262) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843385361) (lf 936845489583292438) (lf 62127843385361) (lf 62127843385361)) (lf 17248985321) (lf 1144024269602144328)))) (node (node (node (node (lf 1204359) (lf 117653515780112) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 1130531058946473992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16376168596) (lf 8560226081394077073430) (lf 16376168596) (lf 16376168596)) (lf 14020088513050675216444)) (node (node (lf 9597722763) (lf 94563100622878) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 138004682702958) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443613413) (lf 140751448440912) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 153933104447496) (lf 819749694476828716) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341855) (lf 1153012773199069192) (lf 8523341855) (lf 8523341855)) (node (lf 110016824868412175078228012) (lf 9076843028238220197958) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375473)) (node (node (lf 1333122667058085896) (lf 100060658925622) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 114912455614601) (lf 675618015336906766) (lf 114912455614601) (lf 114912455614601)) (lf 16577880243) (lf 1135001672419401772))) (node (node (node (lf 4630618117) (lf 95661806960656) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 138000521658388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 189121973370952) (lf 936845490522816548) (lf 189121973370952) (lf 189121973370952)) (lf 1153061709118619886)) (node (node (lf 25840603766799) (lf 1080963973643681822) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076626847213796245654) (lf 1130537660177088582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6912794663) (lf 936857586492899398) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 417827) (lf 9298122878036193493036) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 8560172030501967134728) (lf 1663171) (lf 1663171)) (node (lf 69826438324271) (lf 9076861048134287851600) (lf 69826438324271) (lf 69826438324271)) (lf 3391869)) (node (node (lf 101716705222793) (lf 9298239977124063477814) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772246155) (lf 1153003977911222292) (lf 15772246155) (lf 15772246155)) (lf 16980549813) (lf 100060658950198))) (node (node (node (lf 2617319431) (lf 1080963973643681808) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 1130534359360454692) (lf 12282388627) (lf 12282388627)) (node (lf 2097360) (lf 9076861023945032040484) (lf 2097360) (lf 2097360)) (lf 3318163)) (node (node (lf 1225023080250834952) (lf 138546787221534) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548459) (lf 1130538762238869612) (lf 1548459) (lf 1548459)) (node (lf 13282128667113555558440) (lf 140753461772398) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260743)) (node (node (lf 125906229502117) (lf 1144009971319963694) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 1062924286098604040) (lf 15503794375) (lf 15503794375)) (node (lf 1974385) (lf 9076870070726705397868) (lf 1974385) (lf 1974385)) (lf 109964249595920)) (node (node (lf 15772016811) (lf 1144052852273938496) (lf 15772016811) (lf 15772016811)) (node (lf 13624729743) (lf 9076861015148939018260) (lf 13624729743) (lf 13624729743)) (lf 16577781975) (lf 109956263641155))) (node (node (node (lf 13355901063) (lf 139646433067024) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 138001864065092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1990819) (lf 127555698294888) (lf 1990819) (lf 1990819)) (lf 3490065)) (node (node (lf 5838659603) (lf 963862685005905960) (lf 5838659603) (lf 5838659603)) (node (lf 12685058221) (lf 1153002877594271752) (lf 12685058221) (lf 12685058221)) (node (lf 16040960235) (lf 140750642413636) (lf 16040960235) (lf 16040960235)) (lf 3162467)) (node (node (lf 96218610196615) (lf 963869282075672628) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 101166882062348) (lf 57729259986953) (lf 57729259986953)) (lf 132507057856721) (lf 109964249595934)) (node (node (lf 130304812916909) (lf 137997836312584) (lf 130304812916909) (lf 130304812916909)) (node (lf 1974481) (lf 882806692101259286) (lf 1974481) (lf 1974481)) (lf 140753999134952) (lf 131948912148547)))) (node (node (node (node (lf 1335435) (lf 810740295393411088) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 140754333794312) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426915254295) (lf 1153035863883120662) (lf 65426915254295) (lf 65426915254295)) (lf 1153060609606975724)) (node (node (lf 1155085) (lf 95661806960670) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1130512371275055172) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443547813) (lf 1062977067220303976) (lf 16443547813) (lf 16443547813)) (lf 3391789)) (node (node (lf 1220749) (lf 94563100786732) (lf 1220749) (lf 1220749)) (node (lf 175926223028284) (lf 936845488643768328) (lf 175926223028284) (lf 175926223028284)) (node (lf 139104396091565) (lf 9076870049835984470086) (lf 139104396091565) (lf 139104396091565)) (lf 3178869)) (node (node (lf 128104447402149) (lf 1144014369366474806) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 140749300678670) (lf 128106595131529) (lf 128106595131529)) (lf 68727329300533) (lf 963865988708352046))) (node (node (node (lf 9463472261) (lf 1135002771930857488) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 1130494776001740822) (lf 132503030849709) (lf 132503030849709)) (node (lf 778315) (lf 7674728330355460833316) (lf 778315) (lf 778315)) (lf 17249067261)) (node (node (lf 9961448981879765196806) (lf 5100797982) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12416639157) (lf 1130534362313244752) (lf 12416639157) (lf 12416639157)) (node (lf 15638257831) (lf 114361558040656) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 1466531) (lf 810743594733699118) (lf 1466531) (lf 1466531)) (node (lf 11953940561512800755778) (lf 7674737322161552801800) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 132507192058031) (lf 140753058463832) (lf 132507192058031) (lf 132507192058031)) (lf 3539325)) (node (node (lf 8560118009301034123428) (lf 1080973869248479296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928820162573) (lf 1107982275289464852) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461493) (lf 109955995164736))) (node (node (node (lf 4764852231) (lf 117653516058640) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 138000521805862) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 140749837746214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 12013723795) (lf 1144031961552699422) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 140754334679156) (lf 2056383) (lf 2056383)) (node (lf 15638257833) (lf 8560181070686570725444) (lf 15638257833) (lf 15638257833)) (lf 3391821)) (node (node (lf 8412526037914533249156) (lf 9371846805035894243374) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 9076842994153359736840) (lf 14430036103) (lf 14430036103)) (lf 62129722695761) (lf 131948912074768)) (node (node (lf 59926403915789) (lf 9298239987019668127816) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362766901390) (lf 9002749780780306956310) (lf 114362766901390) (lf 114362766901390)) (lf 140204310192311) (lf 963880284506996808))) (node (node (node (lf 4899086345) (lf 1135039055815114768) (lf 4899086345) (lf 4899086345)) (node (lf 9002857884217955877012) (lf 138004279984232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852597349) (lf 936856486444400708) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 47832447049751) (lf 8855337967672552390696) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 7305586267904576503816) (lf 16980091053) (lf 16980091053)) (node (lf 16040943787) (lf 9076861041537218084932) (lf 16040943787) (lf 16040943787)) (lf 3342691)) (node (node (lf 127005338427527) (lf 900818886621462580) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 882782498684698636) (lf 57730333745221) (lf 57730333745221)) (lf 141303419314353) (lf 131952334995486)) (node (node (lf 130303739076749) (lf 138005219033115) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 1044936278686892054) (lf 1990867) (lf 1990867)) (lf 140753864818872) (lf 1135024764781297750))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852273938499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1130494775062216712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443400389) (lf 9076680872263355498518) (lf 16443400389) (lf 16443400389)) (lf 2072827)) (node (node (lf 109960357789828) (lf 900812289282998302) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633258007) (lf 17181925552) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852564549) (lf 1107994371796418630) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 117659959222418) (lf 9298239969427482083368) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592287) (lf 7674584199774221926408) (lf 4362592287) (lf 4362592287)) (node (lf 68726792478797) (lf 9076734941847163109446) (lf 68726792478797) (lf 68726792478797)) (lf 3342697)) (node (node (lf 8486322024707295297670) (lf 963869282075770932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 140746884317196) (lf 57729796874249) (lf 57729796874249)) (lf 9445818464106941382832) (lf 92369916002344))) (node (node (node (lf 1089541) (lf 94562295316496) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 1130533258238197772) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 9076843001849941131286) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 81000834017446539126980612) (lf 900818886352863262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135801968418967) (lf 1130537660042870852) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047274567) (lf 140753327489132) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 10551816850382935736334) (lf 900814488574951468) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 21475369020) (lf 936849886690279432) (lf 21475369020) (lf 21475369020)) (node (lf 1135039063399415980) (lf 1071971067906162768) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3252619)) (node (node (lf 128105521160359) (lf 9371846809433940754486) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044945627757707400) (lf 9076734911060837531662) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16980549875) (lf 963869287243235380))) (node (node (node (lf 13221601413) (lf 1080962874132037648) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 140754333909014) (lf 131953275027628) (lf 131953275027628)) (node (lf 2056395) (lf 8560226089090658467876) (lf 2056395) (lf 2056395)) (lf 2105597)) (node (node (lf 44531361898509) (lf 109956263641118) (lf 44531361898509) (lf 44531361898509)) (node (lf 499763) (lf 138005219033176) (lf 499763) (lf 499763)) (node (lf 16577781927) (lf 140751448506448) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 88255274378863047984037892) (lf 8855256906177794457646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495621) (lf 1153030365385375752) (lf 13490495621) (lf 13490495621)) (node (lf 140203773485231) (lf 1108019656671527000) (lf 140203773485231) (lf 140203773485231)) (lf 3506559)) (node (node (lf 3154485291) (lf 138546787221568) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 1153029266679037972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13798700558169410289718) (lf 117653516083264))) (node (node (node (lf 10134560903) (lf 963880277192015888) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 1130531060959739942) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876131) (lf 8707908129171172032550) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 1220755) (lf 6715425583125804515368) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 1152998479547695112) (lf 1548349) (lf 1548349)) (node (lf 16175145129) (lf 8707800059272789360708) (lf 16175145129) (lf 16175145129)) (lf 3277145)) (node (node (lf 30239724199943) (lf 9371909855430677545006) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 1153055654153191432) (lf 57729259987013) (lf 57729259987013)) (lf 132507192107241) (lf 98966985670686)) (node (node (lf 97318390292645) (lf 1144031961552699468) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 1153012774138593302) (lf 62127843418185) (lf 62127843418185)) (lf 17249001705) (lf 1135017065582231619)))) (node (node (node (node (lf 1335429) (lf 4295213072) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 1130512367248523272) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283332) (lf 9002902903167637831702) (lf 16376283332) (lf 16376283332)) (lf 2072701)) (node (node (lf 109962438189188) (lf 1144006672784883742) (lf 109962438189188) (lf 109962438189188)) (node (lf 11437512784544503578646) (lf 16845832280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443580645) (lf 1062963873080770640) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 5972877333) (lf 7379508371979579588652) (lf 5972877333) (lf 5972877333)) (node (lf 8523341879) (lf 7305658325498614562824) (lf 8523341879) (lf 8523341879)) (node (lf 62129722466349) (lf 1098987168514900038) (lf 62129722466349) (lf 62129722466349)) (lf 3244399)) (node (node (lf 57727112241161) (lf 9298239976024551850036) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 828744804337893390) (lf 128106595147973) (lf 128106595147973)) (lf 16577896691) (lf 900814488306286627))) (node (node (node (lf 4630585349) (lf 1135001672419213328) (lf 4630585349) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 1130531059349127182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135254360244374) (lf 828753601907441700) (lf 135254360244374) (lf 135254360244374)) (lf 141304358953199)) (node (node (lf 1171471) (lf 100059853537310) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 138001997561926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449927719) (lf 107764488273988) (lf 7449927719) (lf 7449927719)) (lf 3359035)) (node (node (lf 303139) (lf 963864884029259820) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7305793433487435923464) (lf 680003) (lf 680003)) (node (lf 62129856929839) (lf 8707908152260916215888) (lf 62129856929839) (lf 62129856929839)) (lf 3187075)) (node (node (lf 128104984289445) (lf 1144014369366573110) (lf 128104984289445) (lf 128104984289445)) (node (lf 7181279307) (lf 792716007721582612) (lf 7181279307) (lf 7181279307)) (lf 16443662517) (lf 100066497396790))) (node (node (node (lf 1105927) (lf 900819985864507408) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 1130512369127571492) (lf 12282405043) (lf 12282405043)) (node (lf 6376054815) (lf 1107975676206186532) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 10035389073414974177288) (lf 1144024264971190302) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558540946620442) (lf 1130537662458789992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 13282160193960349040712) (lf 140753059119208) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162439)) (node (node (lf 95119098552453) (lf 963865983540789294) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 9076734907762302648328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911023) (lf 9076861061328427384936) (lf 16040911023) (lf 16040911023)) (lf 10939269136)) (node (node (lf 11611234443) (lf 1144031961552699456) (lf 11611234443) (lf 11611234443)) (node (lf 14027382927) (lf 1107966880113164308) (lf 14027382927) (lf 14027382927)) (lf 17114783975) (lf 138546787147840))) (node (node (node (lf 11208351879) (lf 117653516156944) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 1130538757541249062) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990891) (lf 108864000622662) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 1482901) (lf 7379517376979811090472) (lf 1482901) (lf 1482901)) (node (lf 4094074925) (lf 828743704423596040) (lf 4094074925) (lf 4094074925)) (node (lf 7449976939) (lf 1062957271447437380) (lf 7449976939) (lf 7449976939)) (lf 3490139)) (node (node (lf 88859811120682653817520134) (lf 8855256909476329340980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 7674521151578461880332) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363505) (lf 4496818206)) (node (node (lf 97318390243469) (lf 9372026971011221946454) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226405969936) (lf 96767090294806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17248985273) (lf 117653516156963)))) (node (node (node (node (lf 1335431) (lf 131948911771664) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852390) (lf 1130533257969762312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 8707800033984021921814) (lf 1761367) (lf 1761367)) (lf 14020088513050138345532)) (node (node (lf 11476787339) (lf 963864884028997662) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 138005085356148) (lf 105015777091751) (lf 105015777091751)) (node (lf 15906676933) (lf 127555160834136) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 1261056275651919880) (lf 7379517379178834346028) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292335) (lf 101166882029576) (lf 12819292335) (lf 12819292335)) (node (lf 132507057873069) (lf 1153049061244076102) (lf 132507057873069) (lf 132507057873069)) (lf 3408241)) (node (node (lf 97318121824421) (lf 963870381587300406) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 7674584203072756809742) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056519836713138) (lf 95668450885678))) (node (node (node (lf 2483200005) (lf 95662612267024) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 138001058529300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 778333) (lf 936849888569327652) (lf 778333) (lf 778333)) (lf 1153061709118619838)) (node (node (lf 25840603750411) (lf 1135007169977434142) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651826838) (lf 140754334302278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 108863999901766) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 1351843) (lf 9371909854331165917228) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 8707745983091911983112) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332567834670) (lf 1062977062656868440) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3416479)) (node (node (lf 128105521225897) (lf 9372026953419035902006) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162635) (lf 7674584206371291693076) (lf 59928820162635) (lf 59928820162635)) (lf 2007269) (lf 963870386754863158))) (node (node (node (lf 4764803079) (lf 1135007169977434128) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 1130537657895387172) (lf 16308953267) (lf 16308953267)) (node (lf 843877) (lf 140749300875302) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 3422740499) (lf 139646433067038) (lf 3422740499) (lf 3422740499)) (node (lf 2056381) (lf 140754334613612) (lf 2056381) (lf 2056381)) (node (lf 13282160193960348811304) (lf 140753864425588) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3293511)) (node (node (lf 125906229436549) (lf 900815588086579246) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512007) (lf 1107960283043397640) (lf 13490512007) (lf 13490512007)) (node (lf 62129856946281) (lf 9076897092324469669996) (lf 62129856946281) (lf 62129856946281)) (lf 5100822544)) (node (node (lf 15771984011) (lf 1144024264971223112) (lf 15771984011) (lf 15771984011)) (node (lf 16040681615) (lf 7305649325995941199894) (lf 16040681615) (lf 16040681615)) (lf 16577781943) (lf 109964249628744))) (node (node (node (lf 13356032135) (lf 1080981565829988368) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 138001998282822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929278100447367282850) (lf 130854233178222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 3691241495) (lf 1080956277062369320) (lf 3691241495) (lf 3691241495)) (node (lf 1548469) (lf 6124994647185017716744) (lf 1548469) (lf 1548469)) (node (lf 15906726091) (lf 9003056050843736145988) (lf 15906726091) (lf 15906726091)) (lf 3195235)) (node (node (lf 127005338443943) (lf 1080962874132135988) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 936845488912203788) (lf 48933703852101) (lf 48933703852101)) (lf 132507057856689) (lf 10939367454)) (node (node (lf 130304007577741) (lf 16845766683) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948553) (lf 891813891356016662) (lf 16174948553) (lf 16174948553)) (lf 140753999134904) (lf 139646433067075)))) (node (node (node (node (lf 1597579) (lf 92363272028176) (lf 1597579) (lf 1597579)) (node (lf 105015240155303) (lf 1130494775330652172) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426780905495) (lf 1044917583902081046) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345131196)) (node (node (lf 42334217707533) (lf 95662612267038) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669479) (lf 1130517868833275972) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369543845) (lf 1071984266475061352) (lf 15369543845) (lf 15369543845)) (lf 3457325)) (node (node (lf 1548437) (lf 963864884029161516) (lf 1548437) (lf 1548437)) (node (lf 175926223028284) (lf 96766150770696) (lf 175926223028284) (lf 175926223028284)) (node (lf 139104127590573) (lf 9076897071433748742214) (lf 139104127590573) (lf 139104127590573)) (lf 3195253)) (node (node (lf 101716705222823) (lf 900819986133090358) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035209) (lf 140749837549582) (lf 128107132035209) (lf 128107132035209)) (lf 1675407238955417700) (lf 1080959575597277230))) (node (node (node (lf 10000343173) (lf 819754091852234768) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849705) (lf 138000521674774) (lf 132503030849705) (lf 132503030849705)) (node (lf 1007711) (lf 7674737337554715590692) (lf 1007711) (lf 1007711)) (lf 17249067261)) (node (node (lf 11745222795) (lf 117653516058654) (lf 11745222795) (lf 11745222795)) (node (lf 12416639145) (lf 1130537660848177232) (lf 12416639145) (lf 12416639145)) (node (lf 16577847527) (lf 1044949475108126800) (lf 16577847527) (lf 16577847527)) (lf 3506497)) (node (node (lf 1351717) (lf 7379508373079091216430) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 891787498916200456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114734831) (lf 1108015258624950360) (lf 17114734831) (lf 17114734831)) (lf 3359103)) (node (node (lf 8560081976655523119240) (lf 1135017065582231616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 140749300727828) (lf 59928551661581) (lf 59928551661581)) (lf 16980549813) (lf 109964249595968))) (node (node (node (lf 2617434119) (lf 131948912050192) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 138001058676774) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892581) (lf 1153030367398641702) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 14161207443) (lf 1135039055815114782) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 140754334695542) (lf 1466539) (lf 1466539)) (node (lf 16175145189) (lf 9076689904751377694788) (lf 16175145189) (lf 16175145189)) (lf 3457357)) (node (node (lf 8412526040113556504708) (lf 963865983540887598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1153049057083326472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13577312605488510992464) (lf 138546787147792)) (node (node (lf 11068532865973856059428) (lf 9372026963314640552008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130855844003982) (lf 9076536757075279380502) (lf 130855844003982) (lf 130855844003982)) (lf 9372058511608756486326) (lf 1080973872671359048))) (node (node (node (lf 4899282953) (lf 1144046255204073488) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424645268) (lf 138004548419692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7047258181) (lf 107763951403076) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 118209782145171) (lf 9298059825442386935848) (lf 118209782145171) (lf 118209782145171)) (node (lf 2072765) (lf 7674521149379438624776) (lf 2072765) (lf 2072765)) (node (lf 9224444023324234301610) (lf 1153051260133146692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178857)) (node (node (lf 6715398561535624495238) (lf 7896107282434980642868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 936825694213242892) (lf 48933166948361) (lf 48933166948361)) (lf 132506789224625) (lf 131948912074782)) (node (node (lf 6936768500368374268044) (lf 1130480481410842632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 1107986673470193686) (lf 1728659) (lf 1728659)) (lf 2056315) (lf 1135024762163740739))))) (node (node (node (node (node (lf 1106053) (lf 92361661333520) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 138000521560072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161584277) (lf 1153029266813255702) (lf 14161584277) (lf 14161584277)) (lf 2089211)) (node (node (lf 900812293645844612) (lf 92364077334558) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65425170161703) (lf 138001864130628) (lf 65425170161703) (lf 65425170161703)) (node (lf 7852564517) (lf 140750777352262) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 963870385950048390) (lf 9372026945722454507560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 8707601867903835865096) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478765) (lf 1153035867104346182) (lf 68726792478765) (lf 68726792478765)) (lf 3359083)) (node (node (lf 1384489) (lf 1080962874132234292) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 9076861010750892507148) (lf 57730333745161) (lf 57730333745161)) (lf 1990771) (lf 900812295390167080))) (node (node (node (lf 872488965) (lf 94563100622864) (lf 872488965) (lf 872488965)) (node (lf 105015105872015) (lf 1130494775464869902) (lf 105015105872015) (lf 105015105872015)) (node (lf 135254360342726) (lf 1153049058022850582) (lf 135254360342726) (lf 135254360342726)) (lf 14093884496544902529086)) (node (node (lf 11610988683) (lf 98961147199518) (lf 11610988683) (lf 11610988683)) (node (lf 105015642742935) (lf 1130538759554515012) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047274535) (lf 140753461706862) (lf 7047274535) (lf 7047274535)) (lf 3408183)) (node (node (lf 10551960965571011592206) (lf 8855337969871575646252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 101164197281800) (lf 565315) (lf 565315)) (node (lf 1135039063399366828) (lf 1098992666073038928) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277175)) (node (node (lf 128104447402121) (lf 963870381587398710) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747592) (lf 1107963581578280974) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007283) (lf 1135006073083625524))) (node (node (node (lf 11074183301) (lf 1135006070465789968) (lf 11074183301) (lf 11074183301)) (node (lf 131953275027624) (lf 1130494776941264932) (lf 131953275027624) (lf 131953275027624)) (node (lf 16778936522) (lf 9002947946860493013028) (lf 16778936522) (lf 16778936522)) (lf 17249050865)) (node (node (lf 44531361898505) (lf 963880277192015902) (lf 44531361898505) (lf 44531361898505)) (node (lf 499755) (lf 17181925464) (lf 499755) (lf 499755)) (node (lf 15503777959) (lf 127555697705048) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 9371765740242601426990) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 936823495189987336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943791) (lf 140753863868504) (lf 16040943791) (lf 16040943791)) (lf 3539327)) (node (node (lf 7181017131) (lf 139646433067072) (lf 7181017131) (lf 7181017131)) (node (lf 14027415751) (lf 936830092259754004) (lf 14027415751) (lf 14027415751)) (lf 17114783987) (lf 131952334995520))) (node (node (node (lf 11208302727) (lf 1080973869248479248) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447589) (lf 1130533259983028262) (lf 103916265447589) (lf 103916265447589)) (node (lf 1925351) (lf 9076861025044543668262) (lf 1925351) (lf 1925351)) (lf 3195149)) (node (node (lf 12147925139) (lf 7379508369780556333096) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 5534662808028219293704) (lf 4362575925) (lf 4362575925)) (node (lf 15638012073) (lf 9002947964452679057476) (lf 15638012073) (lf 15638012073)) (lf 3359067)) (node (node (lf 88858040197222780681601030) (lf 9298239972726016966702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1153056753664835592) (lf 40136939708425) (lf 40136939708425)) (lf 141303419363561) (lf 100066497314846)) (node (node (lf 97318390292621) (lf 1135039055815114828) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388905489) (lf 101166882144278) (lf 44535388905489) (lf 44535388905489)) (lf 17249001657) (lf 1135017070347386952)))) (node (node (node (node (lf 1597573) (lf 109955994861584) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 1130517864806744072) (lf 61026049810447) (lf 61026049810447)) (node (lf 14094467220) (lf 1153030366324899862) (lf 14094467220) (lf 14094467220)) (lf 14020088513050675347548)) (node (node (lf 1138699) (lf 94562295316510) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 138004280049768) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638241477) (lf 1071971072335528016) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 5972877321) (lf 8855247897879028072492) (lf 5972877321) (lf 5972877321)) (node (lf 4228243487) (lf 7674593206973476683784) (lf 4228243487) (lf 4228243487)) (node (lf 68726792429645) (lf 1107994367903858758) (lf 68726792429645) (lf 68726792429645)) (lf 3285391)) (node (node (lf 57727112224777) (lf 9372026952319524274228) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 7231799294908138962958) (lf 110514274869385) (lf 110514274869385)) (lf 16443662547) (lf 900827139401121836))) (node (node (node (lf 1409392645) (lf 810743593928343568) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 140754333843470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 7674593222366639472676) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358887615)) (node (node (lf 17043571204107) (lf 900819985864507422) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653869361651925158) (lf 1130531063107223622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798663) (lf 1107993272821661764) (lf 7986798663) (lf 7986798663)) (lf 3391803)) (node (node (lf 319523) (lf 1135001672419475500) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7674728314962298044424) (lf 1614019) (lf 1614019)) (node (lf 69826572574823) (lf 9003056057440805912656) (lf 69826572574823) (lf 69826572574823)) (lf 3219847)) (node (node (lf 101716168319113) (lf 8855401025763917086774) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925323) (lf 828744804740546580) (lf 1925323) (lf 1925323)) (lf 16980549861) (lf 100060054945846))) (node (node (node (lf 1006706695) (lf 100060658843664) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 1130517866685792292) (lf 12148170899) (lf 12148170899)) (node (lf 8523603999) (lf 140748494929956) (lf 8523603999) (lf 8523603999)) (lf 3219847)) (node (node (lf 1225023080250851340) (lf 117653516156958) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564861) (lf 1130538761970434152) (lf 1564861) (lf 1564861)) (node (lf 13282160193960349040680) (lf 1108015263054217324) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211591)) (node (node (lf 125905692598437) (lf 1080959575597252654) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1153035862943596552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718383) (lf 1153055660595642472) (lf 17114718383) (lf 17114718383)) (lf 4496818192)) (node (node (lf 15772000427) (lf 1135039055815114816) (lf 15772000427) (lf 15772000427)) (node (lf 16040730767) (lf 140747421188116) (lf 16040730767) (lf 16040730767)) (lf 17114783959) (lf 139648916504640))) (node (node (node (lf 13355835527) (lf 131948912148496) (lf 13355835527) (lf 13355835527)) (node (lf 103915996881045) (lf 140754334040102) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925315) (lf 114361558761552) (lf 1925315) (lf 1925315)) (lf 3408145)) (node (node (lf 1237015) (lf 7896026211044618059816) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 7674512142180183867400) (lf 8389107765) (lf 8389107765)) (node (lf 7449960491) (lf 1098986069003272260) (lf 7449960491) (lf 7449960491)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 900818886352961588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 1153003977374351372) (lf 57730333745223) (lf 57730333745223)) (lf 132507191877809) (lf 109962102112286)) (node (node (lf 130304007577765) (lf 9372081014206750490710) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712329) (lf 1107982275423682582) (lf 1712329) (lf 1712329)) (lf 16443580601) (lf 117658683621452)))) (node (node (node (node (lf 1597575) (lf 138546786844688) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852366) (lf 1130534357481406472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 9002947939163911618582) (lf 65426915254343) (lf 65426915254343)) (lf 114852565098911132447113276)) (node (node (lf 13624270987) (lf 1080958476085461022) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 138005219573878) (lf 105015777091735) (lf 105015777091735)) (node (lf 15906676901) (lf 135251742343256) (lf 15906676901) (lf 15906676901)) (lf 3457321)) (node (node (lf 153937533632520) (lf 7896026213243641315372) (lf 153937533632520) (lf 153937533632520)) (node (lf 17114325175) (lf 882802293115224072) (lf 17114325175) (lf 17114325175)) (node (lf 139104127639725) (lf 9076861042636729712710) (lf 139104127639725) (lf 139104127639725)) (lf 3457393)) (node (node (lf 101716168335525) (lf 1080963973643763766) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 101166882078734) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 95662008434734))) (node (node (node (lf 4630683653) (lf 963865983540641808) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1130531059751780372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761931) (lf 1044936279626416164) (lf 761931) (lf 761931)) (lf 1153061709118554302)) (node (node (lf 25840603750407) (lf 1144014369366392862) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653868811560468630) (lf 138002668650576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 1107994372333289542) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 1368227) (lf 9298239971626505338924) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9076680864566774104072) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 1099005860212703320) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3473789)) (node (node (lf 128104984289417) (lf 109956263641152) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162629) (lf 101166882127892) (lf 59928820162629) (lf 59928820162629)) (lf 16443547829) (lf 1080963973643788342))) (node (node (node (lf 1543626759) (lf 109955995140112) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 1130538757407031332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942181) (lf 936849888703545382) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 10134659219) (lf 1080981565829988382) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1130537662861443182) (lf 1564851) (lf 1564851)) (node (lf 13282160193960214593576) (lf 7674737355146901635140) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3342663)) (node (node (lf 6641602578041397330052) (lf 8855337970971087274030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 140746615881736) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946257) (lf 1153056760375722092) (lf 62129856946257) (lf 62129856946257)) (lf 117653515821072)) (node (node (lf 8633859947400709554314) (lf 9298122893429356281928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040648847) (lf 7674584207470803320854) (lf 16040648847) (lf 16040648847)) (lf 16577650871) (lf 963880277192015907))) (node (node (node (lf 1122313) (lf 1135024762163740688) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 138002669371472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 17181376688) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 5838725143) (lf 1144006672785080360) (lf 5838725143) (lf 5838725143)) (node (lf 16980091061) (lf 792716006916276232) (lf 16980091061) (lf 16980091061)) (node (lf 15906726059) (lf 9076843027138708570180) (lf 15906726059) (lf 15906726059)) (lf 3228003)) (node (node (lf 100617059360903) (lf 1135006070465888308) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 96766419206156) (lf 57729796874309) (lf 57729796874309)) (lf 141303419347153) (lf 5100822558)) (node (node (lf 103915460010125) (lf 138004682096667) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 936849887629803542) (lf 1728595) (lf 1728595)) (lf 135256306679992) (lf 1080981565829988387)))) (node (node (node (node (lf 1335443) (lf 963862685005709328) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 138000521592844) (lf 97318524477583) (lf 97318524477583)) (node (lf 103366625961301253300994070) (lf 1098960780235833366) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1153060609606975676)) (node (node (lf 42334217674757) (lf 1144009971319816222) (lf 42334217674757) (lf 42334217674757)) (node (lf 135802102669463) (lf 138001863344196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 140753059053672) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 1548429) (lf 1080958476085624876) (lf 1548429) (lf 1548429)) (node (lf 175926223028284) (lf 140749300629512) (lf 175926223028284) (lf 175926223028284)) (node (lf 1135039063399416036) (lf 1153055658313941062) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277173)) (node (node (lf 97318121824393) (lf 7896107283534492270646) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044949476249747652) (lf 7674728318260832927758) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1675407238955417652) (lf 1135002771931029550))) (node (node (node (lf 11074084997) (lf 98960341893136) (lf 11074084997) (lf 11074084997)) (node (lf 132503030833321) (lf 138001058545686) (lf 132503030833321) (lf 132503030833321)) (node (lf 104576584825608356753915930) (lf 891802892078989348) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2105599)) (node (node (lf 11745222791) (lf 131948912050206) (lf 11745222791) (lf 11745222791)) (node (lf 12416622761) (lf 140754334384208) (lf 12416622761) (lf 12416622761)) (node (lf 16040911047) (lf 1062963873617641552) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 29140078370853) (lf 810743595539005486) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 8560181037701221892104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735727) (lf 140753326932056) (lf 140203907735727) (lf 140203907735727)) (lf 3383707)) (node (node (lf 8560118005452542083208) (lf 1144024264971190336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947140) (lf 101165002588180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543) (lf 10939367488))) (node (node (node (lf 4764917767) (lf 138546787123216) (lf 4764917767) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 1130512369261789222) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1925349) (lf 8560226090190170095654) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 945853788350218387) (lf 1144046255204073502) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056371) (lf 5534653800828964536328) (lf 2056371) (lf 2056371)) (node (lf 15638241481) (lf 1153030369411907652) (lf 15638241481) (lf 15638241481)) (lf 3490125)) (node (node (lf 1368103) (lf 1080959575597350958) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9003074032256896827400) (lf 1646665) (lf 1646665)) (lf 1657386792662171728) (lf 92369915805726)) (node (node (lf 11068532857727317475340) (lf 9372081006510169096264) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130855843971214) (lf 1153011674626949142) (lf 130855843971214) (lf 130855843971214)) (lf 17249001717) (lf 1080973869248479299))) (node (node (node (lf 79791760605864921497911300) (lf 1144052852273938448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 138004682637422) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 140750643134532) (lf 7047258149) (lf 7047258149)) (lf 3473695)) (node (node (lf 118209782145159) (lf 9371846801737359360040) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 675614716802023432) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 936857580050448454) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 8486322024707362447522) (lf 8855337974269622157364) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 8707800028486463782924) (lf 57729259970569) (lf 57729259970569)) (lf 141303419117745) (lf 138549404860446)) (node (node (lf 8707709976289488486564) (lf 1130481580922486792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309215443) (lf 140749837615126) (lf 16309215443) (lf 16309215443)) (lf 1024123) (lf 1144031964036055126))))))
set_option maxRecDepth 524288 in
private def p21888 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a8e621811116093a2e1948e8a9d430ebc28f4e9f83ea092274ec12f042205aa710c6ff064e11f47104e9b87a2111a723c47d1c8d3a66097816c869b0ca413f834d1c81374614d80711ba205f4260821f07bd0d3634a86b30699387e5b88e1f1d2f030c03f434d8dae0d320c2c071026e0aac0c24e958cca1acc36b8c451b9712946fe4729894e04bc0b686950d661c143948dca9c7f366c71f4e939bba134c61d8e9188f63a3e2058c469b3704dc6cd4e8d817a008a745c419069d366e14d8d9a9d1311ec7084e2b894a38aa14ec4c505393a1e27a84469b330c9c0168d9883b719940ed84d09baf076c3324c4b8a9e375a622cc45189630d2742c33100e610941ae4e8380920d1a386c7250e193a0601e80888e2314dc34a86b30e2139fe02080848d5b1cfc35682cc9cfb2f5c726ce4d160939ae7358e589cf7061c0454e79891613cc2b285229cef04dc6cd4e75807a0212739c5d7056539be0868e6e9ce306e40454e6f976a39b601e80829cd702e433586d09c9f1b0c39780611c9d39a601d80829ccf12cc0308e249ccb00ec0424e638882109a730c32f008a0d1a72fc21f1b9938ce19482891c3a390471986d49cbb10842234e5b864e0d0272cc4ab1bf9395e39786c31c4d389671286949cab171c23a42a385460aa41714e53871a13a237ac72f0dea116a728c1370305194e32986c89c9f1b3c6ff4e4d821e310a14ec29d0305392e20a827f020d39261938e47805a0d02625c5f1189539160e982e29c8700b47134e41825e12cc0b64dd58976375271fc10f17ad38f619484af082e0d3a71dc2211b9938e60d9808a83e304bc2a98247189608240b782890bce31220f3c1f103ce0b8a71bc111176938d607c834e9c431cbc7104e338dde1a4a718c6ef0d261c0c0b784cd0412154c1234e2f88f2134a716ce2909a538ae6fe8e299bce1bf2713c327090a0d02712c6b30dae37f21a5c3290695388e1fc842a9c431b0c1a0427d851209f270fc02b004e2dc270ec4af083a0d3a331c6ef0cc5386e0328088856b130c034835c85670acc16b82b484fb04bc13e4e19807e01a404446918d2219ae392866a9c2f002c00381009c2b001c081427d894e01740b6427984fa0b4413c4da386a2109a6cdc0751b3525de18c8da2922324444bb82f11215244617582e705d22442084c03b0106004405541058212004c0824527826a010c0ab45258a4e117c292469d8bfe112404e83c50a22078439b87190d39384e1ef83d9012e0302708c4a509a5383e24e815c8533101c223429385320a4c1714e0d862a0ab2705c0d7020534966928d210aaa348a0edc6b30e090516096803103b60512704c0ed04ed381e04980c0991f024c0554c8b991a323c2aa8c8a830b13140c2472b851a1d0c354c72b0d5138162018e0381ca10426dac0e51b6938061fd85948e3b1b3c397871c839b04e40e680229be701546f94dff896637f6194834c9bf70ca4030834e8d0f1a1c38fc70f0e3d37e609b84c108e937de379865e812b018c04a4df58de61bf26f9c329069a01fc366872d0cbd37c61c2836b141935b62ff8d6c9bdf11d43048591088d37b616686b50e7e1ab20a4c12d1b2e05226f5c2eb0c210cfe193833e9bd30ca41a44de78e5a1b326f2c12d028918462ff86109bc70194042460f8bfe183a6f0c5ff05de18426efc32708fa0ddc19f4ddd88fa0dec26940958396025406045bd8b7a187a6edc6070bb618d26ecc119061603d40944437860636fa1e2c2f10a2218521e0c3c1086e0f12327c4490a1235b2310c6050c3e18842c6849308e9023609a803f093609ac0d7815a81170234003808a8c9b0014327864c8cef1cac33b4dd7863218e26eac137053606940c14dd388fe05126e8c137033a0a6c0c14dcf880a111a6e6c137097606840c04dcb8b8a115c2694dc98206371e06e8dc587a6111a6e1c25505c537062dc85f69b7b36f40604dbf85d60c826dec019020536ee39686fc9b73035c08346398c0e18e26dac32f026a012c01147219b6a134a385c72d0e15194e32987209b6f0f1c21184469b6b1a1437f4db3893a012c1a34d7782020064060468b8afa35da342c72f0d09195e32b868a843b087410d82e29b33364c1a046e58e1e1b9233ccd990cf136be1e68dae9b6314a41194daf879608ca6d6c4c5030536ae09b81849b53035c0804da7839608e41194da581d603940114da38c0e153c31b4da1826e131c0c247098e4a1c226cfc6050c41367639786c29b37131c0c1469b8e6a1a6a6ccc73f0e61365e36486ef0d11365627383a89b271b0c39786fe8e7b1cf42af4d91839608ba39ec73d0e7e1c4a38bc313115d196632c87169b1f35843984d8d858a0a326c5c2b71b130b7411b4d87827204ec1714d858396080a6c1c3011af1360632c8671019d19ce6bd831c8cb7196c33946a38e6a1a8a6bfc333066a111a6b5cd6b0ac535f612681cb05e60b8a6bdc7330d6d35e6125828c9aef06d41234d758d061bce396868c8d7f0c7432ec65d0d7d192e32586f308b51a8638c86a09ae7085c389869f8e7e1a7a6b8c0d7004535be1fc84109adb157c30a8d6b8e2a1cce39a87329ad3046418283210256359e35a8d658e7e19e26b1c7450d031bc43404d618e7e1cf26afc2f303fd357619083258e7a1cfc35a4323864a0b0c1914d5b86020c8a6acc3af07b1) (ReplayFast.packedGroup 6 0x38b2620c4670a3d2f566208bd49c5b364c2664ddf80d2020a370c3b71bbd0fb637083ec9c1f08241214e018aa609226ffc56d048d04260fa81089bb701940414dd585f20482582cdfd0ab22c126e9cde717ad37262528dfd08fa38b2326c0371cb5027e04f864c9b7b039c06f473f80661cfa463cdbd118e03d44cf4dbd81f203dc4574dbb8082059e24783468177059c05d4db3836e022a626c04100d202125eec41d18992f665ec841717b936b612980de9b43067c03387269883106420d8c408dc31b8436244d7868e1264208445589ae115426a4d8b80d21c3a526ca4d088d35f618a8d8a9aef367472d4c459aca04a2621c3b107b930f623e84d0987712fc1ae41678d22059a39fc3b91bbd1cd624a83468e5f11041ed472784421c9626081808e33131c1ae470f89720d72383c32f1d05060e0ce81828c9f17fc327469d85e21a7237dc06b1aed1be60358dbc8def0dbc74446f180c238ca377c12d1ba50f162ff83c48b7b18142de412582320492095c1190255185e2ff8616828704b40a14147825a051a19dc32706750cf6193833c8253046409441278232049a0b7c12f02dd059e0978166869f0ca41a7416b825e05aa0b4c12f02d1189e30086268c53180431446138bfe184a30ac5ff0c2918ae300862a8dbf0dec6be46b18de21ac2359c6f10dbd195635986548cd31acc33446658d661992002c6ef00091b7638c86dc8db31c6436c46978e321a5a338c7190ce11abe39a86ae8ca31cd432846db8e6a1b6a278c73f09e11b9e39f86e68d4b1cfc35246ed8e1e1c9a370c7250dc1199e397866689e31c1c278445b8df6116a375c6f908b51ba637b845a887f1bac21f46e78dce10fa358c6ed087d1abe374843e859b1ac416646518d5e0b32002c6510009195632a8004986b016c72c4c3380c2390215ac331056930be09a8e0e890718247004145890605125ebc0611bfd1656304859483af04e40eb46338c0e18ca31ac6070c6918de3038636830304dc0c0417f826e05fa0aec13502b9056e09a815a82b304d40ac417d826e05f227ec60b09f9187e302861e8c3b181430e461b8c0a186a1aec33106b9095e09d825682af04d40ab46238c0a188a1a3c32f068d0aae03882aa976b130c7424b9580e23752527c06d1cbd1cb618b8dda8d9301d46d0429f865e36ca044c29f17ae01940448083188a36ec364829f09921cb2044c6c9187a02240308c2f1d260a7a1a4c4a5065238b41a446d587f2109a364c29f17ae1b2471f8c348d9330bc6218c33030e0a7c6dd838f18760d7c5eb8065149e0d4471b86d5176a1b2402c8dc917291b26622847d094e04bc6be8e310d91310e622829f1b760e3c61d8c4306be30bc2538bd71b5a2ed406b829f17ae01941a881029b7736ec61a4e4d86f636b271fc1a31b3516362c685dc82db129c0978c4702d91b5614f8bd700ca00f436a4e37853e0e3c61d8c4306be0d4462284a704fe0a7c5eb8065020e002c06b8bb50daa36b25ebcbd71869081e0338137033e087c0c0420184020b4c1034bd798860a7c71b81a300ce39bc5eb4e3797ae30bc61a8c43021a2ed414f805d011201a401e8e29186538d62aa84cc9c3b0dec1a04dbb986638e414f4d7d806e0d02624c4f30a3d2dc60338e3681130a7c62284c9186602245eb8065186a06cc04580830e5b01041cf46d5830e020a0f8c4a51c9a36ec7084089988a30f4621836f094a0ca414f84c908320434396834f176a061c36a86ef01161c0c1cf80891d221332044cc430e5a061c6198c45187a1294194836f08320d3c36a86ef0d2630d40f880888e5b311461e8c4306de0224086868d176a11ec23e8e8e8d9b1254730468d825e12941948e110dfa1cb434686cd1c6a05b2361c3151af902266228c3d053e30bc03386c306be0d9461d80411d260222361cc2f0d860a7c5da803d00ce38fa361c29f185e019c6228c3503463124367872f0d8639a45b8802f068230ec6e8c0410105312614f8e7d1892068c0338c45187a1294194834f1c3a10545eb829b1ba13a4e0cf8c329cfb019c0d1829c8d2b1acc34a4e4d825e0ca434686cd02da392c1a74e47851e0b8a71fcc331c6f067c0414e298366020a712c063010938866fa84d09ab313cc6ac4e1f894a38926e8c29f020e002c0414dad806e38846ee4c479bea134a155c137055636b2582ce2909a11c16220842e853f0a7c0c38b05188a30d40c68c2f0e0a38fc6214705988a2c1414f818d185e30d43828bb51886043c5eb829b00e236a2382cb05188a0a7c0c68c2f026e30d40c38c330e0a37445eb4729853604120c1c13703060604147821c8e0b042c582429d826e0a7214fcb05188a0a7c1c38c42853f2c146238c2f00a631146238c2f0e0a0a7c20a8ea3176a39345eb842500e631243948db984fe36a2623c705186a310c6198b05033a38fa1a0c32708fa0d02382c29f082a310c5828c45187a0ca42528055069e1b3c36a872f0dde1b0c3818e89188e04445da8c450816391c61d429f988630cc5828c45186a39f414f8c49094638dc74a80731c3e36e4617827f025e014c0b686950d661c147494e959c6e311414f8c490946310c5828c3d00aa38f436a86ef0e0637747448e8f9d1e30ea71bcb051c6e310a70fc19d1b350a7e73e8c35160a0a7c7518bb51b720134039806b187a2e5474a811b1c3d)) (q (ReplayFast.packedGroup 6 0x90a1a0c027009e3a5a026c04d0cbe379c7588e951a9a354c75584d50ab234cc6fe8341175630d468b44d5809a198c3818eb11aa63a546a684a1014213526fec04d0cbe379c74a8d4d1aa615646fe8d329d57013433187031d623a546a680a11aa600bc5b080551a2e11542ac83411a6501362938c29005e2d84755804d1d73014c6338d3d005e2d840888bd3199e0a6c6d44eab9d6200bc5b08e83170e009c050807f01923aac6994341868233ec75bc38b053d0d063308d9d1d6200bc5b08e83170e009c74a83411a993ad60d4826b02b53ace6f38dfd9d62354c74a8d4d09420f346fe8d1683b7009c25080c90ab2076c03f4eb19d2a35340178b61070e34f2757c6630e06134a756c2111cb10f4e1e982989d0700bc5b0811b1d052c162508b049d5711446ab4ea9891e0e5c730443f8dba10fa046c19b01193a9e0d884911d4b09a40ad4ea389120cfa74ace5f199d3a4e2be839709d1293e2428a4e88bf117c68b4e919ba6197a0c1c075030539ae2478cfa9bef12b402980c7042201fc0becdf702d502866a9817d014138b62be82488e4333ec0178b6106fa34f20bec17d1a9a00bc5b08e2d18ce0624629804703d72f4c01781eb16c1117e1e68baa8173024410880b882fb001c0c3802f16c206340c78c67199e328c629804b008e010c67d8bd3170e0dfc22f8d1700aa1c84614829b02fa082410f8bab0122030c735445f805e2d84667818d18ce061c6cd81f7821630a2050cd5303ee2e1c050802f00fa2d82050c02f16c202846a68e8518a606246338ccf172a117c6144e85830e12440ad8ccf005e2d841348e8397a607ae0888d3c82af00bc5b0810b199e09a45e940a1805e2d8403c8027030e2b4c0c6818f18ce333c6518c5303d601d4038806d1a2e30a45d5810b012230d45e986cf04d2199c0ab81d9014107ae0f5818308ba056c0ac826303ca0874171829502f907ae0f5826702ad39ee1c683469cbf17c46ab4e4d898e06020fbc02f16c207dc629818f031235346338e2d999e2e5470ecc290a4f00bc5b0845f821e34f20fbc187005e2d8466781f718ce06346518d4d03da1b420fbc18715a6328c0ebc1f703da0564293845d08be098c0c1821d002205fc0eb829505c537fe0858bd283ef099c0fb4dd1867e364c2684dcd9ba6319a5b8c49b02b51b4e126831505611b4624881588cd70fe422343ed8d96195c0a3402f805e328a0fbc1f702ad081e2448de51b2e396a046c4bb0922016e728818102b61b0c0ac4037893a056a017cdd1006e319c6d08d5300ce081c5d5808d1a2e016c61a86cf0da2367433583ed170e02440178d33018a02e41048dcd1a9a1cfc67d804116e100be69e803718ce019c0cf8dff19f61b4c5e983ed170e00bc1038bab1b42354c0468d17186a1b3c6ce8e1d1cb6353423b84bb073a38062be84e89bff01041cc808687db081c5d5803718ce36846a9808d1a2e30d43678d9d033e019c3698bd30076021c1f6839d0732353469e86df19f50fb601b8c67040e368404683de867b12740ac408d806e319c6d08d53033e019c3698bd3011a2e1c01d8087071e0e541c98cfb1a7a353469984a10ab238b2046c03718ce067c04683930115023601b8c671b42354c0cf86d317a6081c5d58d33018a022c1c7839519f634f46a686df077215641f640379d0637443698bd3011a35346ff80651d2233ec01b8e4d073a0e546998d1717ae1b3c6ce8e5b067a11dc24483b918a62e1c01f81ed02b137fe61486d317a61c860868d3c811b3a0c69e86d317a602340c58c53007e376c0868c28811b333c1038bab0da62f4c6e88e830e42314c25384c900b202346aa847b09a61bf4379816b041208446a98dff0be51c862538059006a11fc39086ef03b2380437e86f302d608241204e019c021342390c4a70e41393671c8cce9ba30d7c69e8dd11a9a0dbc1bd8d1719f601a40208e83010d37461af8db28da734f401e820717561b4c614806501ae374468b805b010a020c1af8187036e067c0d58d4d18ce314c23f81f09ba301945b88ddb010a319c0db835f071e3742369c03d16e2319c3698d1700d202141af838f072a37461c98e5f1a991b4e01e8b7118ce10642598ccf0366022c1af8e410da61b94045835f0865081e0318e4d030e081c6e88cfa840f018c6678e29040e319c73d835f1c9a009401f8c530912062c7498d4c949f393c72d4207999e39ec1af8e4d030e018c5278207043e353424f84c702fa3a1468b829b170e30a402f8dfd0d9e3674123873f07e234ca747c03f010539ee73d8e4d9c9a3a0e0d98cce9c9b018c7478bd31c9a35345278c671d2233ec01b8e83007e314c244808b06be3a4e1ca8e5b1c9e345a741c063010e0d7c7414e9180820e6c0434e8b808238a2726ce8b1a7a3a3c5e98e4d19f6018c6e84e8f80c639b2745c49f094e081c6334e8380c6020c04281b7033e35346338e85094e2e1c74186ff0dfa36746e9873f1a2e0e4c6994e8580c600ec7148cce9d0706ac629847f09a5397e6998cfb1cbe328c23e84a709a61bfc6ce873f170e39a40d58c531cdf00e472d4e5f8316328c6298ccf007e38a272cc4a7031a05aa5eec229098236aa392c2290e492f665ec841917b9100e2ee84030b26037a720c05f1d151c062e286ed0e0138de12a84829c67074c23a4e3188820f72716c6df08fa) (q (ReplayFast.packedGroup 6 0x1c46388816a9caf0c1418f4e53871e0e340de4e4f9cae1982093c0f7024d16f617b85bc80b7131c03a805a9c971254249840c9c77190c5e94e1d86020a2c18f86a90d7116ee30584f9088d16ae2d585bb08e937fe03c80d283c7110421541df83c60b1c0ef47058e0a0f826fecce316920d9c6804df38c8a37362d88db08d6317fc3584db185fa187a5eec2e917b930c65838c51031a30c26c5c35b07c108d62a78231846a0b641184d7b8b9e312a6b8c17105653556320853f8a7e3552358c6b10c29355e31f8d55863218da6a9c31d1a9b0c943144d3d898a05fa699c40101bd345e73b83de99f714c4667c313089e18aa651c3b10131319e24b815898a7112430a404d8b260132614c0ad1b612f862e8863497bb07140f04bd385fa367a1e2c44907892eae32285bc8a2b146428a8474970f0c1c3144b618a62193a39cc5310c551ac63588738961b19cc3094afb8b7e03bc1594af5863a2b4e6bd8614949f0bec322861e8e7b099c1df47258d5219f2390c1fd092e056a359cd6b0c1d1a360a582748d070fe4214466780da008a32fc531087d15ae284860e8ad30fa432744d580e636a221fc73d0c550d3618986291ac604aa166c2dd03fd0ac61fc840c8543170c3144297887e0efa133c6b30e71098e0248734848303bc2df82b0845705c411641f78ce219fa0f8c3151c8e08da028c05103e2018402f8af483e30144586805d15f50146028805300aa2f820f3c3951b15055e2478e5281b3123c38340a380d635c200cc019194500be259816a803300bc00c81b5199d013606c8256805f00bc0268c52814301b45ee404d994600640d48cce805f353423f81571a2e0134050806b185201b4633802f16c20dcc02a80a30d1901360178b611a9a055c68b8373094a00ac05180a1009a0f3c6f98d3301922e1c6518093044a03020abc0a107ae0132014c4a700a639640148e988033028402683d7003100a61258309042e1a841664019805e2d8400c8c530056013405080a302ae00a43418de503b2328c1128240805300a468b4157809a028400c8c5308fe353465182250ad6091a014c1f1014201340178b6107ae345c1b98d4d009a12d40178b6106da355c0f34019814201340178b6100320d7c1eb8d1706e60db46a68d33096a1244010c56909d1006602680a100320f5c68b401989aa013405081eb18ce00bc5b08ad302ae353424882a117a600a46678019004230a40fb826304d6099c6aa822b02b20d347138cfb065e0734171829702010d360178b610966014c05186c10de6379c6198e4b069d08ae0178b610052012c5278cfa83ef333c0178b6105422f4c01481571a9a124402680a103d6319c0ad804b19f617bc5278d54804300bc5b082a11bfd0066667802f16c20a845e981571a9a124402684b50142135409a8ad30016056c131826b04ce07dc010801901ba165423a84fb05c608ac06042a182ae35340238ea7199d07c602680a103d637320abc04d014207ac63384b3005e2d8402980a303e2055c61482a1186605ac13f82090df50a8602680a103d6399c63341f18cbe30a40f88bd31852013405081eb18ce12cc0178b6100a6028c150815b069a385a150c02f16c200a472782a083e313540178b61009a02840f58c6700a6028c02380d702b611dc0f8465f805e2d8402680a103d6319c02980a302162f4c023865e89ab00bc5b0804d014207ac63380530146001c037806b1a2e30a426a8d4d06e6055c32fc15b08ee1a3226ac0a100d630a4003849102ae056a051c0a1009a061c0f580a318cd07ae0368724814700bc5b0818d199e397c6a640a1805e2d840508c6703d6028c0c48dfd008e314a051c721005e2d845d5804f09aa33ec0168d3d00fe197c6f386610cce07ac0508c6702362e1c04880a3077234cc02683cb1aa534f60178b611756030c69e472189aa1c8234cc6ad0d3207826fec1eb0142319c0178b61031206346298ccf1d4e353226ac4d51a7b3a0c5c344d583d602846338bab005e2d846fe8d4d031a129c2058d5508f634f41c384d49bfb2eac0178b610186009c0f580490142319c69e8dfd1a2e12cc1b88df303123a146294dfd891e07ac0248e7a9b571ad41904d578ad234ca6a9cbd71a2d149e0238ea688bf1224737434b8336056a02dc49d0096016a150c477093a396c67d4271808e126c138815a8143028465141d78cc61c0c22a40a18142013411084c1030e06040388e1c814301342608bab0142353471d81a10ad601d40388d171852079c0eb865f1bce345c0178b611756013c1a584191a79079e0178b6106be0d9c73584e8814301345d5802f16c202840eb838506e634cc1e58d1683af013411084c1005e2d840278ad306822e1c0eb8c53005601fc0638d330ade149c61480711b560a9c15081e70489075e56981950086075c66740a1805e2d845d5804f199e00bc5b0865f1bce013411084c1033a060403a8d1706e6372a026c04d1bfa355a026cd5301423a546a68eb1009a314c74b847f094213442ac8d33005e2d84027805508bd3a5e2938c291d623a0c5c380a1005e2d84381866306822eac0358eb9005e2d840508e83170e3ac4381866306822eac37e8d531d2a35340268c5308fe076c7598d329bfb00bc5b08d5301423a546a68e83170e3ac40268c5308fe076c2288d3289ab3abc1a04243843e) (ReplayFast.packedGroup 6 0x10042234241889e0c4c6b28d6104812f8618b8be084ef09cc24d82768c2f112428486169eab19f433b81129ea70c1c1904f5180d60402073c0e704ed3d3e03180829e9b110c2074f4b97ae32e22d5c1cb047207fa2a1c5430b553d26031806704593d1e26085508b5715242d54f098b7e03bc7844f458a52333a7a1c53119a53d061a983de9de70ffc2e485a91de53c1e189844f1e0e333a2b5c4490ad53cd61b28b3a97330c4c79a43c387d20f0a5b4c10d15e52ba65748b6901922e62570cae915c2031458d4f1580ca0402589c35107b1060678a8b1280db131403681809e0b3c145bc4f3f8012030279ec44d06260a8407d8f069e630c3c7984f3b84ca0b8a79ccb2b17fe043c6654f37839e3bc279ac1cb045a364405685291ac7358c758415382a6097a799c35f09a53cc62988eeb1ac7358c6674f2f8b7e14a43134f2d80f22caa795c079163d3ca622587389e4f2f040888cca9e4b385c6ed4f23815207f2790c0f505193be615c82f30296093477c4f1f889e376278ec4490776185278dc72f08513c56584818b16b93c061268f010d86182478a46878d0e168278cc2eb0c2518e62ed86389e2f1ad41914f15849a1b0c18a860b1dc53c4e163831a9e2312f42ee4f0581862caa0a8c5b702a209e25eecbdd05d21a6c78241d383a63bc2787c3af0a8613f2786c35107413c2e1a883de8b9b0b5c16e85cc9e132e44783cd63025109065c8824102513c1635b83209853333c6148eb09e07182c0e782e29e030bcc0a985b704e9084e08c8d650d3e084c3564eeb889e3baa32dc65b01a1397e1288e5e9b03360433f4eff9ace04a277ecef706353bee187812a9d1b02fc7464ef981da09ca071c0e301d2008a77bcd670249382617a8e089deb139c2fb4ef384a21652778c3af09f90a0612780228427084c14081248cb7196c35e4eef808a0ea2719cd871c660b8a368c0430da13bb60368e5084f703b413d4eeb816604aa74ac3331d2916462c884749dd30bd407681208a97152c23a4673860219ca35fc2eb078a1a7439d82c90d7d3b9e07d844d025135ae28483e91ad6314e2848c5297430bd45d04ee581da09e2771c4751db605e41574ee184ca081276fc3f90c613b7610082050396091a76dc5cb0baa11d26ffc09d1bfd14ee1a8842c8a7314e429d84748cbf0c4432f40bb80b202ea768c3651da13b2e1b58eca9d5f129c7574183898e060a582c36b160937261b28dc8974316e45d0473986221ce271ac4a11c693b4e23d8e6a9d9b121c7664127889a049a346c2f30d193a4e2478e929d5b01ac081460380a63ab2103c039040d13c630184f09723113c5c842a1861a0a82043c069010d3a8e01c8ea2805f018401741578972055a721c37d1c853a0e0328e0a869712441a5433d80960cf26ddc39b1b751c6603a8718985f012c6174de9862635946b0844f172204a42df80ef0855300614f86cd03f92e960758120974309340768e82973f1cec32e843697230c4c3144b8f82e23832150c44b05411c5e174831a8ccf32240878bea8c6303b4317c5b90821173612780928abb04ac0fb80d08a7b113407b8128895f363418d42cd861a1c5a115c3150455024e11782330126199a12fc2f3059a09d210cc5490b9a18ca09ec63f04320c644a488b910ae02cc18b899105fe0b6416780f5024a19ec33f86a30ce2367c4de89491172215c059845307c626dc06780d10136027403c8121123223c40708205027a052c4b7824b05de097a1eac0f502490f261f9845284330f2410c863f0b9e18ca1e4c219136e215c1e483d507d226ec320845287ab08641e488b905fe0c644a48857016626e4226812b0cfe19c418b899101f60b3c08289b701a2033c5f5802700f2026c04e81211232098c0f78c01040e02221e4c8b905fe0c644a48857016626e4226812b0cfa1aa433f8671062e264407d82cf07c6033c04d812108a218cc2df828d01da092c4b74219936e13fc18c89491172215c059831713220bfc16786070a5218bc29e863113760fa41e489b9089a03ec095867f0ce21a8432c80cf01a208642ae809b1da60484082826308a60f3c1e58b8f1da22e421e4c857136e26ec1f48949117202cc20a83f9088e0f241e883d5174210bc5cc8ba5095e37a4122824703de385c36781d9030e022439a86851b2e2e7a76bced707b93b6631f84529daf381c03783d89cab173472a4ed586020c6a769c94902c22642737c4931cdd3b4623e8d991c2139660298e58810f0e4c043445f9b3a117a71ac4791c693b3e1ca8dba9d9b09740a34ecb80c22c126bbc0391aed3886710816a988f311c0b5448983b21bba19fc489067d0fb6244803907d93b2603183da867f00e419f43ed9c4e09741f64d97807212246f2433f867e365c6f24ec787ae08b2762c47d067d3b0e1c587349d7f010c75f4c67808e319a760c04b18cd3afe24b81fb02b1319e0f78c669d7b0d7c72d4eb589363ad275dc4910afa06b42744eb99aea3792043c03b010d3ace0c4807e84d33ad40ad826908213ac6227812a9d5f11e40c684d09d57359c18f4e4d80ea39320edc38508fe063c0ed4ea7891613a274bc49500820e641a34e9586620f62742c1fd0a490d36227834c9d070aec13b4e7b80aa0d3a737c4f31bf139ae25184d2899f1554267414982920cfa733c041007a103a72fc5a904ed)))) (q (q (ReplayFast.packedGroup 6 0x17942f085e90922123c0438149028204fc04384e1091e122c26f84770bd217842f28cd51962334463b8e5b0d8a1b1c384871f0b3a116428983b7198a38b42c9886901163cb20a4c47719aa32c461c803908ae194c72d4087810e123c245849108ee17a42f281490bca17842f484df0922122c24780871a9a0bac23b85bf067e058c6588cd519a230e418383270b321424280812d063a3a8c35a86c11ac2192c2978626867f32c46688c390a12142c19f41638ba2021c2f284b70bc217a426f84910916123c270847718ee32c466a8cd118720c9c2cc85090a0204b475186c11bce192c3ec8c5b02c61f5c20a86e48fb33bb473b8d3d173a32e41108c3519a51f5e0c484b31656079c65c45d1810e17942f484df091617443eb8cd10a1227523ebc5bf0bca17842f4847709be1244245848f010e261c6a685d70ba225f417583071b061f5c3ec831d196233546688c390d6a166428485011ac23a8c31386c10a5e192a6c1c5e50bd2137c24580871a9a16fc26e497d930613744be4d4d99a214244db498784b211dc0a4ccb119a230e4284850b00720522372c6e50bae17444ec46e5933e173c4d244dd860e112c6a68f528867019c7404087810e17842f484911dc9021e24784dd09be10cc4bf85e50bd2122c2708ccb19620dd41b1837d19a2021c4c344338bca17842f484df09221374245848f09c22f4c7f28fe711f626ec66a8ccb05de16fc6588c390282389c36386e50866360c4d085d113ba3fa6183844b1aa5360e18082ef063a1ad435280f91b053f9e24785e50bd2137c24884e11fd2332c658836306fa3f9a7f4c5e50bc217a466a4fe7965630e465c825d00d23a045e04087877a2cac6628cb9010e2de27f2c4e1091e137426f85e90bc2276c482807d1fca022c5934fe588620ac44f54fe3888210327f0c4e109be022a7efc7190bae39da7eec37d1961392e725851f0c163a1a395c24b0e553db67b683228b9b09442a685cc95a70bac2858ad30e2d164e17d85929d9b00d47664547817a3d820e9c54703a53d7e01580888053063401440939ebe024a358c2eb0d613f6e1a2883100453f66186894282a712340a94fd78bae109a7eac8f711d63cf44414947860e0c0c18089469fa72cc41bb8b50904b0c1429e4809878a20922d6c5ad10113bee0598efa9fa311141ee4fcf80e60d727e6c4c708e93f2e155842698bf063c0c48c5e83ab075427e4fbf9f7a2cc47df8b509f9311042084fc79cc60f827e2c44507b120c61fe8830890709442414fc386fe33827decfbd19d60d9c6844fc1968e30440858bc69f7f0d9459e4fbd86e60dfc66c4f5385d63d4a7ddca07021e28f27dcc135026e06fa6dec347001a11d262cc5a30f8520c61278dbc8b5b20c42d18836890716b42414c37891e1032004c009000e0302073c5ad01cd30b667f8d2106e62d1a585ce6307b12c0e61b8b030316063c5854b03960606346164c37986e31640c48b289e2f359478b4fb7884237127dac3f90cd60f1c2144d879aca3762140c2f51b0e0a041714b0d85d62c327d9c44107c12ee65f68b1d02162ee258acc71162a04445db465b8cb60c8a7d8c07b15fd082e18781190415167e2d3859e9f5f0f7422383fb0a99082e6b286a50d5a0494105828a9f5b0fe46f44d8f9b1e185279fc30b1e413c8e0318f3f0109054615f81509e0b1bf437b414d829a3c8a5decbf1177a043464c461d9e0a2e722c8cd7f0b22111a2d7c13b003e005408182b68b2714742d7861c84af164c12b40fb861603ea7d5cd5d05412e9617c80a917493ea617d8f7e9f4f062c5a44fa581661572775c3111dd5090618a82409eab0c3422780f51eaa04a262ac21118a93e8e17382609f4312b425886269f3f0b9c1904f9d85d618527cdc5c907fe109a6f7c4c31bdd3c8633e86a91e413e660e282ed0ca13c861258f20971f0af45c74f9781520482784c73318a5096e18a81710626113c5c78f09055d077634d865104b6077221cc4390c293e5617d85a50c3d3e4e15e82ae9f23037422341bb829e06ea7c7c1fd09e6125c28f401b803600540604f8d9eee111a7b2c3131ec92e6611c8171062a2e627c5c23902e20c546c84f63860e3d8a1c9c393010938761258e1c8b1b17e42c685fa985335946b08c289f130d441d34f8785de314a7c2c5990de91cae07c872a9edb3db435a4f839aca35847588ccf015a14a411b4639862e18e27c0c4b908e93dfe2d8861e9efb0c846b385a29ef705c46be4f7989ce07027bbc3fd07f6095a395c30d0b861cac1504f75839636140ff80431ee712440ad4f7184aa169c2414f6f8bea12342fc4f6d9aca3ac2120cd651ac2090416e8c289dcf16d42fd472587f21c92614c31318511c962df842a8b470c2c7734037809600da07dc0fb089a0a3439281288027002c00980828b3f16d423a454b866a0cbc20644578b46115c2cf45458a8a152a7b5c4f507c13da6227831302513ac61898eb09ecf0f0413383c49ecb0c7c6b38f1e9a2f0d4478d41f783ee04920aacd17046103a6074815504f13d8e6ae862a9ec307446514f5f827204dc1174f5d875e19aa722c4970a4116de12685b70b523b8a5bac60b1c8915362a3854d08e90a16186844f17220a140944ae98982394222fc45f0dfd2b865708ae90186031c5ba45b38b663d6e31d8db09eb339b473481209eaf) (q (ReplayFast.packedGroup 6 0x61c7688a86805b06b40d4802d14b5116637f8d9d093d0cfe5078381142100b60d781ad0352281c365847d005a0dcc0298e1e805b11f437986fd0d26198c3478d9d0d96129c0d681a9030e180c01686e108ae1bdc22c402d8c061bec19f802c8c07180c37d8a7314f2390c54046fb8bda127c554460387c61bec37086028df7129c799829e8def11ec540445994ee0e1422c84d0805b00b41c2837f153900b653984a709a2014c0168ec500fe0fa453b447d8d9606b40d4847d070e29e2301c47b157a3adc559447d830e06b40d486cb0c06129c539847d09a611f46cc46038d9606b40d481870c16111409a832f093a180c37b8def15063b4c54085ed15091bde3018a751d122a04370c40b1466044453c460388ae014c37e8de70c0629fc25f8dcb14e9180e3018a290dfa379c24e832f094e014c74c827f1cb208243058445026a1bec51e827d01f22a0c73d8def14e91b2e0d681b1035229ea05cc053018602e2362c451156d1b06305860906623e022cec37300aa38aa24fc47d06fe39220f7ca63022228c20d6c6c5035e061c16d82df026a282452e8053035a2a1c22b86c115121b2c25c84bf055e07045478a930dc2115c25f8a9309722a3c24f80530b3a115c25c8a8f03de0e1475b8a8a8d8306b454384570d82136c54746c1835a2a1c22b81af14122974029818709920dcc0e086c11c5607ba372c027019201fa0f7ceaf152207bc2bc8a988da30dcc0298e2a8d83127c2a981ef152238ac71741ad94ba1b0454481ad151e06bc5048053030e37220d6c1ad14e11b063058609026a0cc43608a8f09223e02360ca5d026a1b140d78a0900a61b2c54b84b105be0b6c1578331030e13241bf81c10d8212fc54986d1187a1b862a9855503de2a42368c0530b3b1bf4379816b0c0608242ce46c188fa12c40d78a09005a0c9c029812f030e182c3048607026a11d424b849b15222a5436085890dfe1bf437a8d9d0de613b4370816b15262a2c104856f0aa11b2e19881870c1611143048607176a10942618def06be177423b84e104fe05b454746c5835e28243628a3e8d8f1bdc54646c5821e2a32360c47d06fe134a0f7c60b0c0a07ba334c36f142107be0f78e44899f0df4560447988f2133a332c3871559195e56083731421194e52e8a3f15121bc454b464d8b862a5a325c64b14222ab41b38a9e8c97192c50583711535192e1b1837d141917862f08a9f06ee2ada30eca8d06de2a222f0c37b07022a722e8c5d106d60ddc54d45d195560d9454e459d8df628aa2c3ca8900c229720d7c1af035629c2280ca7f0ab229da22cc55914ea12fc53f44578c16182409a832f093a11d21a0c4a5094e297a19fc47d08f62a9219ec4991add0cee19d887b0a2221ba19dc50d0a1621c218dc4a709a50bde2538e2085b31c64103c3c70cd5079618282e704960c6c10586b482c70bdc5d5410980ca3a02060c03d1bc5023e0a485e9096e17946658109011e03045958ecf19720da4662816318ed03061af837119722ed4103408f8bca17a4084808f16560e6c04581b718ed023e2f285e91996081c08485e90bca023c65c838d176902962eb8100811f17942f480a518b6023c6e9871a814b17a42f282ab034231da047c1090bd217842f28cd51996052425b8e91011e1b5c5eb408f80aa19a40478b9d18ee030466280c7014a2de41328c39035a0792132c02b1d6505660f6833c814b031c01383410122061c0c48c39067a3b040ec8cd107760292060cea91d262de40c38340811f01ac3348695065e05640c3818918ee30e47498135067a012c7608cc503b207b40ad8cd116f2096424083bb0192009c2d080a50b0e023c23a81d3018105660888c331b722f02084c5e90bca31dc2f285e9199604245958159040f043c5ff41e583da1b420acc5e50bd20cec6628cb11996178466a81091656390c36586650d82379c016833f029212dc22b83a109c6139c19880730556316c029820719a60f5c5ce80c700fe06240888c39178204d402380d702b2008c0f681e51945081e0298cb11996335472186c70e3e1b0437984850a5212b41038c39026a116412c85a10b0e11d40888bc118ce011c13782651de2056416c8f0288b33dcc023841288af2ed465c84590342115a19dc5e50bd232c466585e119aa04245958e430d96195c33286c11bce00b419f8149096e15f419d84e91d76061c0d08c391d9a316c5e0805300fe043c5ff811b176a035c30e8cb91d5a1054289433b8bca17a46588ccb0bc233540848b2b1c861b046f3833f0722139c65c833b0a26316c08782ab17fd0cee5958e430d82379c28042078312081c0b581d91c1d042619f85e50bc217a46658cb119aa052425b8c77021233140b1c39d02c504260db8485021210540f38cb908322ffc1558c5b0b3a1b3c6ce833b1c4e19341db8039178233446338c388b3b079c7a54109836e12142ce8cb902120cec3608de70a26316c155806717fe39b40868bc082130edc1dc8cd102122de22cec3951b65144e2598dfa8a0310645ff84598556115e5eb8c5a867f17a42f28cb11996052425b835f06fa0dd45958cc518ee058e0db8e00810f17942f48ccb010e123c2f485e51fba2caa0a4c087091e17a42f28fe11962332c1be8b2a827f2f4c4de4087810e138424584df0bca04fc5e988fc827f17942f484911872) (ReplayFast.packedGroup 6 0x6e40208e1a87db291456e82db05be0dc44378a1b14de0adc0dc828911dd017e22f8ad1011e2ad454c805f010f17a456e8417158d017e22f8ad1011e2ad454c8479010e2b64255805f0dae1a541f68a6f00c205ac54281b50412111430386570afa0f621f6c443172a10a202fc513069e29bc02f8b951489021e007847908be2b440478ab5153200b452c860b0c12110c25a87110f0e17bc23a8adb08ee123c55483ed147235dc367851314de2e542198087085d11e622f8ad115321c4447c445f811e2ad422f8a1b06e600b452c847908fe16747084479953200b452c818f08f1023e3f3808f158d117e22f8a9888f3286c22fce391509023e23c8aa9011e2b7454c845f15a2238c1be8e711435238e007808f15ba11e422f8ad10972182c304897d11c611d24bec443091a103222fc02d14b22aa4251837b08be377247dc0411bc511e60478479097225f4522810d130d11e60478add005a296422188fb15a211fc23c8e6b0dfa1bcc5058a45085609f438c8a6e9417023c47d897d92fa286c08889879472102c2f9497d80e639fa23cc08f15ba23ec56884a31532110c1c3838114362afc03483cb1d2e0f341ae8ad915aa28bc21584791c7e1bf453786f3042201640b548fb801e182c304848f1b79238e54c87870e2306d4542408f8e22023c5684711976a291454c8ac7005a296447d8a1b1cfa29bc0c584a700ba238c1c0837b157e2aa41e58e97079a2b6456a8a2f09da1554108871091c72a6447d8a1b1cfa29bc0168a59031601a423f831b0dfe1a142f18adb1d9a238a47dcbb5148a043c56348e39cea28e2437c00f026e182c304836f06c62b4455484bb091e11d23f5c6ff06351f9e54c800f030e00b452c860b0c12110c0458a1b031e06245688a6f026e12ec23a85ef186d1f86090840f0822011424c83468fb710dc6b38eea8fb30d6438244b7896e021c27443bd801638521dcc3b9077a2df41db8b7a877b0eec1de8ce08773348c5c083b919d91f5628f82008f7b01e4068478f973631546534773862614f23a9c0790ab9192e170864a8e3b0dac1c28b2c8c870bf43218f7e8df7363c66746c7860a1c5a325c02d03fd15ce284855e8acf3604095454b85d6314a28dc8251ace395a268c2bd1ae111be78486b688c70dcc5974457861e3e9219ac51b1c750cce17e81208663107460f432f85d63b5200ec07915c9005e15f814b04f1003e00b800f07ea0cba007c01708ae192c0078333066a0074197857d0ae61d4c3ea84470c0a0b54170802d0fce07fc3c780ab0a220274512432f802e115c74a856708a5005e23183ef06620cbc1d08457002e003c268446388ae192c198833308c618fc32285e508a21fac3de87e70d8e0f6c17587db015a1dcc2258d6888c7192c2a587d50fc211bc2318333066a1f9c28f850915aa111a22bc331065e115c267c3ef073d115e32587bd0c960cc400b800f099e0f8c2288d7f08ae2ad456880850ea6286c03c8ed0899f192c19883331d2a0f6c29480ad099e1dcc3f583051ac50a5614a8c828c97003c1af8017010a192a368cfbd06e20e1c1be8cda8b630d8c1b78b328a9716c42a546c786620cd421346c586f62cfa325c32f0662192c6bf457786fe3cd2293c6c5158d1346273808288af1344228845689a30cbc54e8d7e899f181c6bf4457865e2aa46bf439780763bba14acc97083a2fb2135c2951c8d09a622e84670a45013e02780c7070a01fa0d7c47f09a1056620285770c32392a02ac05b005b01540ac8a8b005a149c01b849d088609ac437419b8ba6109a02ac055005a149c2dc803680ab00b42938055093a1994221841080ab149c22b802d006e09640d788e307320e5c1c58a09151e2a3454a8a8908f601540cd8a97098a29740c686d10d8d066e2c48e3d0e3a16820acc19b02b2281c1f186fb0a4e00b402584451e9e0f6a0acc527005a00dc0ac8ee8833701dc1f1852708ae23ec0cd84cf0fb20e9c471419b8a4e09a447d8457151e066c3ecc4b50fb123ee03b83e30a4e115c26488e306a60e9a471c29f0a4d09a6293849d009600b4221826890df199420848658ab6155c56547d987c63f123ebce3515611c6e2228ec88e13087c7e846fb805a00fc6ef46f79c4e364c6ee46e180ce020a2b7c56f0cd11b2e2e086f48cd3182c30382211e8d19960238ea48caf23fc47d853111c518be20b88f900f22192293c49f005a09c47a64021896a00820d7c1af0cae00b40238f7305be149c1388e088937126c5068aab07062ab224dc49b141e0da4508449b86da0dc455b41af893606bc016862f006e192a317c4430c5d195e332849b035e284c55783710cad19960d7849b0cca19a4506466586e61992301cdf1141e0dcc555449b86be00b40454491955e2a841b08ab888ab0e041b48aae835f0d7c0d78455092106be0d7819b06be126c14f8aa0899f066c53d449b835e0d7c1c3829f153d12460d78a0b06be0a7a0d7c1af06f60dfc1af8a1108ab00b470c41af805a066c2678a1306be38620cdc13509221b02016c135005a115424d81ad033606ba22ac02d08aa131c22b849f8886103222ac19b005a06be0ca8a74835b182c30483311f99066e0168195035e281c0d6802d032a066c53d41ad805a06540c384a506e606b424e859d1c5e11542a9860b0c0a147c53e447d8ab229fa0d6c02d032e))) (q (ReplayFast.packedGroup 6 0xe0c1bc8157153d05a62218a8d02d2055c20641698886109c54b862f151105960168a4a818f00b406384510111031e2bd84b7018e123c0ab84e9097605a40b2818914b905a6228849a82cb0b7c16d84bb055e110c213860711fe23e432688ec825f114454540c78bd6127a050c60b0c0a122c28f408f805a292c54a825d14690176245805c810f0004538405d8ae21482027c3cd046d00a60008a8e8007067c6d084aa8003017c228805f02d600042f682648003000402f80a1011e021c063816b02ca0174001802d0bfa00a418d86ff0dfa1a143798e590612179c52b89fb0056051c377824b1f321a9c146810f158900a60b5805f0142023c04380c70002059400187eb02d2013c0b5805f0142023c04380c70002000c253812f0d0a00a437a41698142031c0b5800102ca017430286070fd21f943dd82eb1eca1dc2027c05f0142023c04380c702d600040b2805d00060a0c14384a70bfa181430385890b82134c4ef86fd0bda1bcc4fc8ad7137e396410682eb1bda0c72014c05f0142023c04380c702d600040b2805d00060a0c14381d7005a17f430286070052277c47f81bd137e0bac18e86b50d6e1ccc027892b047208fc4ad89dd039214b44fb86ac809f071c28384390d5900a6253802d0bfa134c37e87030de6198c72c853303922aec52989f70056051c377804f05da00a2001c165005a18145238a6114d2296c096847f005615640ed84a1035e000c37f86850bce1bbc53681d902d21bd427681ee82d316242f68a6a82cb00b40c6818f148d0176000816b018e017c04780a1010e00b402e8a5314d211fc029816c80bb00040b580c700be00b40b4805302ca01742f38a5682d305ac2508001018e028402f802d0c0a291c5308a5b005615640d786ff0d0a1bbc0ec8169143a05140f7c22914cd05a605081690001076e0168a4703b628740b4c11b03dd0596250802d00a63a6437986fd1da601742f68a5480bb11fc0b6400183ae05ac063805f011e0284043802d0bfa281c5078a05142e280c4f984a70ab211fc0c581af1d961bfc37e8a0d0d0a1bcc385822513fe01bc13e809b053a000402e81470dde28045da8a1902ca0a240b4416585da000c0978165050e092c17b86cb0a690bde27784ed0d310a760168a030316129c0d786ff0d0a09f4037847f05ee0a261048e0684fb00b4501860513fa00c40a286ef142a0764114c5790a49075e0b580c700be023c050808703ae38e40168a5b14ee292453f8a2908fa11fc0c582258422016417b41d79c72018c0168a5b14ee2924253847d031606bc04286ff008200ec6ce8a730e7e287a0b5c08f14f605ac71c8a1282d7023c02f80c715720284532808715962b040168a51031200ac6fb8a2d02d601ac19f416b811e2ae402f80a1010e2b2c0168a5114ca0624063802b1bee2b0430381d70bce089456782bd02d626941448111148236a451b416b811e181c0638ab900be02840438acb005a29440968a65095a0624029802b1bee17b456684870bce2b3c2c48229144605ac4dd8f6d119105ae029802d14a2062456584ad025a21942958531159205ac366868f15420c9c37a422981921b94433886b0ea2198429586f4844b181c47888ff1eda22120ebc64900bd031e04780c714f62ae456081d708a9031e22f8e390451021e0438a7b14ee10cc0438a7714f600b4524847f14b6062c25385290bda179c2698a8115061bfc37e86850de63b3413e8a33147a030438186630dfa1bcc37f868514f600b4524847f14b6062c4fa85fd0c0a281c0de802b1cb223f402786ef028e07141788028810f110c2b685ed0bce38e4043822507ae091c2898427048a061c37c81d900a2031c14e8ac1067f043c520429d805a11142218265053a1bfc37e86851bce372c526802b1bc90996016847f08f62952063ca0d143228143788a00810f11141ed802d0c16181c25f85510412075c04380c71432280c4ff8a05094611fc02c818b188d031e063847f0056063c14e86fd04ca1bcc72c8a60853b0c6c26984a314d9099637e87030de6198c72c804f144d031e0168a4714aa295c0c68e591bea3b4a043c02d14a22ae45328acf145a12c402c8a130312031c04341d784ca2ae4560837507062a840eb8a1284cb17840eb8229867e0e141c38ab683af01a474540a1811e017c21780a10ada19a2050ca7b045229e40eb81eb0142068c14d8fba83af29dc53c84451452075c14e83da83af0e040168a49030e068c503802b03ae013a114c00f005a292453b86090c1637e422286070aa6156c7a38a7d045239bc24a83db14522a0453983ed06ee00e4132829d140e061c727804e885f023c21784590a0229ea217c08f085e11662488fc4885f3f140168a49025a29fc53d84a108fe10bc09b8605035a0a740c381a3035e281c37f868508b200ac0a38a73093212545408a7d0b0613b44ed87df1f0911660168a4908b206ba14ec0750e32110c6cd829d085510be2178479092229ec53b837714e512460ce84aa88f31744248442f88f20674255842f0a27180c55c8a1306da2aba255c7091c9911e653d845f94ee10ce1c08a78885f01040338e2887db00b417082d50c0a3a12132ce6500d21c6a0becd770dfd023e2f8805e810f05f4132405f8fce117c568808f156a2a64221805f0bd2021c2138ac707da0dc41b18a1b1552) (q (ReplayFast.packedGroup 6 0x3dc07d87cf06263da433e86810d521d140c087ad04c216fc15985af057a0c54041878500361e5403c80b315cd09865c8876a8303170c6bc40fb82721f0c3b580f70e9a37cc1a082ef003e00540818be108a61eb417083e3049619ec33f80fb0d4619c42df86350632006c3ca80b3171a2e4c0688b8b0d1604442f9859704c104e66f9834105de17fc09c8181076e0c8c35b873318a61fbc28d8774876f2f8400f801502060edc3bc87f90f6a14fc07a81e50f350ede5f0800d002a146c3bd876701f2114c1fa876f010a10c47d8418185de060209ccdf306820bbc09c81818eb2146c3a44139869237cc1a083b71f3e1ad46b081390fb60fb4794877882730d04177801f002a040c09b800d026a04e40c3807901062c045958181058217a42d78b5716ce0c5420d879a87db1f6c1e4877a8273359400f8015020604e21dbc2ef0f06146c3ff4349860a0c1c3c1413986921de43cd8f6502721ed21a4c13b104a1cac3b0875f171e1d9a1a0c7a70f961dfc3fd833f85ce146a19dc64907910c7615e8ef486372f645ea8c3e85ef03bc7b442e198b21eb2156c73b0cba3e7a14ec6b5086a311209cc315026e04e47c1428d8bb6312a144c5d90c650a1e19d88271056142441642838b622cb2121ceab025108361828eab1df507be0f78df3136507e66f486b483df265c459830505d607bc4b681f9136a146c7cf89af1f5a1ad20fcc99705d622cc18288530c7e3aac12141ef9166265c76f89af03de03dc4da81f90419090e1828825135e173c6bd8633128a090c05980ef02490a0621b827d81663bda132cf1b07be03bc2948f06848710b41e58452847f0bac57a422986a210a205ec1cb014e02f4651422587de114a106c44f062604a46b286b5041a36fc4d9420d889e0c4c0948d650d6a3dfc172831e83f326d44cb88251aca1ad43228f53136507be31f8415020a03dc22983ef12ee2684429894500f610c40598aff1e462e4a0e6c635039a18da015c02b0312014c75c8e9883d307a40fc82e283d71cbc6d141db88ce0aec126846908ba031a0ebc2fb1f2a164c6cf851700b9073625e8d9f09e6017a0e3c4e30be506fe1758e56814719242728584801f003c05141bd801e17320d7c00f1b7906b60078fda832b003c14040e3801e038a0c6c00f1f5d05f6007859e82db003c2db416b801e15320b4c00f0a890596007854282b3003c7464157801e38ca0a1c00f1e01024e0078092825f003c72a4109801e1452063c00f1dc503060078538811f003c76d4087801e3692036c00f0399017e007862080bb003c23a4023801e008a02dc5751d3d00a6020838f068d000e0ca805a8003021c0c3800300ba00a4264800100be023c2fb8fdf030e111403681eb07b615bc538406d830e11141f0806d043e29c2047c00f030e04dc016860b05c2111430482d5093206b46fc83e107b20564730820514e215fc12140878006000402e8137018e06b424c8029099217dc000800300ba04dc06381ad093200b416f82d504ea125438c8087018218143038443011e239c4c089830bae1b242d588a5121a37a439883c512f5023e5da8137035a126403a808f009228fc08780851411031e0008165001e00a423f800100ba0304304860b026e000c063849908ea13140438a971512105c1a440c7801e00a4000805d000604dc264860b0c12031c24a8475098a17da063c00115220004014847f0182031c544808f1c221bfc342814502d5031e01682df05aa000413a802908fe017406088e7018e050c48686850c9608fc37f86691c221f5a063c0c10c0a260402f850b0c9225fa043c0011519000e0008a8d01820174014800100be000c0b28a8708fe2a242528087030e063c5388a091b422a4c06384cd0ab204ba063c4a50dfe1bf46ce8de70dbe390451a8109147d021e23f817d1c21000e000816500ba04dc0d680c10052000402f8087000611dc5438a090072063c06381570af215fc2b68a9115162a4c1db84a11ba1055e01c80c708ee18144ed86691526128437b8c3d1ba22a5437f84930d0a2a442888d96818f154c3348a930942155437b8a9109262a52060c00100522a3430e80c706f601a473f8a8680071144001405d8052000402e80c1018f2a341c38a08818300a42648001005a01740df80c111e21814000802901821324016805d037e23f4175860711fe292c5048a5d08fe014c0b68f651109030601680c714950176014800100be01740ab80c111f63d320abca8d02ca031c51f8157021a28d20abc03d08162a1c1bd80850bbe01a4329405d8002059402e84430182104202ec0010052017c02e815700d2031c1328a9514ba0c6c37f86851d9a39d451a415788a231342f0405d80020b6c16f82ad0052031c13284c90c12181c22184290bee177425e861d0682134c37e8de702ae2a2402e80610a4e2c14561415794c6017452f40c78316297202ece4117ae28ea014c029010e36cc0008a09000200b45258029010e017c00080c70342061c0ab8169035e2a3425c802b0af62a5452e805300ba1984228818d1515017600784870c1618243028d9d0d0a389c6f28a8703b2123c02e847515221f7428587e2835f11445468a8b151229742c38e91031b04443728a3502d7046c5104169805217ac02f415780be00045468383025d031e2bd84b70bd6031c1f181690936) (ReplayFast.packedGroup 6 0x3442121c03b0676200c3be88010c02113c12142e586060c143b14265864e0ca403d838884870464196832b0892149a01dc5450232140422782431be600ea121c32d0656138a01dc5010a8a13343f283e50a9a00ec1218451189a1d7403d8b47086200343fe42438a9a13343f2844f060a0ca4228875d19fe01ec218855d0ffa02b4132403b899a1f941f2854d064e0ca401d845119ad00ee19384cd0fca0f943ae854d007601ec2288b2e807701a426680850a8a140418284cd0fca0f942a6844f0aa60c9c01d803d02420b9417c8451048614941dc810d1785153626687e5064e1d7403d854d18fe2ce471c8cb08a9b1d7426687e500f60ca42a68d07189a2d3a2a6c75d099a1f9403d8001065215346888b45086201043fe8de31f6915363ae87e500f600046268b570862081c3fe45018a9a14046f988050a8a18fc5f087b9060a03d44bb879f06461ad46b2812501661d72280c327065614022a6c4cd07ca0fa43a84545899a0c9c195877107ca37cc28087808a7f19147bf41cd86320732280c2eb08921512266c4cd0a7e14043c045438c8a114a29fc5430a7e0bac26687770892153419d877c8a9b0c9c19583e90a8b142439e8c528a8713343a5453f899a1db229ac2fd0399133626685018c8a0892266c2250a0218fc40284cd0ffa03dc32487cd1002209419f8f3d1e0e35943d487b90a621ad43cf86c702861e4a266c4510a0218fc402844f062604ae26680ad02560d3434085bf0e8a3d141f783511cc62c4a280c63f0a0210d422787d1060a14d432488028a7303b46b74535847e14243fa45018c7e17fc08c832d065614043e883130a6a1abc3a0867b172204a429e85bf01de14ec3e2453588921f02280c5010bfe0464196832b0a4f1b9c290c6b5037d140622483050c7e148434081290a7a03bc0df86b51ac21402290c30505d61af4190451585d6144e18282428a0f01a401145018fea1fc43928b8689df25dc3cc44ed88361372271c4490a121ac2269c3b1004513361a88264862f0c5c0e6441f865a0ca407b841e8087072c168825303fe0a3c0218022801b066c1a8800c84bf066c1fc84271b4600361ad80010cd60ebc1d8800c80df01bc387415389b6052c6af815304be073c2d4805c897f106c20b8bf4808f011c7b942d785ae362225dc63f0c6511e62848478896f2fd45fe841717f112ae2798f6a84bb09741acc687028d06ae0d58e8e801b00341ac41d7801a075a0e6c00d0399076e00681da801f003400741bd801a06f2252c00d0d8106b600681ac894300342c840e3801a038a0c6c00d031905f6006817c82db00340b6416b801a05aa0b4c00d02d10596006816482b300340ac4143801a050a02fc00d00bd04be006812e8213003408440c7801a031a060c00d0181023e006808e810f0034043405d801a0172011c00d0045127e0868be6893704340888af6831330c424d8c6503122d6224dc18f03162c42248cdd91ace356a0b0c16117c911f66668c5b031630e223cc449047d007e2858d6c801b00342dc801e88ef16fc2fa44759ab603d477b447381ea3bf2238c0b31ed9117e6b08d65089e117c094446b8a121124183823e88bf2bec5c8414f829e16aa1acc17d08bd066e1fc8359033511a61758f6488cb05cc05f823088bf021c6b7445b9cee3f2a22cc6450c3511561298d32811b01d40464439893a1992219c1491dcd10be2888f66851f08ec6c24107891a122c30d40df8016001c08340b985360a3c06f402f842202e4348802e853b0c1438b829d15a5103e5df810b164d05b615d816c838f19240e341e9805a07a2001c02d00050fd61b885b087db0ddc2bb408d805a02321dbc03d1bb50d2631f8be085ab0b543254341805a29620eec2ed03b9084e1848212818f0c54063416d862a05b217bc30317b909461738e1c82870aec0a140e784a2039a0a9c48b02a50b8612a859484f718ec7bf426187fa103a0e6c63d039907ae18c82e2835f0c147be418188820f44213413b86a207aa09cc5311e0d04de2cd859908b504d66e28351000103ee17586730c2502965ab8c2302162f3a00fc2f5027604d413d401b9b6e3f1a00ac3f91ade178c215400d9be6006c00687a10f4e0fe41758765003e0c1407d84530c7e1eac6f48daa801b0294173801b08e211ac2328137001a0054239813507f2007c07d84530c7e0d2418f86b51aca0d440428001088e06bc7f185ed0bbe17ac7dc8b0308561e2c17b875e81f7114411283c7000219aa052c01b1be600543e582ef07f203ec229876b003e04e420782b10b2e029421580ef1b522f843e78f690cf61ccc1f987c70c2e1efa052c5bf0b9e175c3e787ad061a3c8478f401f802a007c34180a50da904e6232800d07160d1a07dc01b1be61f2c177863f0c921f3c3e383f90ed637a43988c530f7d006e6f98137002a007c09d8103003618fc32480fb02721d343b587c30f9e1f1c79e8f310f5a1e5418a8e0d0bce0ada09cc01f002a040c09b82e706920c7c35a8d651ac204e43bc87ff199e3ac47b28b910a5202b43da85bf0ff635f43ac87db0f3504e61a482e7063e1ad46b081370a361e0c3bd872b08963ca43b38b870ec216fc18a85ae81f71e843b280fb0f4d006e6f9834100361e843b280fb8f4a20946b286b50f4206fc3b2401b803e00540818137001a04e43a6876b0f86))))) (q (q (q (ReplayFast.packedGroup 6 0xc1423a427d869226c20e2c44f060a11e422482eb047e2c34190850f0a0a1ad46b08b87199e12a42c4829c82ff07dc6e2403b8126071401d817f016e0a1419d827c853b14dc38682f684fb0c1c175809306421aec34b86b70e661ad46b08d6505fe149413e8c53125a233c285829d1d62333c5c880ef015a14a42df8f7b1afa0924480815f194a01e40c984510ab2323217fc2eb05fe1afc4d38f65119d0bfe48b8f6511290a164f286bf126906462d0871f050905063048dc2807707140bf80b701260cec01d8307060a236a01dc1cb05d60c8435a86b70d7635946b087330d2e0cb43f689e113ca233c6678f651d623da4294852f0a56269c05680af016203c418a8143173208dc4c2890102be01e40c981910aaa05046f582ff00750cb617583210d6e1ccc35a8d610892314c11f8b0d0fee27b446b85050a1e333c5c88f65095216242e286ed050904de1a1816a807700ec09b42ff8076195217bc03b0dd10b0e01d86f4850b00ec3754005807600120bfc33b02fd032e0688f1d019505fe0bf81c484fb278435f893082ff024c0bf82eb11ae258418780b30fb627b41a4847303dd05fe175827d02fe1adc3998c5312ba27943ed88ce84fb0d2431f828512ba269c4678303086e03d413e428585d609b622485090ad208fc29482ff0c6d086628483c2842f14c4109c50907d2193c2af82c7058635ca107cd811d61071619d81c483ef38c41fe8158838b27244e0850901260fa422481c5117a02dc4e68313089e083c0fb843f0a52084c48e852505e202746b58b7f099202ae1cb80ab191e310a109c0bd174a084c05680bf02b23ac404383fd0cf6104439985970c1d084e1ef83dd1e820d541d7817d010e3f220fbc0b7139a270445e89b900f6113c189850907d210fc2ae81f70a5202b41778e310c6225ca107c9c101260fbc4dc807b016e273422783130a120fa421f855d0a5202b40fb82ef05e225cc48e863101da16e45d28fb308a2104c6268ec316c507de227831307d201ec2ae80ad0a1210fc2948c531ad61cc42658d651ac223cc7b48f1f172203bc4ca85bf1ef507762288cf2838b27244e088bd0126253479889cd07d222f41a4863f020a265407a81f7183601ec1f789b882ff10dc7a9896482c314a47b141239e26085a06ac0b3061e1d4a021c109008502d679f8dd88127024c409409f860e357439c4093813e024c0b0885a813f024c08c882910b60c14174809f10ee0bf405a843d0c7a0c5c0e68f5b17a6214441b84ff038a0bdc38b809b0d6a0ccc35682130496048c082884304da2ffa05ac09f10ee0bf442d8093062e1244428409f8bfe20a442d82e9060a024c08c809f10ea1c5c28586b70e66184405a8837016f18fc4bb40b5838a0bdc0ee809b1dd2210a04fc85b1052024c6aa8837043210da049c8790626024c41b809f10ea33ec3a3865d016a21dc42d817f0641027e04f80b5066a21da05ac03b10f2024c41b844f0626180408c875710b63d4c5cf82eb0d6a1adc6b28d611d6218a431584a9041e14cc14286510b1621b42248f9d1e32120437a87230b89027e43c8093106e20a40e2885b05d20c4c08c86010e2e1ad435682851aca3da406a8eb1016e02d42278d610c5618a4254858b19f621d4196887700761d5c71d85c509fe21b4391809f05ed0cb638b82198d6e1ccc10c42858626180408c8d651ac20a1435642b980da328a11ac24d0572096a049c879012608d46f98876846b0c4c421885b05ce0c8435b8733046a21b4629864910e908d6421885b089e0c4c17383210d6a358431585290d6e1ccc11a82f910da314c2248875047e08ec27f858109ca3dd211ac82904330f14436409390f2024c0b188768127113c189885b1ea60bac7b286b50d6e21446b28d610e660c547b4862b01de14a4774883110da0f14629882910ea072c11d8ba5012505fe17381631085058617c816110ee0c5c0e6863d1eb6214441b8bd3020a03d45218bff03ca2fc442181f504da04820b0c23510860d2431f8851020a03d45ff82bf103e25dc10c883702fe058211ac25905d617fc18283490c7e21441258e570d6a3594352810501ea2ffc145812504160b040af80ad0b5a08e411a4181830219aa195c5d30b92017202fc6070c6e0b3c02f844709ea367a156c44b1ec509ee1568f9c84831c5c12086b483c7078c1ee42658b9e097a120c24108be05c4124424385fa09ea01dc243007613343dd87c508621d3c3b6844d083e1b8c36c826507ce1f02194c63d12ed0c9e7328e7506650a5e1ad8084848700ec3a7829704861f4426687bb00f63b64228872d12ee1ebc3cb876d03ef0c2407a81f6852f00ec3e0803b099a0a5c3dd4243807613343dd87c1052e00ec3e086010eda0464227803b067637cc3e482430f990a5e1f3874e84870c9c196832b0892142414b403b8676090c271832900761dda194c03b099a1f4c1f584cd00761f4c03d83890fea113c24887b3065210c43f884ef8bae097a1c4c4cd00761f4c03d863f09de02cc32d43298a4e114419383290711149e19383290a4d1516000844689c700ec3aa42e58d6a3d4a121c7f30077133401d824309c61f7c76c83e30eb618fc5f089770f6e1df43ce82e501ea01ec0fbc0b303ee0342293cb4719fe31346704501868e0ac2271c2430c820f22121cdf304850e265ab8cf3189a) (q (ReplayFast.packedGroup 6 0x185e57c8bf902222eba2bbcc5d17ca1074634450b8aee224c28588d28a231444468460381ee03e445945fd82fa35bc71185051b51099e10c82671f0d178e225865e8bc317dc71b84e10a050c5e29b8ea682b7056c3ea425d83461b820e6c8a902c307344c7825d12da058418b8453108a0fbc4bf807b1eaa0384172c17d1add097618b85d704ba05844ba81cd131e3da41728dcd13190c5e18b898a864f018c193431792ea07344c783130a7a359435a81610d8e0b944878fa9131905860e6898f062605844c5853d0c8a2634172897482c307344c7844f08a225d4322898d05d63d944b685d705ca3ac47b480ad01de05840f142e5839a263c6b282e4839b25d42f0863d05fa073418b894112da2114091c0f5060a02cc09145e192ea263417582650a36262a2edcdb70da904a65c881290b7e0972095c44f02550d065378ad103160d022e8c4a30b121c0476941bb862a0be40e5814104723e2c0b882bd037605aa021c5190085170e0e58f8f1b0916062458c48861b00ec186827f0b863cf4150819b118222ec45f87410e86112428487330d52363430a45698c12182c02e45418c7e08920b4c63f02d20c6431a416982d2355a28bc06906b905f62b4817c88cb14a405681e28507160428b846505060de46754465870a3f0a036c2f900da08840fe4155847617442a083f3017e11940aa45d984723de22e5c5cb05c1077e04e850d03bd0906183824083af19140eb45d38a16142448d45d185f21742021c1cb062a050406080428ba302f42a080438476072c18a81410b8205e4021810903fd173e79e884a8b9b0cfc42e45878b0e1c5a2e3c19b0539171603281028b8308ec6c8441f9a4202240c78b4686b33e1c4e94309883e254c184899a861f0c1418742b9974a0ae202fc05f0c6509362438358806b00d4126430f86260c3c4a945b781de144a2d8c41b17d516be48d8509124116b660c8d2908323412192c2a1064a0c8a00fc2f1003d16a64e98f3d133116862cb831c8b3f13f419044c19cc613041ec43f597e2326420d8ca884eb3efc13a86d107ea1b122cecd2b18361064683459b86da34222cccb5515fe107459e45959822107467f459399e21074601446188c211742ee41c389ce070a00bc597002d16462e58f708b173b7c14e45879ace20922c0c5810a2f161c28b82828b0f0dd41c08383166516165a48c2d06de2cea2c0cfd3168d15fe039810289372ee424d8bad021e2baa296cf2f0275140e26d805c887b1ad421e8d8689e30c1c7d543ad8a62329a0e4c1cf1e1d04ce1d6852d0a0607242784131826204cc356457d85e235aa037c06f07b9051e3448146865b0fbc78642f3878e39720c6c3d103190a0e6718d2106fa2d2213bc3cd046109d67df86d1050509be29482128303181c31c85db030109760778e2281ff0bcc07f424d890e09720edc0f901ee22c20e8cba11325066e07c80f7115905b607c80f7101503fe0a5847481fb0c1c18288d481d3175c18a82f50576076c1268ef3065a03fc5ba805d01fa05b413b80e9004609d40e8826e82fb066c0be457b83a60172288c8970a2223722bcc80910bd010e0168042865b0aec36942ff83960cb4101802d05fd0076045801c8aef1424286889888c70ba4175892e852f01b414b4219889208620a9c2bf02a50b7622087e084df09bc231423d85e60b720c1c23d030513f618284fc871f0e3c626457580c639a20edc31503b502be78580af097a04ea2b7c303060e0c1444f41918b1206420eac3b303a915b62f3842c8087072c02145698c163d72293c221023634ca058c29f180207fa057c3511e161cbc2934005816202bc002404382ee0b8c12a81790085157e1fc85511b4515761fc8e67010a0194034868288ab088408d80fd08a915462ef84108a9b022465e818b18ad15267938b2a8a6f1174620453389ea0f72297c343074914ae03c8b1a8a4f16ec2a8449786b610b2101c203092e07f228ec00105c503fe0bb80ff1ce50a5e0118221013108a611482970851145e1c3837b165d0a262a482888a1f13fc147450587f2109c0398e2289fb0c1c18088b6837713840dd44e3868a0e7a266c0410e69132e1ff819283d7181c0e581ea895f01ac6d444859a6234bc5e48ce3090a162412e44a981fe03f401140fb8b2e03ea240c4fd00b90b7616e8ee088eb072c11c81fc88e73c0c28f4463805a3cea22fcdfd07da118c66b441f860e0c447ec43c3821e32ea1cbc4d909be01721c9c03716e210321c4c229000105360e5823905f2053219ac3f9001a10a2110c0a704410cce0348392865b072c11d81fc85ff09ac0a080c1045d0ae607282b9010d0bde0bb8d7c853b37cc01d427d800a1a4a110c0a9004505a62e3816883c3027428681e08327147428b805c830715041f980a28247060c09285bf0cfe359431986a10d6a14a40914183860a03d4092867d1aca1aa435a84ae807700ec4e588d9060a024c4f1827d016e27bc22784911362060c49987170d6a1aec6b28d610ce23ac47b48ccf172202b407785290b7e3dec4818dff07d20cec4f541838076024c227849113620c5417c81cb1732240c03c83231eda1ad435d80ad18523e0c33886970476057c110817713d6064c1f484cb01a6275c04d83ef02420f7c7e88e6d03062c9213ec8d912c602cc13e8f6d13dd09f6059827d050b) (ReplayFast.packedGroup 6 0x26f400e800501e23c7c79e80f5023619ec14e8f0716de151c36d85291c2e36a400782190756362a00ec03910ae26dc2a9812302362e2429281bb003a23c2091c039137a0b9401d87730cf61ccc7c383c512de050c48c40f1807222e40028f3d05ca0a7201cc039024604a44ad830301e237cc0aa89de825303c42a981a281e304c4094833b01e104c6091833b12ad04a601c833b13b9048e0948131060a0ba40ef829d02463df400241238692048a0efcd7b024704c401c81df13ba048c43541df87e600e40ef89df0c8e114a0efc03902620c1419d89dd02ab11e44ea413180722334094880f065207e44654129807204c44958d5502520ca44944129912218340944131826235540d14131826200e4466803903be000417c83f9088e0ec416e8123010e05544ee4131807221ac40783190a6a0c1443482eb06420c1435a8d650a7a35ec14e4129924e24a40df86b70e66152c4924039825207c401c813103f31afc462413183e204c444841f1825200e43ed813103e21e340e2892483e30c1c38b86b503c735946b08f69172203bc2df877303e100e66f98038826337cc098803980720cec4ed413185d607e409481310f4625ec452844f041a0712098cf530d6a3584098821b000904c67a986b503c6022c000812900721b0c0988885119201e432482bb165504c617583070c020464227820d026207144aa41e3830e078c1208ef9000909060c381e3065e1ad46b0821b854209020f1c2eb03f2078c10d800483c707e409481d903c61f6c452421b9eca22920fcc03903c20cec46441e185ce051e1838f9f0d6a3584227833f1722086c289412980720cec02f4039860e0c8c35a8d651ac200e4462844f0252078201cc1f9060e00e46f9814683f3218c40781f91be621a2120c2f5053a03b41fc87e0843703bc2df81f19c460a720f1c93d11ce06ec48641e18c3a0a720efc9d91be6277c0ef898317420014466830b0b4626fc6b286b51b7d077e46689d9067e26fa091c03913a903ee22c8d9f0b4a0b4c24040e995c6106c56f40399be60c1423c803913be048c05b895880730c1423c844f1e6211a44ac800500722604173833f0a2603ec7b18d69053a03bc2df8529015a078c22881de8073154c07482bb0286090401c41df88d2001479889590002113c2a982e70a2603ec7b18d6901de16fc29480ad09a235f417b88fd0116161403c824904362cac17c81f083470d2400283010486068c05b895912ae11e44aa41a381e2048e1a48005060218fc0a3812310d211e44314147919611e446240f18692001431f88c90246017a01cc349087a24aa002c991000a268c175884d007218fc4ce833b04da268201cc0390676268201cc5ff08f22672002c8af048626940d1899d07c6113c3d8830707e62684426828b122a1c5c174850d013a1ad435b86bb1ad235946b0869b0d461b6c33886591ed21dcc5c881df03c20f046ff80d30ac603c423f82cb0072042c2e880051f46051a145c30707e626844ce847913460fcc18389a105fa0f8c22784511b3e13fc21f852905160b9c2de896a8517113c18383211ad21ad40568d651ac23da45c880ef118e16fc6f487d90995068e457844f060e0a2c4b5816313460bac0d1851b063e03ec7b1899f0d6a16fc6b284651d610a2e457844f05ce068c28d80fb0e4a267a0d1c8af089e16da0afc1a30e522e547c4815e84a313d47ab415f853601c40d18729172a057c14482830846385c6d484d684970cf41a3415f81de057c14d8ed900e21304728824b134a0afc4c18251137d092e1668543057e092c45789911346113c28a424b84960a2c35586a90d021ae47b488cb114a22e41778ed484970b1412588a508be25ba260c729098e131426045ff86020c1c4d241a3853601c40d18ae91c7e1ca473e8b0a88e7020c0458069073d09062a9824088d3113c248445f889e144a21acc6d08322f9a144c43508d2117c2398b3c83b70a240ed89a682af15a40ab45579936155c64e45018b3614022e6c4ad1d39127e638849f176d166e15880491add161664c8bf1177a043c73a8b1e8ae732d45fa810f164514e617c8f968a430fa4298857281c7046c2a380e2897f392c10243c397ee0f0c592447388d20dac5a8446f8112317c7d38b0e88d310d422f838106d22cfa22fc3850706166a0fcc2eb03f110d62c28c2d070e0dc46804421897e32da1f6c417083230920f9c1f308be0fb438e428983b603d4467420b8932188a0fcc46f037d07ce22f81f306f20d8459f41f396660db466d418183e611ca092c9c311a204944f081659e2e2092092c12513d205946bd895e82cb017c09289e911a202cc14281811351049646883f91be6279c0fc81be81f70c1c6a9405f902a017c07d85cd012503ee42e805f060a03ec4298f9f0d6a0fe46f4834910f903ee02f8df310f603d412582ef0bfe3d9476a887d0d6a35ec105883880bf07345d0885301f6017c43e40fb82c621ec234885c80bf21740b1887b00be3594290405f90ba168c049830b1bb203d421a8125015a017c43d80fb0a71017e31e8db10512059402f863308423eca21ec43d02c624cc44c861d9e2e1dca21ec30702c210f423c8892887b0a747a986b51aca1dca0b0c897123e24c4182853d1aca1ad46f98937065e0cfc0f78ba102c104ae1f7812a83cb03d4191843d03c9))) (q (ReplayFast.packedGroup 6 0x2e5a1bdc37b01cf179c04cc0e701310dee21a8c7084f309ac1368124847b09e411e868c86f3012c22b43779b6e3f3a1baccab1976001459241dd86e207721b9c3bd1bc50dc61b8821b000a337a1b8cb4503e22ce20eecb5703ba0dbe0fc8d1086db31ac63681f118e10dae1e58d4286d30da46708b2f0436335a1b4c369000a07e467f4369967607c45a343398672320a1b3c45119310d96092826d00bd0d8e080826716a50d8621385e5017d0d7e5a9820d1a150d6e73b845b08510d5e77f859e869f099c1218cec85730ae463e8c8904ce2c7219ec0bf08a20b4c19e821b046634ea19ecb451a2a071468842ed83b20bb44884339963a07e463e4331843607c458b432f9d5a08da194c0dd1e290c7e18a81cb1e910c362d685950836105c60443098236055217fc29d0482012c5ab42f7853a0bc61208b5685d3106465942e19dbe041216ecb5d04de2ce2169cb5716ba08645a242cb859608640f88cf6859734e40f98cf085530aa416282ca859b090414e42cb8be212e47e785e907ea0a72162c5ef0562166c0b342b98572090c0808b1685732c6c0028c7a85530aa410d85f1163d0aa62f88c8681c701041a3845d01c50a9e25b82a7196a107466442a788321082145c2410b3102ae14580aa854711cc09e42a196522c940618b2685370404593428b85160cc46a2429599ea040469b428b8832105c61542898b26336203fc35f00fd0a0e1af834e800b0df4002427586fe0012137c37b000909b61f3800484d70fac002426786f2001212ac3770009093e19c800484870e0c002424188620012119c3730009086e1b8800484330dbc002420d86da0012105c36b000907ee1b4800483f30d9c00241f386ca00120f8c363000907a61b08004838b0e1c00241ad870a0012061c381000901ee061807a8327064c0d14123824631ca0c2c23b0309016602c85cc834715942c0418d928e0c220c2c31505fd05763ed81c4823f15a4250410186ea0012073c2950832105c5f740c387da307420e8d38815734746868c0d085a106c14e409997d20a5420d8c8480f7302c684841b1a25015648f8937112e1e440e28938802301ec02a807301ae0fbc1d480490046102c00885f680ab02fc02a84510bf50046008808d81ae04042eb8e0a80f70edc06b807b057a3c5203dc0d71e2a01ec2eb8e8280f717dc03280d7007a008c70583f901861b542da83570ad201741d9844680ab102c1d2404b80f60012014c50b0a21000e05586c90052068c025829f0716000c2638075011a127402a81f107ba110427a805d04aa0ec40118099030a0aa40d681e902b9026612a849d00960b84241840b02ba36b415381e880ab1274025802d053e02ac364802900aa131c03a80e709f613e42dd8dcf07fa008c04c831d005a047c15140e780ba0fec74d40ab805200b414f838b093a0634025829f071607cc04680e703f602aa073c0291ec21274025802d000600a40f98055032e131c03a802307fa111c27a805d03f20b3c073815d01ca37520fccda7046630bc16980e683e700b424e804b011a000c14f81a3005207cc1c5818c83e70e2c0f8c583012e017a0efcbfb198e043c59440979916077c2ab4029805a0f4c02a8197093a00a40aa802d0096371c03a80231d5a025c33541df991615642ad8ca0834701540cb849d0052000c0d1811b1629068e016829f071601540cb849d0052000c57083d31629064e25a8e7905f6064c2c7861e832b0fe4731844681e3010407841558c2e103c086810f15d904fe7e0813f021a044457e413f978e2ec40878aee827b0a0c1d4800482630f940024123824631ba094c3fd0a0e1cba093c8bf01ee2722091c55918e903c639a820b068d038e03483c70cd60d72061c5a70b9501f603e8004817f0e9c14480048073162401a401d874607cc002400f84ea001601c8005067626ea002c039117200e4007800512920074798863f137d007601c8856800b00e4002885680370fe47254005801e006c00e8039117203c40e5800108a202fc07180c312de1b0c00280f5024614a42a78f07137d048e01c83df06b601d401d82371e7a0c644df40c3807226dc4de844905de3e1c39b86dd018600e4294854f0df626fa061c3e90aa60f7471883df0756392c03482191746030c5a540e3817e003c228801d007226dc4de80f105f2038c4b7812305720482091c0010136088413383ab1eae0f6c61d83dc81c7003c00e8039136e26f42a988b901e202f40e582f90002038c36181210a72001404d8221032a0c644df8f1f061a19ec7ab86db0756086205fc00f003a00e44db89bd117203c405e82f907d2000405680bf010e048404d8221024625bc12781eb041e26fa091cf8704ce1cc41d58d651eae049c01d40f1807226dc1f489bd1232027417883c50c9e1cdc29486710dba033c10c80ad075611441ee401d8c8a003a00dc00f0c8a00e44db85091379003e01c89b7001e13fc284813e801f37cc01c8857136e22e44de800f12923cc405989bf027a09bc31b400f8072003c4bb89be801f00e44de8857136e22e4000800f0136027448c82f90396048400d8005062a050c0dd896f11e2022c7c380790e622cac1358f82803700e445c80011e3e3cf407a867b0d020a7478387330e8a14a47c38b9108a625bc2df80e3017e0d6c00d8704801f00e445c8857136e) (q (ReplayFast.packedGroup 6 0x3e7c41e40a5809601e42ec88eb067e239204ac083012a012c03c85d911d20cfc7ea409590920cfc43040838106025440c83251019025602580790bb2220c192888c8107202c02580790bb2220202dc01d020a0a740188df305f2076c07c80f70336228445a84fd089211e4184827b0a1e07ba027cc4b009a07aa021c0311be6007417c82c100860484027845100b60fbc041408f814a023c5b48b00811f04440878bb2810708e417c81cb0162003c031c3cb04ed016e11c82f909ce06c475484e509c216ac6248231079a0772027c23908a617b46b781050935010e00e82c1047200c417c81cb0086046c0fe8203036202fc09e80bd0e0e0d546da404387de00741608239006237cc17c81cb023607f414f81b1001e0cec2e1827680630074027814d0062010c78a806501ae02142af8224808700c4027814d07f208a2018c1cb003a010c027814d00b60ccc01882db00c605fc118407b829e15ea031c14d0666072c01882db017a0f5c1e88129088d016e00e8043020a0562027c01d00860be47ac806902d5010e17c81cb04720b0404580131e4a3d641f7806300d20f6c68b83df088a0a7411182e304ae0a9a01bc239038100ae2168573053a090414581f9051100766f9802b05f204840538539003a115425485d7092d00761a482f9005606ec090809b03960c540a0829d003a013c7ba823b006e01ec021805a80f7051c02f807b101a205c235881880f7059441f885f10c23e1c7c1873080b701e4069866d0cde19c439986bb0646016c7c189d112f20d644e3405b9182228c45d8f87117d00de03d806b0086034c01b804a809f016c0d1822e808709e401bc1d3072d007614e82f9005606ec090809b0a72072c18a8141003a01dc6ed808b01063d3c18f8069046e08ec0f68043006e0d2418a80d3009e01ee33787330cda01ec44388831116152c444407b9aca20947c188f680870be40158121037614e400e8083063e07b40348ddb053a072c021804f00d72074403833f1035013e027845108fa0d04149807b0636062c2bb404f861a16742f3854c808700ac0dd8539003a0be40e583151e9e08dc0458141006f0f8c09b82a2803b00ac0dd804f006e01ac00e822503960be4015804f00d606ec01b801d062a0504021857f04a603745ba8343082217b4063404385f204840aa85e7056e094c1aa8220803b0be40e58121014e00740ff823b053a09040218073014a114409f808d84f204c40a3406b817e1144112833c809f00ac027800f874a003a027c1cb0a7201ac18a83cb009d01ae0dd82a280870c5417c81cb0442094c28e40319d8e08ba00ec1bb062a072c75f804303ea08bc116809518920f5c1e78495003900ae075802b006206ec0e5831505f20504072808d011e046c060820500d60894753408f805600c40dd808d0bf6102408d81cb062a0be40a080c1097d023602382710bf501ae18a85d5056617d42fc8409096a12e47eb832e806306ec04786490056072c0188f7300d6101c08d805080d717ac0e5831505f20ac4705806b046e068c1bf4031876e0be40e5808d0bee102c018408d862a0504152808d16ea0b8c06380730a5e0002047c6490056072c15985e50376046c22882a3006e101c028c2f9097d00ae15e808f005617c4018c451054500ae0e582f9062a042417182910526023c15e814104fe082408d8185051e00ac75a80470be500ae2298e23053a0be40ec82051c9610242f98317073a0e440c9839700a20c6c055857709d60e0c243812d02de00ac34785991b3a0b0c074858900623af459b4109811e0af418a82f90396110c16f802d081a046c0c28181051d023e15e8037062a0be40e581090c16071c047849506fd071e17c81410c16071c203840b0be61924725837e838f0e5c06c4109880e0af401b81cb062a0be40a08293038e0e040848e4a870712b425884b31a350e060e582f9057a00dc1bfc11b0409071e20582f908ba0d1c0e3853702363b72147c1cb0e423612060c5c101821464147437d85f20fe41c984be867301a4032856c86630ce41be833118f10df619c8331000a2c621bdc037008e04f21b6c70f000e059a04ac0950aea07f21b2c04b04d6034a064c66701922ddc0878b6a826304c41b243199a5e339c1378d2685bb351c68f82191a9d0a360e2800519f1079616e8b56835f090c0fd81011659051e42c8811028e07944394147828e21040b1887110220bac7b28ba1109d051e0a388710c86017c408885905ce06bc439844f013e144c146883483cb0d24132884f0616024a0a3c14710e606be1a4884f035e21620a3c2ef1022051c42c41af9022079443882eb04ca06bc14e41e58a6a0c6441a81e50b662102185c44d09210a3607a884f067e024c146814710e50abe18583d482b31a0c0f3816b010204ec1f784e3044a0a7404c82af07b20f7c709844102b2177c70142af8bbe12f431685dd08c211b470284d3023d05ae09d81e707de138c1128ddb1e9e3c6c1bd829c8277079c27384df00260e5411285e502760a742e2809882770fbc29d8da30276398c6ed83ff001205ac58941e7855e36ec04581e703720db2157c2af05a309042ae829c855f32541b38c8904aa082c63e838f1905079e03481e71cea022c0428e650372069c090849f05a20b3c70b8425055d06061028493030103165b98c6f018a) (ReplayFast.packedGroup 6 0xf341e5871906da06240228058805f001c2288cfc805b041c07d4007800e00b41a78ce4805b001c00c802f06da00b202ccc51175235246328d4b17a201646ba8ecc805f001c00c802f005b00b4696402f81b20b92003c019166a001c5ac4019805e2cd450a8b5301862d2c00c8b5f014f0f1c6e7401996a6030c5a58a15014e006417982cc814f16245a980c316962854264829f160e0b640c4803515e201161e38298805f06b40e28d2308a234fa005c241001600bc02280ab1a26029c16540ab843209bc66e80a7808202140328020808b01145a1821916b5011610d81c51a2500be005804500ee071401784511aa1011616682d1001600bc50c8db71c4500be0178d31038a2d32017c0c304862d6a010c42d0539002e00580210972022c0db8dbb037201a42708caf1cea12940808cc3177604341bb8bfc804300bc01080a6805f012c0a3802f015634a4046826719e2059c02283c9170600941dd8018805f002c010802e8157002c1e380ab158a19aa055c3cd00fa012c25c80930e323f3c1e5824118c230846a08ba7042203dc07c80ba814f2d5459b8101169a11445b3402f8482012c1218005021e024c6748aa71b6e3012010c00b000f059c06c800705ca1c3a005c00b04821b5414e400b80162d5404581b7192d002e687807d03f208346788cc91a52059c2478ea901b2002c36a802117062f346a0810b18422e547568c61005e2e9a010c02107961b5414e8241192e06d4664406f99da0d8c691406d825e18ca028c1e5051a34ec13a8cf2809b14244e3403f86e233cc1b78b56804b0094228804d091615c43228d590a3d00960128619007e0144034835d0c9214da028c0250c3201b4228813d080a1924725403f82fa00960368451004a117424a813d00d20ac41ae40258c9201b42288025027a098c39a85011f92002c0038c3b07ba0234756813e804b02342288001004a0ad43228fb70a3e3124299402580da114403480a70a3e148c17d80f1011602140c38051004a00fc01e806e814f01a427a84f307ba38940458e75071e009401f818700a201be044806f1a5200e45e3406f890a09bc6748039178501b6228848b0ae217ac322851f034613d403682b100dd01b624587350a02001c387404d88a200c4266833c806301b40184037809a00da052c369035e0da40528b3103d22cf2052c369041a099c66c4071811a3494092406d80e2030c036407180e207ec0808cda80e301c467140a184de345204ac1f303e234ea03dc21919f101d66558cbd04de32ea038c1f11a0101b6018821904de335a02dc5bb03a9014618c829501860954677404f86ea013c133829a809f2c841218cac809b01340fd810118f1013664081f118f5010e24681490be900de6418c8903d231f2018c03119c233641058cea806300c467f81f31a4100c60f482551a1100b61218d348047173c430400f878e398a001c1cb05f200740018023001e3d640168121044200dc18a814102f2094c0ab82e3088636b405c82ab00620b54393821f1fa211447b740378582041418440318916124c2fb402d801e02f4043400f805a000c00e8177058205ec033807100ea008c14e82f9009e0c24153800f0bba0134304821c805b00740338071000605dc16082f906120482011c003003a0be401181210a721b84016817700e20b04184402d84421154200835a80470074011807500e21a0a011c0e50006072c110800f047603ac6f9837c801f000c17c80eb051d000e0c1801d02ea05c4001800f004600b42ee846108da047a016c2f90c0e3e340f54023803a05c40078105000605d40eb817305f2008c110802d029e05a408d8402805b13d405b84610a3d008e00e817503ae08e417c81cb1b0a080c750400f803a000c0ba81d70046003c33585c905f201ec2208e4a801f05d40b9823905f200b42b4847505aa125405082df0a4e1094007402382e608e40a682f9033216ac03684011c9500561a884ce800700740ba81d702e608e40a682f90062000c12e81a7033217dc2d5806d0926100404a4003806200740b98239029a072c00180bd0046100421584271b6e0b6c6d740038472007417c803709ce365405f800308ea070c08d815f002900de00e817503ae05cc11c814d05f2072c0588001027a0d2c27085ab00da094428f4031806e00740b88105189605d40b9823905f2072c018805b02aa010c05284e700a10296228858c806300dc018801d02ea075c17c81a7033217dc2d58493012b147c2b48e8680b705c4082817304720be40e58155008604f46ca80518e1e00aa021c0b108163bd201bc031003a05d40eb82f9032e392c2d54031803a05c40b9814d05f2072c22084431eee0b8c11383fd052d00760188043003a152402d80370bd635ba01bc54908a214e409e80bf06a2092a00ec05b0062007401b84d507f20144228836080a3007401b8e1700b636a428283f9012a010c6f981cb0866046c19d832b0b760df411c8230806f010c01880a51e72010c018805b0856179401b86491be6072c08d845106f60142052c3f900b5025602d80430062007404a84af014a0fe46e28428814b0074018804300b602542578443071102560aa85491ea21144200813506c1020e45d8509117d016e00e8105053a010c01882f902aa013c02d8af90106025479e87730626359435a80a51096)))) (q (q (ReplayFast.packedGroup 6 0xd541a980950b220d0c203808700ba392c02d4027827a00d42a1803b000e025409f84530c7e179c01382bd057610e402280f70072107c01788871112222c235888c808b04f409f84390112114c2f380350a8600ec003809515fa304c60c8f5f031e11fc251806b1e661bfc08d868501921bbc0ec8248804f04fc22985e70c7e04f420580bf006a150c01d8007012a014457e8c13182e30642c4811b16da11ec013804508720b0473b808908de09641264045808a06740364045830e2db4013800717c6013c0d480c90089013e5f184a7030e001c04a8e5301123d7c23f804f1e66082437f82450d0a1222028c03b0b8e076c30180f701f213f423c88b48073106c0878b4c806b001c1a8856d08a5001e0038035007202fc0188041010a01940288007006a00e405f808b00f60a740188041010a01940d980e680f7001c01a8039017e00c402080850672114a01cc007006a00e4038c45100f623ec00c4039800e0cf401ac03500720f1c2a283fd0afe114400c4039800e01c409e8035053e114c19d8001053a09042f385ed004a023420f8d291a4e02245a3803900962f1c02f829907a23492038c035000e0e3c03485171cca022c61d81b301460a742a1853704820ee4038403580fa00d4229407d88a201f45da801880fb1144003817d0be501664cd80f5118500d62f3825e801709240018246800f01f401a8007001639c42f885ef0bd20164025861b000200645ab82410bb600ea03ec5f108a500d62f883c88017001c73885f105fe06c40c38e710be217bc2f4804b00162d945848589006a2bcc06c82b0800f17c403e800708a501f673885f1058a0bda003c07d000d029617e8db117a60294366840b024102962298db117a6124c00c86050a4636dc255832703b90266459834911bd023e189812a80cf3e4408140499bce1bcc2598e9901f20a0a01ec2250033023c02880490032019c71c8bbd007a0ccc03d408f8032022c0dc8067801e332a028c0490032019c6d980511cea01a46498c7f03d2321a028c0190116019c0dc8049000a014466540678032022c0338cc50366324a033c0490032022c0338255196206cc63f40678032022c66681b3193d01460868bc502022f2a024c45300323a5c020800501160e3c042818700ce15740b3829f068e0a7412080f9093234fc6888c63189e30cc16e868f0d0a05147668b8502362f3a00cc453013201440008005011e012400c8241021e0a7416982f31c45006602883f316ae34ec119804b1a22017c76180190aaa0daa04cc09916ae01f4025800681330b3479c85e91c4500160528c1b07de308c0028c27014a306c522826f043207146038c0f01c62c02002c0a5183600141ce8dbb180e308c0f88099181d00160528c1b07de2c045228c23000a086c6038c0f1f6a0db2052c3e308a50266611809901160e3c603826f184e06e45ff409998462c0400281c5180e309c06c808e80ff092404c407380f2017a036cc890b623242031c3a10149014e45d8993016a25c2027c4a71cb21bcc37e8f3308f611fc5ed85ed17bd011625380531e66375c03f402d86ce3222015c0fd0641007603980be801f0b440aa800f0786013c12180d90541003e16881550482003c0ef80d9003a043c0028bf2803b28247da829c801f08640e2826f164628240228b20800f0fcc03b80070c8a041c00784e90972007402c861a803b191408385ef0035003e26d81d70c8a041c03b83f3001e09140da81a1003a0f341e583c7005a148c27b8237059e14fa00ec645020e006e2a48707007d003e26d8645020e181403b800f0a923ce43838377007d003e32282a91931001e03b83f300be02ac2708007004a3124292802b003601b443f800f075a069415f801d1075003e1f98077000e009400d84e1189200ac292851f039e15243838331079a003c11584d51e71006e0a3844907e601dc003802b09c2312401284ff09b615a403680b1034a0afc15e801b011e1c1c19883cd00c61e3c0c6883304f620ba00dc3f306ee0cc40b3801b01bd02c61f9851f075e00942b485491e721c1c01f866b1f9d01b61328349097604142f48f3880570fcc03b80070a4a1384624802509fe051c264805f07c606d411c800f08921acc2a48f390b2e1c1c2fa8bb5007d003e1f9805f1076003c7a1887e801f09941a4829d020a05b41208bf8800f00ac1f9800701620a1c27084db0ad2054c007863f039201b41e58330801f0fcc02f8147000e14241438003001e20ea015c0b107e6001c143805f028e142427084db0ad206d411c883b001e18fc0e48265069201b40978105079600aa007c85f06060fcc264805f07c621fc29885610e2635847948627012616fc007866a81630fcc0038287053e3aa406c820108a206d42a440ab828e0fcc02f8821062e1424003400b80162d52050c0770279025632483f108a501ee03d8d110142337a03dc09500f5029e039870e80f701ec679406f8c0626bc07a88d680b3122c18b84e9149e09a2017c8f301ee220a003c007003200bc106821b1a45001e0038019005e340c121835e805f001c00c8b41169607ec1af4019800e00bc2288d19043634fa003c019000e00be2288b62800f001c2288018800f001c0028d3e8033001c19b836300de00145a540078032001c5648aa3091e1292003c019000e00bc10380a7053e) (q (ReplayFast.packedGroup 6 0x180408c8125003e0f8c13c854303c6023c4e78731053a049c22483c50a7a3cf4783891f0cf61a040f7852905f21d145c885bf01ca2e840e682ef0c2a184c5d284ff076a165c3578039063a0fdc08d83931db9007e19d8009003e37cc4e7401f8676008c0928449117e014c4e8844f0626078c39883c5123e007c047829d0a7a3cf434081ef0e8a2e442df8ba1000607344a782ef01aa184c2d080b4803f008c19d800700020be445f805313a2078c33a866d003e02cc4a78003002e037c76f80ed011604140aa401f80460cec025805313a222fc1a680cd0b7e026c12f8121053a049c070824102290026011833b00121da402988c311760fa4012801f113614c41888df31182020c2248521042e2d842f1865f0e261c5405682c705de0a7421d8d610d3e04cc36d873300c2085431383bf0c1e3e8402d40259be6008c45d888f013a0fa446083c50afa10bc39b84c9066e19c41b280d307de028200fc33b0006058c0a188c101063ba476f81050b8e02342288058802f000c17c8239029a03fc0a582bf023609cc0a881bc8013007c011802d00123cc44a583e903c6023c3988007008a006c2a1845312a200942248509078a3e1c00b860f121224ec08d85970191006e04780070002114400c80ef1b6e3c1c0388f9b0a52010c26d805d00360ebc79183e0808b008c02580a311c2022c58d84511e55002619d8023005a014c4e3895307d202cc026806107de011400480a31e9e14ac47b404d8046012c068866d1aca0abc277899a808b008c4a9822507de0d44273864500d6274c0408087042500b60118053061e0a74226802d138e254c1f480b306f2115c06a856700ee23dc04d809d07de139c49180bf05f20d540908e0b004e0f0a016c02301ee3cc43b98f3d129619ec33f867d0d02250c1f487330ce219dc3a28b910b7e013405188e1005a01e46ff87bd0482105c0698909015a0fbc640809b05f20114570404d8046252c02682410096045407080171be6254200bc4490a120f147c3860f1212005c49d404d844a0c7432285970ad6254200fc0230676007c1f183e904d63b642a189c7138a078c03d808f0e62000c4b8829d0ba614940288de101ee1dcc0e985910b2e3c1c34083970a521d1404b8b91049216fc061401f809a017c00f89c700a70d24049401f867602a40498923003e014c4e940a98692248c00f8df313a5007e011809d08920f1434e801f0e621cdc16485291aca19c429e80cf06ca0a7405680bc80bf0cec026805f1be61494057823500f602c405480d6815f0cec6f98525015e246c4e282ed0ba6074c0f187130e62158c30884c90b2e13bc14e87730d021d145c885bf018617cc1248451191902be19d8525015202bc490890b1f0e078c39840af8046113c189809d087e083c29480ad015e02c406bcc8d08a23292057c2bd02e20b5c12d405f867602bc02880538c8a150c04683ef0149014622780511326014c79e85bf0bfa0a72028c05f00a2244c4858f1f0cf23e1a057c16300f6017c02889131e7a162a028c0230c4a02741e287310e6e35943388f6900a20d9202fc0231332248404e805e815314342d7404d8006050c0b180a90126013403d85090b52162a026c04d13a502a60018143015e02a406b845101c6024c0b1805105c2016660a81f517d5014619d8059011e014206bc45301ae039e1f7801881af114c08d83ef000e378c2a440af9dd2000a049c63f04ca023608285c70009021e2948e1280bf008c79e8f1f053a19fc047867106c9016e127819080470cec0468093015e016c31280d7028e017c4068087004614f407b86450cf604e439988330af203960a18002811b016c06b808d011e2032046c33b028e017c06b80af0c8a217c2848451011a038e0128007197d02be19d814701ae37cc42f844900be142402d8225007a001c077880d1ed219ec34087330e8a183c0578b9080b7035c430834900b5035e6f980e30676017c0a3854b0e7619743988d6508920bac76a843701ca039c1a480871f3e2b4c06b882281cf0cec02f81470a961cec32e82eb1daa06fc40540e597423b7c40588250125038e0718855069221fc5d0884703c2205a071c81701ea09fc02d887f089e3cf4289829d05ce3b7c423405b84ca18fc02d40df8d86000a06bc003105d01c6038833c815f165c23b407f867601fa030c3ef015d012603080488193052c11e40c3857a1782018c39f0061030619d8160817b0fbc78540bb8676241a05cc33b111102de19d8904816b0cec47a40b186760922055c33b0f11028e19d8246813f0cec0ad409583ce0ae2043c08706260c144304087901a0c1c40c404f820a0af402740858676049446a88d308960bac04f800b113901f620a810503b600a4322800480570fbc0038451000232645ab808b036e01c42fc84c306ed002e1f78543016e002c014c02911aa0c2c4d64029889600a417588d3092226aa014c44b082a076c07e835709e222c2005c3ef016e03f419d81250a862e842c880030a4a118c0e9802b072e1ad435b8d651ac21ccc41288d50052234c2258fe90c5618442df85290b2e0c74005809680770fbc01d407b8b163cf40e8406b87de3e2202dc105012605b4002404f80261712022c0691eb100ee2968f0a80733f2476b8120805f001c04a82bd057600bc005849a805f04f400380bf0a86) (ReplayFast.packedGroup 5 0x127c08d812307ae008a01dc015003204f476c84530a8617b42f38035053a00ec15e81b30052005c036403b806204f40348e6d0825005600c813d0062000400a8351009d005600c80310002004400a82610afd00de33686711aca1aec4128f9f06420bac4554021800a0fbc00040198002150427384df09b215a400c83ef08a6018c2f285f100420164792805318dd008600980170276014c03e8f15004100660008541072a0e442a18019002e0cb414e8165010900661c884530be20e541e1839108a617ac1ca832d020a15fc06e805080030004022803d006e00fc228803b1b6e006201fc03d006e001c22985e5007e0f0c12f80a6807f36cc04a4037807e11440318db3006d00fe01f8055003100f602d8451009600f202dc00700e90166186802080ab15741b9401d80ca0072029c0a301be02c2028c4df09b215a42e58397075e111a00dc93f1312006c453404d97ee0ba465d404b800e11440388bb50bf1008e0628022808b09ac01140438096008a016c65b004500ae19d8edc804b0cec725401f86763d1a00dcf310045005e1f48022801f034c01140058676008c004800f000a0494012801b002e007c015854308a600b404789f10d7e24e2016c3f9001a15741b0402b867611441f780190002001c0528db70a4a3e6c03881d30086140a00dc33b004604940128005001e0c14016845107de0064077802b0076006c14089688077008c025845100320a741b982f08057008c1f7804b08a20064007802b06760fbc0028241053a006c6f989f0805b008c19d8005001e150c01689f108e2259a016c02306760bac18283210d6a35940f1882512d20a74059828509de07ba012c33b00460014007802d0a86009401d807906461ad435b86bb03c61ccc33889f112d20bac05980ca8077008c05d80ab02ba02da016c02308a20fbc003804b01162caa012c02306760824002800f0a86009402a86c70d7e1ad40f189f0804b000c0b2858a803f0c1414e85870181003e011833b024a001446f8df311ba1afc44b82f91ea61aec35c86710cee007c13680070096034c04d812101c2045c08980ef001d007e011833b024a37cc46e8449003e1afc44b823f09fe2c342cb800511be3d4c35a8d6107de00941a1802d053a13bc01d8335095e0b92016c33b07de0494224823f09fe2c342cb8ba51ea61ad46b082f905d613c422584dd03de18ac2df80e5174214a418e80391e6e028c08d809e804b3d4c35c867705620094209829d01c2046c1dc84ed0225009619d807700e6365405c401f86760c1c1808098800b0cec31f82650692041403780048013008c19d8009117e014c4e8844f0626))) (q (ReplayFast.packedGroup 4 0xc02280430016003c0b3800c801f0104592400d9bc60d1c19e845d001a3f3a005c045078615741c7804d0539000e76c8001000a00240018345066a003c0aa8dbb00160bd45d08e5f1b8216e43188f1103ee00e2005c00100120014001800f02aa0e3c6dd8335053a0d1476c84530016005c00a80591e9e1cbc2a8400f801200140008003066a0a741a28ed908a6150c08d811d01da101c012800f0016005c637801501620e4c015400b8a860214005833f0035003e273838d0bca011c015807e8007000c0088003003a3b64229854306860b9414e8105020616445d080db01ba154400c846706a6031c05f856f1c26007c03b8013006e14a47c982cf0242026c007801700360cfc17382ad11a900662b4805d075e019a001c4e709be13641cd856900322c5405880a300a60b84001401989b2137c2b484530bd617941c68195080e01440824015830e0f0c1c780590bbe31bc0cf8cbd17ee32ec62b8cb3198201247824001801200140008019004200c400a803b005a0d44011402d806204f403482a31cda14e4058849e8047002414e8005004200ec00a8019006204f403480771db2150c0008187004606ac0cf8165005a00ce00b8084805b0c8c35d8671197a00b45fb808918ae32ac0078057012203e4079812d094e3a64019827c8047) (q (ReplayFast.packedGroup 2 0x23ea003c00508a20fbc003804b01b21522002c45101cd000e0008009000a150c2298ed90006001c2f385f1001600d414e8165001a0e3c0198058801b00d414e8543005e009c00b80288017001c1a284530be200742f385ed000e002c03581031c160374208400b871e376c02782bd0652109a001c001000a) (ReplayFast.packedGroup 0 0x2000c00280070732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21888 : (runProg 6 (evenMask 217) (s21888,get4 s21888 0) p21888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h64 h72 h76 h78 h79 h80 h96 h102 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u112 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u96 96)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s21888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1144,Z5968,Z1144,Z1144⟩,⟨(R u109 Z2122 109),Z7354,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z177,(R Z5196 u79 79),Z177,Z177⟩,⟨Z1374,(R Z6484 u24 24),Z1374,Z1374⟩,⟨(R u49 Z2527 49),(R Z7652 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3465⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5384 u102 102),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),(R Z6778 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2736,Z7770,Z2736,Z2736⟩,Z3797⟩,⟨⟨Z985,Z5615,Z985,Z985⟩,⟨Z1835,(R Z7017 u108 108),Z1835,Z1835⟩,Z2888,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4797 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R Z6060 u28 28),Z1181,Z1181⟩,⟨Z2229,(R Z7381 u108 108),Z2229,Z2229⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z268 u14 14),(R Z5235 u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1400,Z6548,Z1400,Z1400⟩,⟨(R u49 Z2576 49),(R Z7678 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3540⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z5462 u96 96),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6829 u28 28),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2782,(R Z7797 u108 108),Z2782,Z2782⟩,Z3848⟩,⟨⟨Z1022,Z5668,Z1022,Z1022⟩,⟨(R Z1866 u108 108),Z7137,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2970 u42 42) u60 60),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4829 u72 72) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z6272,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u109 Z2322 109),Z7537,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u112 Z3298 112)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5266 u79 79) u96 96),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z6632 u108 108),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u113 Z2614 113),(R Z7709 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩,⟨⟨Z897,Z5517,Z897,Z897⟩,⟨(R Z1736 u42 42),Z6851,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u103 Z2823 103),(R Z7828 u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3882⟩,⟨⟨Z1040,(R (R Z5719 u96 96) u102 102),Z1040,Z1040⟩,⟨Z1947,(R (R Z7247 u28 28) u64 64),Z1947,Z1947⟩,Z3012,(R (R Z4519 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4858 u72 72) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1330 u28 28),Z6420,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u113 Z2508 113),(R Z7616 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨Z459,(R Z5329 u96 96),Z459,Z459⟩,⟨(R u93 Z1497 93),(R Z6719 u24 24),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2669 124),(R Z7741 u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3691⟩,⟨⟨Z941,Z5573,Z941,Z941⟩,⟨Z1819,Z6876,Z1819,Z1819⟩,(R (R Z2865 u24 24) u64 64),(R Z4198 u79 79)⟩,⟨⟨(R Z1119 u24 24),(R Z5803 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z7323,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u124 Z3080 124),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4770 u72 72) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z5988 u28 28),Z1148,Z1148⟩,⟨(R u106 Z2172 106),Z7362,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z191 u76 76),(R Z5204 u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1380,(R Z6500 u28 28),Z1380,Z1380⟩,⟨(R u49 Z2532 49),(R (R Z7660 u24 24) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5420 u96 96),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),(R Z6805 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2748,(R Z7776 u108 108),Z2748,Z2748⟩,Z3813⟩,⟨⟨Z992,(R Z5624 u102 102),Z992,Z992⟩,⟨Z1840,(R Z7030 u64 64),Z1840,Z1840⟩,(R u49 Z2895 49),Z4297⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4807 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z6124 u24 24),Z1193,Z1193⟩,⟨(R (R Z2237 u108 108) u111 111),Z7390,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z290 78),(R Z5243 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1404,(R Z6568 u64 64),Z1404,Z1404⟩,⟨(R u49 Z2586 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3575⟩,⟨⟨(R Z747 u16 16),Z5471,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6833 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2787,(R Z7801 u108 108),Z2787,Z2787⟩,Z3857⟩,⟨⟨Z1026,(R Z5676 u102 102),Z1026,Z1026⟩,⟨(R Z1870 u108 108),Z7158,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z2976 124),Z4463⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4837 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z6356 u24 24),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u45 Z2337 45),Z7544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 (R u112 Z3307 112) 124)⟩,⟨⟨Z366,(R Z5273 u79 79),Z366,Z366⟩,⟨(R u29 Z1474 29),Z6656,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2628,(R (R Z7716 u28 28) u108 108),Z2628,Z2628⟩,Z3639⟩,⟨⟨Z908,(R Z5532 u96 96),Z908,Z908⟩,⟨(R Z1786 u39 39),Z6857,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u103 Z2830 103),Z7833,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u29 Z1057 29),(R Z5739 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2006 103),Z7266,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u124 Z3028 124),(R Z4539 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4866 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1347,Z6436,Z1347,Z1347⟩,⟨(R u113 Z2512 113),(R Z7632 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3380⟩,⟨⟨(R u78 Z502 78),Z5351,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1502 29),(R Z6736 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2677,Z7746,Z2677,Z2677⟩,Z3735⟩,⟨⟨Z958,Z5583,Z958,Z958⟩,⟨Z1823,(R Z6889 u24 24),Z1823,Z1823⟩,Z2872,(R (R Z4209 u79 79) u96 96)⟩,⟨⟨Z1128,(R Z5813 u102 102),Z1128,Z1128⟩,⟨Z2046,(R Z7334 u24 24),Z2046,Z2046⟩,(R u124 Z3087 124),Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4775 u72 72) u79 79) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z6004 u108 108),Z1167,Z1167⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z7370 u108 108),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z5212 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1389,(R Z6516 u28 28),Z1389,Z1389⟩,⟨(R u113 Z2552 113),(R Z7665 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨(R u12 Z580 12),Z5441,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1568 29),Z6813,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2754,(R (R Z7781 u64 64) u108 108),Z2754,Z2754⟩,Z3825⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5653 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1850,Z7059,Z1850,Z1850⟩,(R u113 Z2933 113),Z4353⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4814 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z6184,Z1197,Z1197⟩,⟨(R u12 Z2251 12),Z7496,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3255⟩,⟨⟨Z305,(R (R Z5249 u79 79) u102 102),Z305,Z305⟩,⟨Z1409,Z6588,Z1409,Z1409⟩,⟨(R u49 Z2590 49),(R (R Z7696 u28 28) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5495,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6841 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2796,Z7806,Z2796,Z2796⟩,Z3873⟩,⟨⟨Z1030,Z5696,Z1030,Z1030⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7180,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 (R u106 Z2984 106) 124),Z4473⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4843 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u112 (R u80 Z2481 80) 112),Z7552,(R u112 (R u80 Z2481 80) 112),(R u112 (R u80 Z2481 80) 112)⟩,Z3325⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5281 u79 79) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),(R Z6672 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2651,(R (R Z7726 u28 28) u64 64),Z2651,Z2651⟩,Z3645⟩,⟨⟨Z924,(R Z5540 u96 96),Z924,Z924⟩,⟨(R u103 Z1796 103),(R Z6863 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2835,(R Z7842 u64 64),Z2835,Z2835⟩,(R Z4011 u72 72)⟩,⟨⟨(R u93 Z1082 93),(R Z5749 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2015 103),Z7278,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z3032 124),(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4874 u72 72) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R (R Z6452 u24 24) u28 28),Z1353,Z1353⟩,⟨(R u113 Z2517 113),(R (R (R Z7636 u24 24) u28 28) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨(R u12 Z513 12),(R Z5363 u96 96),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1509 29),Z6759,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2705,(R Z7752 u108 108),Z2705,Z2705⟩,Z3763⟩,⟨⟨Z967,(R (R Z5599 u96 96) u102 102),Z967,Z967⟩,⟨Z1827,Z6951,Z1827,Z1827⟩,Z2877,(R Z4215 u79 79)⟩,⟨⟨Z1135,Z5871,Z1135,Z1135⟩,⟨(R u103 Z2062 103),(R (R Z7342 u24 24) u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u124 Z3096 124),(R Z4599 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4783 u72 72) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1173 u24 24),Z6024,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2198,Z7375,Z2198,Z2198⟩,Z3195⟩,⟨⟨(R Z244 u77 77),(R Z5220 u79 79),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1393,(R (R Z6532 u28 28) u64 64),Z1393,Z1393⟩,⟨(R u113 Z2556 113),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3527⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5454 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R Z6820 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2773,(R Z7790 u64 64),Z2773,Z2773⟩,Z3830⟩,⟨⟨Z1018,(R Z5661 u96 96),Z1018,Z1018⟩,⟨Z1857,(R Z7110 u24 24),Z1857,Z1857⟩,Z2953,(R Z4387 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4822 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1228,(R Z6232 u64 64),Z1228,Z1228⟩,⟨(R u45 Z2301 45),(R (R Z7521 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z323 u39 39),(R (R Z5258 u79 79) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1441,Z6608,Z1441,Z1441⟩,⟨(R u113 Z2604 113),(R (R Z7704 u28 28) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5505,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1724,(R Z6847 u64 64),Z1724,Z1724⟩,⟨Z2817,(R Z7821 u108 108),Z2817,Z2817⟩,Z3878⟩,⟨⟨Z1035,(R Z5711 u96 96),Z1035,Z1035⟩,⟨Z1937,(R (R Z7231 u24 24) u108 108),Z1937,Z1937⟩,(R u124 (R u106 Z2988 106) 124),Z4507⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R Z6400 u64 64),Z1307,Z1307⟩,⟨(R u49 Z2499 49),(R Z7582 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3335⟩,⟨⟨(R u65 Z440 65),(R Z5301 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z6700 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2662 124),(R Z7734 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3656⟩,⟨⟨Z932,Z5549,Z932,Z932⟩,⟨(R u103 Z1808 103),Z6869,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2846,(R Z4026 u72 72)⟩,⟨⟨Z1095,Z5778,Z1095,Z1095⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7313 u108 108),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z3042,Z4567⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4893 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1357,(R (R Z6468 u24 24) u108 108),Z1357,Z1357⟩,⟨(R u49 Z2523 49),(R Z7643 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩,⟨⟨(R u12 Z522 12),Z5376,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6768 u28 28),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2719 113),(R Z7758 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3771⟩,⟨⟨Z980,(R Z5607 u96 96),Z980,Z980⟩,⟨Z1831,(R (R Z6991 u28 28) u64 64),Z1831,Z1831⟩,Z2881,(R Z4230 u79 79)⟩,⟨⟨Z1139,Z5942,Z1139,Z1139⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7346 u28 28) u108 108),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u124 (R Z3103 u108 108) 124),Z4678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1145,Z5976,Z1145,Z1145⟩,⟨(R u109 Z2128 109),(R Z7355 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5197 u79 79) u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1375,(R Z6488 u24 24),Z1375,Z1375⟩,⟨(R u49 Z2529 49),(R (R Z7653 u24 24) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5406,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z6795 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2737,Z7771,Z2737,Z2737⟩,Z3799⟩,⟨⟨Z986,Z5616,Z986,Z986⟩,⟨Z1836,(R Z7020 u108 108),Z1836,Z1836⟩,Z2889,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4800 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1183,Z6080,Z1183,Z1183⟩,⟨Z2230,(R (R Z7382 u64 64) u108 108),Z2230,Z2230⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z269 u14 14),(R (R Z5236 u79 79) u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1401,Z6552,Z1401,Z1401⟩,⟨(R u49 Z2577 49),(R Z7680 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3564⟩,⟨⟨Z742,(R Z5463 u96 96),Z742,Z742⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6830 u28 28),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R Z2783 u102 102),(R Z7798 u108 108),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3852⟩,⟨⟨Z1023,Z5670,Z1023,Z1023⟩,⟨Z1867,Z7147,Z1867,Z1867⟩,(R (R Z2972 u42 42) u60 60),Z4429⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4832 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1250 u72 72),(R Z6291 u64 64),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u109 Z2323 109),(R Z7539 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3301 124)⟩,⟨⟨Z354,(R (R Z5267 u79 79) u96 96),Z354,Z354⟩,⟨(R u29 Z1468 29),(R Z6640 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2615 113),(R Z7710 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3633⟩,⟨⟨Z905,(R Z5521 u96 96),Z905,Z905⟩,⟨(R u106 Z1752 106),Z6854,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u103 Z2827 103),(R (R Z7829 u64 64) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3883⟩,⟨⟨Z1041,(R (R Z5721 u96 96) u102 102),Z1041,Z1041⟩,⟨Z1948,Z7249,Z1948,Z1948⟩,Z3018,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4859 u72 72) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1335,(R Z6424 u108 108),Z1335,Z1335⟩,⟨(R u113 Z2509 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨(R u78 Z491 78),Z5330,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6729,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u124 Z2671 124),Z7742,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3721⟩,⟨⟨Z945,Z5575,Z945,Z945⟩,⟨Z1820,(R Z6877 u64 64),Z1820,Z1820⟩,(R (R Z2866 u24 24) u64 64),(R Z4199 u79 79)⟩,⟨⟨(R Z1121 u24 24),(R Z5805 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2030,Z7324,Z2030,Z2030⟩,(R u124 Z3082 124),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4772 u72 72) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,Z5992,Z1160,Z1160⟩,⟨(R u106 Z2182 106),Z7364,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z5206 u79 79),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1381 u28 28),(R Z6504 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2549 113),(R Z7661 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨(R u12 Z567 12),(R Z5432 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1565 29),(R Z6807 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2749,(R Z7777 u108 108),Z2749,Z2749⟩,Z3818⟩,⟨⟨Z993,Z5639,Z993,Z993⟩,⟨Z1845,(R Z7056 u24 24),Z1845,Z1845⟩,(R u49 Z2908 49),Z4310⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4809 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,(R Z6128 u28 28),Z1194,Z1194⟩,⟨(R (R Z2238 u108 108) u111 111),Z7395,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5245 u79 79),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1406,Z6572,Z1406,Z1406⟩,⟨(R u49 Z2587 49),(R Z7689 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3578⟩,⟨⟨(R Z748 u16 16),Z5472,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6838 u28 28) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2789,(R (R Z7802 u64 64) u108 108),Z2789,Z2789⟩,Z3861⟩,⟨⟨Z1027,(R Z5678 u102 102),Z1027,Z1027⟩,⟨Z1871,Z7165,Z1871,Z1871⟩,Z2979,Z4466⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4838 u72 72) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R Z6360 u28 28),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2394 45),(R Z7545 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5275 u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),Z6660,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2647,(R (R (R Z7717 u28 28) u64 64) u108 108),Z2647,Z2647⟩,Z3641⟩,⟨⟨Z920,(R (R Z5533 u96 96) u102 102),Z920,Z920⟩,⟨(R Z1787 u39 39),Z6858,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2831,Z7834,Z2831,Z2831⟩,(R (R Z3983 u72 72) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R Z5741 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2009 103),(R Z7271 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3029 124),(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4867 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,Z6440,Z1348,Z1348⟩,⟨(R u113 Z2514 113),(R (R Z7633 u24 24) u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3385⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z5352 u96 96),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u29 Z1504 29),(R Z6752 u24 24),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2681,(R Z7748 u108 108),Z2681,Z2681⟩,Z3738⟩,⟨⟨Z959,Z5588,Z959,Z959⟩,⟨Z1824,(R Z6920 u24 24),Z1824,Z1824⟩,Z2873,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z1132,Z5858,Z1132,Z1132⟩,⟨Z2049,(R Z7335 u24 24),Z2049,Z2049⟩,(R u124 Z3089 124),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4778 u72 72) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),Z6008,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z7371,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5213 u79 79) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1390,(R Z6520 u28 28),Z1390,Z1390⟩,⟨(R u113 Z2553 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3505⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5443 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1569 29),(R Z6817 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2759,Z7785,Z2759,Z2759⟩,Z3826⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5654 u96 96) u102 102),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1851,(R Z7061 u108 108),Z1851,Z1851⟩,(R u113 Z2934 113),Z4363⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4815 u72 72) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1198,(R Z6188 u24 24),Z1198,Z1198⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R Z7504 u24 24),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,(R Z3258 u111 111)⟩,⟨⟨Z308,(R Z5254 u79 79),Z308,Z308⟩,⟨Z1410,Z6592,Z1410,Z1410⟩,⟨(R u49 Z2591 49),(R Z7697 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5497,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2802,Z7810,Z2802,Z2802⟩,Z3874⟩,⟨⟨Z1032,Z5703,Z1032,Z1032⟩,⟨(R u109 Z1917 109),(R Z7187 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z2985 124),(R Z4479 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4845 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z6388,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),Z7559,(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112)⟩,Z3326⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5283 u79 79) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z6684,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2652 u60 60),(R (R Z7729 u28 28) u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3647⟩,⟨⟨Z927,(R Z5541 u96 96),Z927,Z927⟩,⟨(R u103 Z1797 103),(R Z6864 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2840,Z7844,Z2840,Z2840⟩,(R Z4012 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z5752 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2016 103),Z7285,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3033 124),(R Z4555 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4875 u72 72) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,(R Z6456 u24 24),Z1354,Z1354⟩,⟨(R u113 Z2519 113),(R (R Z7637 u24 24) u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3397⟩,⟨⟨(R u12 Z516 12),(R Z5367 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1531 93),(R Z6763 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2708 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩,⟨⟨Z968,(R Z5602 u96 96),Z968,Z968⟩,⟨Z1828,(R (R Z6971 u24 24) u28 28),Z1828,Z1828⟩,Z2878,(R Z4216 u79 79)⟩,⟨⟨Z1136,Z5874,Z1136,Z1136⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7343 u28 28),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R u124 (R Z3099 u108 108) 124),(R Z4607 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4786 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,(R Z6028 u64 64),Z1175,Z1175⟩,⟨Z2199,(R Z7376 u64 64),Z2199,Z2199⟩,(R Z3205 u110 110)⟩,⟨⟨Z247,(R (R Z5224 u79 79) u96 96),Z247,Z247⟩,⟨Z1394,Z6536,Z1394,Z1394⟩,⟨(R u113 Z2557 113),(R Z7673 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3528⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5455 u96 96) u102 102),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z6821 u24 24),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2775,Z7792,Z2775,Z2775⟩,Z3842⟩,⟨⟨Z1019,(R Z5662 u96 96),Z1019,Z1019⟩,⟨Z1860,(R (R Z7117 u24 24) u64 64),Z1860,Z1860⟩,Z2964,Z4398⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4824 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1231,Z6244,Z1231,Z1231⟩,⟨(R u45 Z2303 45),Z7523,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z325 u39 39),(R (R (R Z5259 u79 79) u96 96) u102 102),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u124 Z1443 124),Z6616,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2605 113),(R (R Z7705 u28 28) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5510 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u42 42),Z6848,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2820,(R (R Z7822 u64 64) u108 108),Z2820,Z2820⟩,Z3879⟩,⟨⟨Z1037,(R Z5713 u96 96),Z1037,Z1037⟩,⟨Z1940,(R Z7236 u24 24),Z1940,Z1940⟩,Z2990,(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4853 u72 72) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R Z6404 u24 24),Z1316,Z1316⟩,⟨(R u49 Z2505 49),(R (R Z7587 u28 28) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨(R u65 Z446 65),(R Z5302 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z6708 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2663 124),Z7735,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3672⟩,⟨⟨Z933,Z5550,Z933,Z933⟩,⟨(R u103 Z1809 103),Z6872,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2852,(R Z4035 u72 72)⟩,⟨⟨Z1114,Z5784,Z1114,Z1114⟩,⟨(R (R u103 Z2025 103) u111 111),Z7317,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z3044,Z4568⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4899 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1358,(R Z6472 u24 24),Z1358,Z1358⟩,⟨(R u49 Z2524 49),(R Z7644 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨Z531,Z5378,Z531,Z531⟩,⟨(R u93 Z1535 93),Z6770,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2720 113),Z7761,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩,⟨⟨Z981,(R Z5608 u102 102),Z981,Z981⟩,⟨Z1832,(R Z6994 u108 108),Z1832,Z1832⟩,Z2884,(R Z4238 u79 79)⟩,⟨⟨Z1140,Z5946,Z1140,Z1140⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7347 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u124 (R Z3104 u108 108) 124),Z4686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4731,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,Z5980,Z1146,Z1146⟩,⟨(R u106 Z2170 106),Z7360,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z5198 u79 79),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1376,(R (R Z6492 u24 24) u64 64),Z1376,Z1376⟩,⟨(R u49 Z2530 49),(R Z7658 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5413,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1556 29),Z6798,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2742,Z7774,Z2742,Z2742⟩,Z3800⟩,⟨⟨Z988,(R Z5619 u102 102),Z988,Z988⟩,⟨Z1837,(R (R Z7021 u64 64) u108 108),Z1837,Z1837⟩,Z2891,(R Z4270 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4802 u72 72) u96 96),Z35,Z35⟩,⟨Z1184,Z6084,Z1184,Z1184⟩,⟨Z2235,Z7386,Z2235,Z2235⟩,Z3211⟩,⟨⟨Z270,(R Z5237 u79 79),Z270,Z270⟩,⟨Z1402,Z6560,Z1402,Z1402⟩,⟨(R u49 Z2578 49),(R (R Z7681 u24 24) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩,⟨⟨(R Z745 u16 16),(R Z5464 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z6831 u28 28),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R Z2784 u102 102),(R Z7799 u108 108),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3854⟩,⟨⟨Z1024,Z5671,Z1024,Z1024⟩,⟨(R Z1868 u108 108),Z7150,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2973 124),Z4446⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4834 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z6292 u64 64),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u109 Z2325 109),Z7540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 (R u112 Z3302 112) 124)⟩,⟨⟨Z357,(R (R Z5268 u79 79) u102 102),Z357,Z357⟩,⟨(R u29 Z1469 29),(R Z6648 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2616 113),(R (R Z7711 u28 28) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩,⟨⟨Z906,Z5528,Z906,Z906⟩,⟨(R u106 Z1753 106),(R Z6855 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2828,(R Z7830 u108 108),Z2828,Z2828⟩,Z3885⟩,⟨⟨(R u29 Z1044 29),(R (R Z5723 u96 96) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,(R Z7256 u64 64),Z1950,Z1950⟩,(R Z3023 u60 60),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4862 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,Z6428,Z1341,Z1341⟩,⟨(R u113 Z2510 113),Z7618,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z5340,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1500,(R Z6730 u64 64),Z1500,Z1500⟩,⟨(R u124 Z2672 124),Z7743,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3729⟩,⟨⟨Z953,Z5576,Z953,Z953⟩,⟨Z1821,(R Z6882 u64 64),Z1821,Z1821⟩,Z2867,(R Z4202 u79 79)⟩,⟨⟨Z1122,(R Z5806 u102 102),Z1122,Z1122⟩,⟨Z2042,(R Z7331 u64 64),Z2042,Z2042⟩,(R u124 Z3083 124),Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4773 u72 72) u79 79) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z5996,Z1161,Z1161⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z7367,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,Z3158⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z5207 u79 79),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1383 u28 28),(R (R Z6508 u28 28) u108 108),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2550 113),(R Z7662 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨(R u12 Z569 12),Z5433,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1566 29),Z6809,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2750,(R Z7779 u108 108),Z2750,Z2750⟩,Z3821⟩,⟨⟨Z999,Z5648,Z999,Z999⟩,⟨Z1847,(R Z7057 u28 28),Z1847,Z1847⟩,(R u113 Z2921 113),Z4329⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4811 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,Z6148,Z1195,Z1195⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7490 u28 28),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3242⟩,⟨⟨Z300,(R (R Z5247 u79 79) u96 96),Z300,Z300⟩,⟨Z1407,(R Z6576 u108 108),Z1407,Z1407⟩,⟨(R u49 Z2588 49),(R (R Z7690 u28 28) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5475 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6839,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2791,Z7803,Z2791,Z2791⟩,Z3866⟩,⟨⟨Z1028,(R Z5679 u102 102),Z1028,Z1028⟩,⟨(R u45 Z1879 45),(R Z7176 u24 24),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u106 Z2982 106),(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4839 u72 72),Z88,Z88⟩,⟨(R u93 Z1281 93),Z6368,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2395 45),(R Z7550 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R Z375 u16 16),(R Z5276 u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1483 29),Z6664,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2649 u60 60),(R (R Z7722 u28 28) u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3642⟩,⟨⟨Z921,(R Z5536 u96 96),Z921,Z921⟩,⟨(R Z1788 u39 39),Z6861,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2832 103),Z7835,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u93 Z1076 93),(R Z5742 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2010 103),(R Z7276 u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z3030 124),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4870 u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,Z6444,Z1349,Z1349⟩,⟨(R u113 Z2515 113),(R (R Z7634 u24 24) u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3392⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z5353,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u29 Z1505 29),(R Z6753 u28 28),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2682 49),(R Z7749 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩,⟨⟨Z960,Z5594,Z960,Z960⟩,⟨Z1825,Z6924,Z1825,Z1825⟩,Z2875,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z1133,Z5859,Z1133,Z1133⟩,⟨(R Z2053 u39 39),(R (R Z7336 u24 24) u108 108),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u124 Z3091 124),(R Z4597 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4780 u72 72) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),Z6012,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2189,Z7372,Z2189,Z2189⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z5216 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,(R Z6524 u28 28),Z1391,Z1391⟩,⟨(R u113 Z2554 113),(R (R Z7667 u24 24) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3506⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5444,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6818 u24 24) u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2764,(R Z7786 u64 64),Z2764,Z2764⟩,Z3827⟩,⟨⟨Z1016,(R Z5657 u96 96),Z1016,Z1016⟩,⟨Z1854,Z7087,Z1854,Z1854⟩,Z2942,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4817 u72 72) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,(R Z6192 u28 28),Z1199,Z1199⟩,⟨(R u45 Z2297 45),(R Z7514 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3260 u111 111)⟩,⟨⟨Z314,(R Z5256 u79 79),Z314,Z314⟩,⟨Z1411,(R Z6600 u64 64),Z1411,Z1411⟩,⟨(R u113 Z2602 113),(R (R Z7698 u28 28) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6843,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2809,(R Z7818 u108 108),Z2809,Z2809⟩,Z3875⟩,⟨⟨Z1033,Z5704,Z1033,Z1033⟩,⟨Z1927,Z7207,Z1927,Z1927⟩,(R u124 (R u106 Z2986 106) 124),Z4490⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4847 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z6392,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2490 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨(R u1 Z420 1),(R (R Z5284 u79 79) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),(R Z6688 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2653 u60 60),(R (R Z7731 u28 28) u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3649⟩,⟨⟨Z929,(R Z5542 u102 102),Z929,Z929⟩,⟨(R u103 Z1798 103),(R Z6867 u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2841,Z7846,Z2841,Z2841⟩,(R (R Z4015 u72 72) u102 102)⟩,⟨⟨(R u93 Z1088 93),(R Z5760 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2019 103),Z7311,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3034 124),(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4890 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z6460 u24 24),Z1355,Z1355⟩,⟨(R u113 Z2521 113),(R (R Z7639 u24 24) u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩,⟨⟨(R u12 Z518 12),(R Z5369 u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6766,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2713 113),Z7756,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3767⟩,⟨⟨Z969,(R Z5604 u96 96),Z969,Z969⟩,⟨Z1829,(R Z6974 u24 24),Z1829,Z1829⟩,Z2879,(R (R Z4218 u79 79) u102 102)⟩,⟨⟨Z1137,(R Z5906 u24 24),Z1137,Z1137⟩,⟨(R u112 Z2073 112),(R Z7344 u28 28),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u124 (R Z3101 u108 108) 124),(R Z4619 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4788 u72 72) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,Z6052,Z1179,Z1179⟩,⟨Z2209,(R Z7377 u108 108),Z2209,Z2209⟩,Z3206⟩,⟨⟨Z263,(R (R Z5226 u79 79) u102 102),Z263,Z263⟩,⟨Z1395,Z6540,Z1395,Z1395⟩,⟨(R u113 Z2558 113),(R Z7674 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3531⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5458 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z6822 u24 24) u108 108),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2778,Z7794,Z2778,Z2778⟩,Z3843⟩,⟨⟨Z1020,(R Z5663 u102 102),Z1020,Z1020⟩,⟨Z1863,(R (R Z7127 u28 28) u64 64),Z1863,Z1863⟩,(R (R Z2967 u42 42) u60 60),Z4407⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4826 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1234,(R Z6248 u24 24),Z1234,Z1234⟩,⟨(R u45 Z2304 45),Z7531,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u103 Z342 103),(R (R Z5262 u79 79) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u124 Z1448 124),Z6620,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2612 113),(R Z7706 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩,⟨⟨Z883,Z5511,Z883,Z883⟩,⟨(R Z1734 u42 42),(R Z6849 u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2821 103),(R Z7825 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3880⟩,⟨⟨Z1038,(R Z5715 u96 96),Z1038,Z1038⟩,⟨Z1943,(R (R Z7237 u24 24) u64 64),Z1943,Z1943⟩,(R u106 Z2991 106),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4855 u72 72) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R Z6408 u28 28),Z1327,Z1327⟩,⟨(R u113 Z2506 113),(R Z7604 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨(R u65 Z447 65),(R Z5308 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),(R Z6712 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2665 124),Z7739,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3675⟩,⟨⟨Z934,(R Z5553 u102 102),Z934,Z934⟩,⟨Z1815,(R Z6873 u64 64),Z1815,Z1815⟩,(R Z2863 u24 24),(R Z4043 u72 72)⟩,⟨⟨(R Z1117 u24 24),Z5785,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u103 Z2027 103) u111 111),Z7318,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z3051,Z4574⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4900 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1359,(R Z6476 u24 24),Z1359,Z1359⟩,⟨(R u49 Z2525 49),(R (R Z7645 u24 24) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩,⟨⟨Z554,Z5380,Z554,Z554⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6771,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2731,(R Z7762 u64 64),Z2731,Z2731⟩,Z3793⟩,⟨⟨Z983,Z5611,Z983,Z983⟩,⟨Z1833,(R Z7009 u108 108),Z1833,Z1833⟩,Z2885,(R Z4239 u79 79)⟩,⟨⟨Z1142,Z5956,Z1142,Z1142⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7351 u28 28),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3105,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4768 u72 72) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,(R Z5984 u24 24),Z1147,Z1147⟩,⟨(R u106 Z2171 106),(R Z7361 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z190 u72 72),(R (R Z5199 u79 79) u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1378,(R Z6496 u28 28),Z1378,Z1378⟩,⟨(R u49 Z2531 49),(R (R Z7659 u24 24) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩,⟨⟨(R Z562 u76 76),Z5414,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),Z6801,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2743,(R Z7775 u64 64),Z2743,Z2743⟩,Z3801⟩,⟨⟨Z989,(R Z5621 u102 102),Z989,Z989⟩,⟨Z1838,Z7029,Z1838,Z1838⟩,Z2893,Z4274⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4804 u72 72) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1191,Z6120,Z1191,Z1191⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7387 u64 64),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z281 78),(R (R Z5238 u79 79) u102 102),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1403,Z6564,Z1403,Z1403⟩,⟨(R u49 Z2579 49),(R (R Z7684 u24 24) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩,⟨⟨(R Z746 u16 16),Z5469,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6832 u28 28) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2786 u102 102),(R Z7800 u108 108),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3855⟩,⟨⟨Z1025,(R Z5674 u102 102),Z1025,Z1025⟩,⟨(R Z1869 u108 108),(R Z7156 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 (R u106 Z2975 106) 124),Z4462⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4836 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z6352,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z7543,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,(R u112 Z3304 112)⟩,⟨⟨Z360,(R Z5271 u79 79),Z360,Z360⟩,⟨(R u29 Z1470 29),(R (R Z6652 u64 64) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2617 113),(R (R Z7712 u28 28) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩,⟨⟨Z907,Z5531,Z907,Z907⟩,⟨(R Z1761 u102 102),(R Z6856 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u103 Z2829 103),(R (R Z7831 u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3886⟩,⟨⟨(R u29 Z1051 29),(R (R Z5724 u96 96) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2004 103),(R Z7265 u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u124 Z3026 124),(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4864 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1344,Z6432,Z1344,Z1344⟩,⟨(R u113 Z2511 113),Z7625,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩,⟨⟨(R u106 Z495 106),Z5342,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1501 29),Z6732,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2674 124),Z7745,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3733⟩,⟨⟨Z957,Z5582,Z957,Z957⟩,⟨Z1822,(R Z6883 u64 64),Z1822,Z1822⟩,Z2871,(R Z4206 u79 79)⟩,⟨⟨Z1124,(R Z5812 u102 102),Z1124,Z1124⟩,⟨Z2043,(R (R Z7332 u24 24) u28 28),Z2043,Z2043⟩,(R u124 Z3085 124),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4774 u72 72) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,Z6000,Z1164,Z1164⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z7369 u64 64),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,(R Z3179 u64 64)⟩,⟨⟨Z194,(R (R Z5211 u79 79) u96 96),Z194,Z194⟩,⟨Z1388,(R Z6512 u28 28),Z1388,Z1388⟩,⟨(R u113 Z2551 113),(R Z7663 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨(R u12 Z574 12),Z5439,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),Z6810,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2751,(R Z7780 u108 108),Z2751,Z2751⟩,Z3823⟩,⟨⟨Z1005,Z5649,Z1005,Z1005⟩,⟨Z1848,Z7058,Z1848,Z1848⟩,(R u113 Z2927 113),Z4332⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4813 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1196,(R Z6168 u64 64),Z1196,Z1196⟩,⟨(R Z2241 u111 111),Z7493,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3246⟩,⟨⟨Z302,(R Z5248 u79 79),Z302,Z302⟩,⟨Z1408,Z6580,Z1408,Z1408⟩,⟨(R u49 Z2589 49),(R Z7695 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2792,Z7805,Z2792,Z2792⟩,Z3868⟩,⟨⟨Z1029,Z5694,Z1029,Z1029⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7177 u28 28),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z2983 124),(R Z4471 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4840 u72 72) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z6372,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2398 45),(R (R Z7551 u64 64) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3320⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5279 u79 79) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),Z6668,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2650 u60 60),(R Z7725 u28 28),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3644⟩,⟨⟨Z922,(R Z5538 u96 96),Z922,Z922⟩,⟨Z1789,(R Z6862 u64 64),Z1789,Z1789⟩,⟨(R u103 Z2833 103),(R Z7841 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R u93 Z1077 93),(R Z5748 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2013 103),(R (R Z7277 u64 64) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3031 124),(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4872 u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,(R Z6448 u64 64),Z1350,Z1350⟩,⟨(R u113 Z2516 113),(R (R Z7635 u24 24) u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩,⟨⟨Z512,Z5357,Z512,Z512⟩,⟨(R u29 Z1507 29),Z6756,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2694 49),(R Z7751 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩,⟨⟨Z962,(R Z5598 u96 96),Z962,Z962⟩,⟨Z1826,(R Z6931 u64 64),Z1826,Z1826⟩,Z2876,(R Z4214 u79 79)⟩,⟨⟨Z1134,Z5862,Z1134,Z1134⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7341 u24 24),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u124 Z3093 124),(R Z4598 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4782 u72 72) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1172 u24 24),Z6016,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2197,Z7374,Z2197,Z2197⟩,Z3183⟩,⟨⟨(R u65 Z233 65),(R Z5218 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,(R Z6528 u28 28),Z1392,Z1392⟩,⟨(R u113 Z2555 113),(R (R Z7671 u24 24) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3512⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5448,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),(R Z6819 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2769,Z7789,Z2769,Z2769⟩,Z3829⟩,⟨⟨Z1017,(R Z5659 u96 96),Z1017,Z1017⟩,⟨Z1856,(R (R Z7107 u24 24) u28 28),Z1856,Z1856⟩,Z2946,(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4820 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z6212,Z1200,Z1200⟩,⟨(R u45 Z2299 45),(R Z7516 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3261 u111 111)⟩,⟨⟨Z317,(R Z5257 u79 79),Z317,Z317⟩,⟨Z1412,(R Z6604 u108 108),Z1412,Z1412⟩,⟨(R u113 Z2603 113),(R Z7703 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5504,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z6846,Z1712,Z1712⟩,⟨(R Z2810 u39 39),(R Z7820 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3877⟩,⟨⟨Z1034,(R (R Z5708 u96 96) u102 102),Z1034,Z1034⟩,⟨Z1936,(R (R Z7227 u24 24) u28 28),Z1936,Z1936⟩,(R u124 Z2987 124),Z4499⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4849 u72 72) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z6396,Z1304,Z1304⟩,⟨(R u49 Z2492 49),(R Z7580 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3328⟩,⟨⟨(R u65 Z434 65),(R Z5299 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z6692,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2654 u60 60),Z7733,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3651⟩,⟨⟨Z930,Z5547,Z930,Z930⟩,⟨Z1799,(R (R Z6868 u64 64) u108 108),Z1799,Z1799⟩,⟨Z2843,(R Z7848 u64 64),Z2843,Z2843⟩,(R Z4025 u72 72)⟩,⟨⟨Z1091,Z5777,Z1091,Z1091⟩,⟨(R u103 Z2022 103),Z7312,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3035 124),Z4565⟩⟩,⟨⟨⟨Z141,(R Z4892 u72 72),Z141,Z141⟩,⟨Z1356,(R Z6464 u24 24),Z1356,Z1356⟩,⟨Z2522,(R (R (R Z7642 u24 24) u28 28) u64 64),Z2522,Z2522⟩,Z3434⟩,⟨⟨(R u12 Z519 12),(R Z5372 u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1533 93),(R Z6767 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2714 113),Z7757,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3769⟩,⟨⟨Z979,(R Z5606 u96 96),Z979,Z979⟩,⟨Z1830,(R (R Z6975 u24 24) u108 108),Z1830,Z1830⟩,Z2880,(R (R Z4219 u79 79) u102 102)⟩,⟨⟨Z1138,Z5938,Z1138,Z1138⟩,⟨Z2083,(R Z7345 u28 28),Z2083,Z2083⟩,(R u124 (R Z3102 u108 108) 124),Z4677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4793 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,(R Z6056 u24 24),Z1180,Z1180⟩,⟨Z2211,(R Z7380 u108 108),Z2211,Z2211⟩,(R Z3207 u110 110)⟩,⟨⟨Z266,(R Z5234 u79 79),Z266,Z266⟩,⟨Z1396,(R Z6544 u108 108),Z1396,Z1396⟩,⟨Z2575,(R (R Z7677 u24 24) u64 64),Z2575,Z2575⟩,Z3536⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5460 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z6828 u24 24) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2781 u102 102),(R Z7795 u64 64),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3847⟩,⟨⟨Z1021,Z5666,Z1021,Z1021⟩,⟨(R Z1865 u108 108),Z7129,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2969 u42 42) u60 60),Z4415⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4827 u72 72) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1240,(R Z6252 u28 28),Z1240,Z1240⟩,⟨(R u45 Z2312 45),(R Z7532 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R u112 Z3296 112) 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5264 u79 79) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u124 Z1454 124),(R Z6628 u64 64),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2613 113),(R Z7707 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩,⟨⟨Z894,(R Z5512 u102 102),Z894,Z894⟩,⟨Z1735,Z6850,Z1735,Z1735⟩,⟨Z2822,(R (R Z7826 u64 64) u108 108),Z2822,Z2822⟩,Z3881⟩,⟨⟨Z1039,(R Z5716 u96 96),Z1039,Z1039⟩,⟨Z1945,(R (R Z7241 u28 28) u108 108),Z1945,Z1945⟩,Z2999,(R (R Z4518 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4857 u72 72) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),Z6416,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u113 Z2507 113),Z7606,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨(R Z455 u77 77),(R Z5309 u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1495 93),Z6715,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2668 124),(R Z7740 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3677⟩,⟨⟨Z936,(R Z5555 u102 102),Z936,Z936⟩,⟨Z1818,Z6875,Z1818,Z1818⟩,(R (R Z2864 u24 24) u64 64),(R Z4190 u79 79)⟩,⟨⟨(R Z1118 u24 24),Z5788,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7319 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u124 Z3079 124),Z4575⟩⟩,⟨⟨⟨Z164,(R Z4903 u72 72),Z164,Z164⟩,⟨Z1360,(R Z6480 u24 24),Z1360,Z1360⟩,⟨(R u49 Z2526 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3464⟩,⟨⟨Z558,Z5381,Z558,Z558⟩,⟨Z1553,(R Z6772 u108 108),Z1553,Z1553⟩,⟨Z2734,(R Z7769 u108 108),Z2734,Z2734⟩,Z3794⟩,⟨⟨Z984,Z5613,Z984,Z984⟩,⟨Z1834,Z7011,Z1834,Z1834⟩,Z2886,(R Z4246 u79 79)⟩,⟨⟨Z1143,Z5960,Z1143,Z1143⟩,⟨(R u109 Z2121 109),(R (R Z7352 u28 28) u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21888 ok21888)
