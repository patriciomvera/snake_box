import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s31778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 1153056760509939822) (lf 57349)) (node (lf 1368103) (lf 13422952520) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1135023662786642004) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 1130537661385048152) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188989884648439812) (lf 10939924606) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96218744414351) (lf 95668115193886) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 698140415144149006) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 1107960283043332104) (lf 1974385) (lf 1974385))) (node (node (lf 783705509597364358) (lf 1080971124630487086) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 11141341222) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347516) (lf 129753378816036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563860617) (lf 16107044931) (lf 14563860617) (lf 14563860617)) (node (lf 8523358271) (lf 1008905281033994292) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 1107976778201088038) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227941) (lf 891820483728162884) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3342709) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 86871887822876) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147913) (lf 16912466044) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551784008) (lf 1130538762775740532) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1187977) (lf 1080971123422527516) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 900806795349000222) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1130531059349127182) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663541484) (lf 135249326424076) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 900819985864613942) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 8855256906177794457646) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 16846094424) (lf 2056413) (lf 2056413)) (node (lf 141304224555201) (lf 129755526299716) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302683) (lf 864776900026302492) (lf 1302683) (lf 1302683)) (node (lf 106115624304824) (lf 117659958689846) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 140754334187576) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 1153040265016705092) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 15906611397) (lf 1130512367248523272) (lf 15906611397) (lf 15906611397)) (node (lf 68726792429613) (lf 9127460872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321394720907) (lf 900827138461597726) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337380) (lf 783720901618548780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 1130512368053829652) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 140747018469390) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925125) (lf 12885450816) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 8855392014166615818286) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130494776941264932) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 15972810832) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399822) (lf 864785696119324716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868501719538221060) (lf 9298113881832055013440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315726437) (lf 140750642962500) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 105562780491840) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 9298122869240100470812) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698375) (lf 738675560435449868) (lf 7449698375) (lf 7449698375)) (node (lf 16980484269) (lf 8707745983091911983112) (lf 16980484269) (lf 16980484269))) (node (node (lf 6346382602072256233604) (lf 878307491996762156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339772796967) (lf 8265006130714777223212) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 882790749182656534) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 118757322850326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546503) (lf 14228414548) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 11677974574) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1130538757407031332) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 17181868148) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 900818891184865332) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 117661166649416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 138004279394384) (lf 15906676901) (lf 15906676901)) (node (lf 3424597) (lf 140753326932048) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 14362476630) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 9298239994716249522262) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 145140366778372) (lf 878288799225069596) (lf 145140366778372) (lf 145140366778372)) (node (lf 855780147877691534) (lf 9297969747952281223198) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 738675560569667598) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 8781623031379431981064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724190736521) (lf 13087653934) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 1008900882987483180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 13154607172) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224719085) (lf 108862791794726) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14564139157) (lf 16912769148) (lf 14564139157) (lf 14564139157)) (node (lf 4228243487) (lf 7822284278442500816950) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095064) (lf 882806692436803640) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162407) (lf 9002902928456405270596) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 6715389547731715719196) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906121) (lf 1130481580922486792) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145189) (lf 6124958618387998687240) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 1098963530759962638) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 107761669537806) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465171) (lf 12215148598) (lf 29139004465171) (lf 29139004465171)) (node (lf 516157) (lf 7822284274044454305838) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 16846258284) (lf 2056415) (lf 2056415)) (node (lf 141304157438144) (lf 17181474884) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478020865789331144716) (lf 85771571675164) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140750441922744) (lf 1008906380545622070) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 138001863278660) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 1044943972181082182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 129757137682628) (lf 1044920334828765192) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177963) (lf 135249057988616) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 1080950779504255006) (lf 10537246859) (lf 10537246859)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1044920335634071572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705544077493) (lf 108861583835156) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136348821) (lf 963880284506996808) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 8265105211006091182126) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 891802896575283236) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 127557845188696) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 11543904300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295834821) (lf 9298122889031309770816) (lf 14295834821) (lf 14295834821)) (node (lf 7852630117) (lf 1130522267014070342) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 1044953867785797712) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 116557896908867) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 9298239962830412316700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423588385046542) (lf 891797947766325260) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826572574767) (lf 7969885227341442498568) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080497671) (lf 11544059948) (lf 2080497671) (lf 2080497671)) (node (lf 65424767508519) (lf 864785694911365164) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 85222218137622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 17181098006) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14429642887) (lf 1135023667417153620) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 891803996086911014) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 9076843009546522525732) (lf 3375389) (lf 3375389))) (node (node (lf 10773348927599370608674) (lf 98965711208500) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575395639430) (lf 131954818023496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455)) (node (lf 3473751) (lf 8707908156658962727000) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 1335429) (lf 1335429)) (node (lf 12282290311) (lf 1179774) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122439) (lf 878307490923020316) (lf 1122439) (lf 1122439)) (node (lf 1071961176664227982) (lf 8265006123018195828766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 828747553117241358) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 8781713103371979554824) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731948684) (lf 107214061682734) (lf 9731948684) (lf 9731948684)) (node (lf 35737953558581) (lf 1135001672554086444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638600) (lf 13288824902) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9335178535360133824700) (lf 135251071254566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118759605059732) (lf 1032259) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953575599) (lf 864791192469504054) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652184) (lf 138001057972280) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309863) (lf 1044942872669454404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 94568469331996) (lf 15637880969) (lf 15637880969)) (node (lf 1044953874296258696) (lf 738675560167014408) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 666607517010395144) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 85770363232284) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1080950780444147742) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 738675560972320788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 1135014320695902262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 16509747227) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 129755660517446) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 900806796556959774) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 12214845494) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1130531062973005892) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 1107994367903793222) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 107212988088350) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 109961632350236) (lf 15772016811) (lf 15772016811)) (node (lf 1062970471896088716) (lf 1130534357481406472) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091621) (lf 8707601867903835865096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940485) (lf 1134996726899245086) (lf 9731940485) (lf 9731940485)) (node (lf 134702322458773) (lf 7822239236948668891180) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1130537656821645332) (lf 119311441748119) (lf 119311441748119)) (node (lf 1103514964915290292) (lf 135249863294996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 13422362691) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 963865986225324078) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 1044925283906158628) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 135255500439656) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 900815592649981998) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 1008911878103760960) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 1071965573368102982) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 1108004263508508752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 131952335257712) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1134992876461064220) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 1130522263121756172) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090799) (lf 9002902895471056437256) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96216999387275) (lf 819750800632234030) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 900814491930394668) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 1130531059885998102) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805122822326) (lf 891795194960723990) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 9298023803242437673012) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1130522264866586662) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 972868784883367974) (lf 3522845) (lf 3522845))) (node (node (lf 12148121765) (lf 1080963975791640630) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 8855401042256591503444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 135250333057104) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 1153052360986968152) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 7379409283991684235292) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 1135030259856408672) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551800420) (lf 1130537662861443182) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9731907717) (lf 954870333855924252) (lf 9731907717) (lf 9731907717)) (node (lf 7583834159) (lf 7822320294045380313118) (lf 7583834159) (lf 7583834159)) (node (lf 102762089264516544363790356) (lf 85221681266702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1153056753664835592) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 7379517380278345973806) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 2056272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 108864805060676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237595) (lf 774704907478728732) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 116560447045686) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 1071957876786708536) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 140750642348100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 7379481341585722294300) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663115) (lf 1130504670667014152) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 8559964864919107715080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 819741998096760862) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638464533) (lf 7379481350381815316524) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130504671472320532) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 882783597659455502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 963875879145439267) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 2097179) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 17181491270) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 1134993977180651550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 900825487046672448) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1098986071620747332) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 8781623065464292442182) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 107214061830190) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 9298113862040845713436) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436432399) (lf 698136016963354636) (lf 5436432399) (lf 5436432399)) (node (lf 139104396091565) (lf 7305793433487435923464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049477) (lf 86869874860062) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 819749698637578284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 1130493676490096662) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 1107966880113098772) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044238822162438) (lf 109962102554696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 1008901982499110958) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1071946881670430756) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 17181802604) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 1135002773273673774) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 138551351017536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1130538759688732742) (lf 15638241477) (lf 15638241477)) (node (lf 3457359) (lf 1108013059601662032) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 1179715) (lf 13356032135) (lf 13356032135)) (node (lf 7449468967) (lf 8855211861385427648542) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 1044909887320621064) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938911371) (lf 900815593925050414) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 9298113870836938735660) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210438565960) (lf 1130538756467507222) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072827) (lf 9076843001849941131286) (lf 2072827) (lf 2072827))) (node (node (lf 10134659209) (lf 15033172035) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 900818889976905780) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1071947981182058534) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 882806687403638840) (lf 3490079) (lf 3490079))) (node (node (lf 15369412773) (lf 1080969473349779520) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 131955623329876) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1130531064315183192) (lf 7986798663) (lf 7986798663)) (node (lf 3539291) (lf 9076897090125446414440) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 10846928735012479320070) (lf 14228258900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 123159664394326) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1130538760896692312) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188989884648439812) (lf 9664708675) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 783713205037154334) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 1130485979371716622) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 140746615816200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783713206245908618) (lf 11677319203) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010591510958326464662) (lf 9298122878036193493036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 16845684774) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675216444) (lf 134151425392676) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14564139159) (lf 16107724912) (lf 14564139159) (lf 14564139159)) (node (lf 4228309039) (lf 131953475846196) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 1130538757541249062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260709) (lf 7969885260326791331908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 15637733541) (lf 9297870667660967264284) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906181) (lf 698134917183275016) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 140753998102555) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490069641) (lf 10469269532) (lf 13490069641) (lf 13490069641)) (node (lf 92487031301390908245950482) (lf 116558836432926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771155) (lf 1130533258372415502) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541480) (lf 738667310071709708) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 100067235512366) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 15570526312) (lf 1810587) (lf 1810587)) (node (lf 141303419248833) (lf 130855037943876) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269907) (lf 1080949682140479516) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 9298122883533751631926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 891820488761327684) (lf 1925349) (lf 1925349)) (node (lf 3277107) (lf 9076843027138708570180) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 3020251147) (lf 7084369465202851627036) (lf 3020251147) (lf 3020251147)) (node (lf 14832672909) (lf 85221278613512) (lf 14832672909) (lf 14832672909)) (node (lf 13429734148749317144620) (lf 118756383326216) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743115) (lf 954849988058832926) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 85222083919892) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 9076870019049658892302) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 13087801408) (lf 14295408773) (lf 14295408773)) (node (lf 1466523) (lf 116559910174766) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 828752501791981604) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 16375513168) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572064459407374) (lf 900814493138354220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940559313576148996) (lf 954868682575216704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 108862053679174) (lf 7852597349) (lf 7852597349)) (node (lf 3178821) (lf 9076870049835984470086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 107215269789760) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 963856090620674076) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698319) (lf 747682759690207244) (lf 7449698319) (lf 7449698319)) (node (lf 9298240007368016167084) (lf 9002893888271801679880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 900814494413422636) (lf 1171471) (lf 1171471)) (node (lf 31339772796951) (lf 8855301941074556616748) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 1130511268676403222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 127553416003606) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282224791) (lf 14227767363) (lf 12282224791) (lf 12282224791)) (node (lf 8389107741) (lf 1135002772065714222) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 17181884534) (lf 3211543) (lf 3211543))) (node (node (lf 29140078338053) (lf 1080962876280012852) (lf 29140078338053) (lf 29140078338053)) (node (lf 963880284776317062) (lf 9298122893429356281928) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 138004547862608) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 1108016358136594512) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 12282355879) (lf 15033565280) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1080981566769725526) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1099005862830047336) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 774708756574732316) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260774) (lf 810734802801426462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 1130493675953225742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 1153040260990173192) (lf 7584211049) (lf 7584211049))) (node (node (lf 79724123619464) (lf 1135002774548742190) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 131952938975276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 13154345028) (lf 15101272277) (lf 15101272277)) (node (lf 9445872513900345131228) (lf 11140726822) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139145) (lf 16912449603) (lf 14564139145) (lf 14564139145)) (node (lf 8523341871) (lf 8855301946572114755638) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1130511270958104632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 9076689904751377694788) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 7379472334386467536924) (lf 12416491657) (lf 12416491657)) (node (lf 1044953874296258756) (lf 698139315229851656) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241481) (lf 8707502788712033533960) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 1134992876326379548) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 1008893186406088734) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1107970730014720014) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 108861181181966) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (node (lf 516123) (lf 7896071250339426730030) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 15973179502) (lf 1826971) (lf 1826971)) (node (lf 1157563658807279808) (lf 13288210502) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10478164998020038606868) (lf 774706006990356510) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441906360) (lf 131953610063926) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925351) (lf 972885282054144068) (lf 1925351) (lf 1925351)) (node (lf 3178809) (lf 1062958370958999622) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074183301) (lf 85771571191836) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 105563585773596) (lf 11611234443) (lf 11611234443)) (node (lf 120959836651660) (lf 1130531058946473992) (lf 120959836651660) (lf 120959836651660)) (node (lf 132507057873069) (lf 17180983304) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 10940039198) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1130533258775068692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 9932767252) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136283269) (lf 1080973872671359048) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 8855401021365870575662) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1130512369127571492) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 130856380121176) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459918) (lf 94567664697388) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490495621) (lf 963875881829974080) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 1044943975603830854) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 1062968266563715152) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 116561319952468) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 1080949680932519964) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407022094) (lf 1130512367516958732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7584210991) (lf 8560181037701221892104) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154370575) (lf 11543273516) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508503) (lf 7822320301741961707564) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 137998776270870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 7305658333195195957270) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14429905047) (lf 1080981571400237142) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 100067638165556) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 1130512369261789222) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 882796791798988838) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 864791193677463606) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1080973870188331080) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 134150821412944) (lf 7449944167) (lf 7449944167)) (node (lf 3490135) (lf 8781695132953935151192) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 138548129808508) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 1080987064327864416) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1130534364192292972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004103) (lf 900805692213452828) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 8855301933377975222302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 882790748645785614) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 9003074032256896827400) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731948680) (lf 900818886352986164) (lf 9731948680) (lf 9731948680)) (node (lf 171527639580724) (lf 8264952088618760306734) (lf 171527639580724) (lf 171527639580724)) (node (lf 778333) (lf 13288562758) (lf 778333) (lf 778333)) (node (lf 14093884496544902529118) (lf 17181229094) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 972878684649324680) (lf 1597566) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 972878684984377400) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 1062957271447371844) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 9297933718055750565916) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296242312) (lf 1130493675550572552) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 6124994647185017716744) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 107212853723164) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 138549069316126) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130493676355878932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 100064014393398) (lf 10537312403) (lf 10537312403)) (node (lf 1548459) (lf 864786794422992942) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 16510050422) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 130855172161606) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 954849992085504030) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 8855337980866691924032) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 140750776565830) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 94568939913260) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 129757137633420) (lf 1098963530357309448) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177957) (lf 7305658325498614562824) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 1134993975838007326) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936804533563976614036) (lf 7896026213243641315372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1130538756333289492) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 882786896194338836) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650327047) (lf 13423370312) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575917) (lf 8855446057362144362542) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1130531060825522212) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 17181769832) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 954858788178526254) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130534361642156102) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 140751984590928) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 131951059927107) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 6641602572536254922782) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1044920335097200652) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 9076689871766028861448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365063) (lf 819750794189783086) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407855654) (lf 7896161321232462676012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 1130533258909286422) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 8560181045397803286550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 1135024762163740739) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 864790092957876276) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 1062940778772955174) (lf 3359007) (lf 3359007))) (node (node (lf 11611185285) (lf 12214992950) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 117661971955796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 138005219033168) (lf 7986864231) (lf 7986864231)) (node (lf 3391835) (lf 8781713156148537688168) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 7822131141761518780444) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 138554572243056) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1108016360619688046) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110510650499205) (lf 963856087936163868) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583834157) (lf 8855337962174994251806) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632852) (lf 137998239399950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 90169349013516) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 7822239238048180518958) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 14496235547) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 13153992772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253979) (lf 783712106733486108) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 9298113876334496874550) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1130534360702631992) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 8560262135479863541828) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213000) (lf 7895990175650529263644) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772246155) (lf 882790748243132424) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 8707538817509052563464) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888517) (lf 864780749256523806) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 882790749048438804) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724904574675183108148) (lf 972855590743834638) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10537312389) (lf 963875879145463872) (lf 10537312389) (lf 10537312389)) (node (lf 1564843) (lf 900815591442022446) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 2097307) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 14496235600) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850382935736334) (lf 86871083302942) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 9076770970644182138950) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 98965710725172) (lf 4764803079) (lf 4764803079)) (node (lf 3020201997) (lf 954848891365916700) (lf 3020201997) (lf 3020201997)) (node (lf 7449747527) (lf 698139315498287116) (lf 7449747527) (lf 7449747527)) (node (lf 16175177901) (lf 882780299124572168) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537246853) (lf 783720904101576748) (lf 10537246853) (lf 10537246853)) (node (lf 9002857884217955877012) (lf 7379562415175108132908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 747682760361295894) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 9076843000750429503508) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671546515) (lf 109964250038344) (lf 10671546515) (lf 10671546515)) (node (lf 4094074909) (lf 131953073193006) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 135255903092846) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 95667176325166) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 12885934144) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 118757658394704) (lf 15638241445) (lf 15638241445)) (node (lf 3244369) (lf 140753058463824) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7305658333200028598407) (lf 1597584) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449468943) (lf 94568603549726) (lf 7449468943) (lf 7449468943)) (node (lf 7718215763) (lf 1098963530625744908) (lf 7718215763) (lf 7718215763)) (node (lf 131957436268718) (lf 1062924286098538504) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 96217938911367) (lf 900827139535339566) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 954857687458938924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549287205854937160) (lf 11007123492) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056435) (lf 107763145932836) (lf 2056435) (lf 2056435))) (node (node (lf 12416376981) (lf 15033983072) (lf 12416376981) (lf 12416376981)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 1130534359494672422) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 1062950674377605176) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499013) (lf 12886081600) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 1080980467258097748) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1130533263338471512) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 1153055660595642472) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548871) (lf 3539297) (lf 548871) (lf 548871)) (node (lf 10847144912193109418018) (lf 1135023663994601556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 1008923972731666518) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188989884648439812) (lf 13087408254) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 7379508364282998194206) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 10403037198) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 8560262102494514708488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783713206245908614) (lf 11678277678) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651925158) (lf 963864886713696300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 16845832248) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050138345532) (lf 135250937036836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416360585) (lf 1135039058432458864) (lf 12416360585) (lf 12416360585)) (node (lf 4228309023) (lf 138550545711156) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474265) (lf 140748629696550) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 8560181070686570725444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 711654511487467548) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 1130480481410842632) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145191) (lf 140754334695542) (lf 16175145191) (lf 16175145191))) (node (node (lf 13490069641) (lf 10940022812) (lf 13490069641) (lf 13490069641)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 1071941932995690510) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663525096) (lf 90169483231246) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 9297978763947629002798) (lf 1515701) (lf 1515701)) (node (lf 1827027) (lf 16846225512) (lf 1827027) (lf 1827027)) (node (lf 141304157569248) (lf 134153572876356) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269899) (lf 10470162460) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 963870384271835190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885)) (node (lf 3375413) (lf 1153052359644790852) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 7181017131) (lf 100066027552796) (lf 7181017131) (lf 7181017131)) (node (lf 15906414733) (lf 137997836746760) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314407980) (lf 127552476479496) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940491) (lf 963857187447791646) (lf 9731940491) (lf 9731940491)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 137998642053140) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 9076897040647423164430) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670933) (lf 105564056043584) (lf 14295670933) (lf 14295670933)) (node (lf 2056371) (lf 9298113871936450363438) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1130504672546062372) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 16509747280) (lf 3482023) (lf 3482023))) (node (node (lf 855771350710796430) (lf 954857688666898476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 8855401031261475225664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 138001997496390) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 1153052359779008582) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 109960827043907) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 123155772080156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449665551) (lf 882790748511567884) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 1153029265873731592) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 1080958479508570156) (lf 25840603750411) (lf 25840603750411)) (node (lf 34638441930791) (lf 105564659515436) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 891797948437413910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 134150485868566) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 882796796832153638) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 7969885242734605287460) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 12080775220) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 963880279876485192) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 130852286480464) (lf 16443547813) (lf 16443547813)) (node (lf 3408215) (lf 140753461166160) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 16107307120) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 138552827412566) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 1130537662458789992) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 878296495806578716) (lf 9731907719) (lf 9731907719)) (node (lf 1071952929991475342) (lf 8264961087021922041886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 8707908112678497615880) (lf 7584211025) (lf 7584211025))) (node (node (lf 79724123619464) (lf 1135014320159031342) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 16845930564) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 130853024677926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165137297544) (lf 16913031292) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341855) (lf 105565330604086) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 1130512370469748792) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227943) (lf 1153030369411907652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 7822194192156302082076) (lf 15637880997) (lf 15637880997)) (node (lf 972888033719779464) (lf 10402988040) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175145161) (lf 8781289765007005958152) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885787659) (lf 1135014318951071772) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 131951999451166) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 1130485979774369812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 9530114062) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (node (lf 94905178124558540946620442) (lf 8265006131814288850990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 16846274670) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 118760544075846) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10478164998020038606860) (lf 783713206245113886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 9298239977124063477814) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130522266879852612) (lf 1990887) (lf 1990887)) (node (lf 3211577) (lf 1071965570347958342) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221666949) (lf 107212853870620) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 9298023790048298139676) (lf 15772000427) (lf 15772000427)) (node (lf 129755929673868) (lf 1130533257969762312) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484331) (lf 7305649318299359805448) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720901) (lf 10603749406) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025301) (lf 810742499382820908) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1071941933398343700) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 127553281785876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957683957892) (lf 1080973874818842696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150015983770) (lf 117659421818926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 972867689868099620) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 135254426697816) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 819750799357165614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369674949) (lf 123158187999296) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 1130531063107223622) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 1071975465952673872) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 117657408553027) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 138548935098396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 85221547048972) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324271) (lf 8707754990291166740488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448981879698046982) (lf 13087637548) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 30239992635415) (lf 8855337969871575646252) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130522263792844822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 747680006884605974) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 8855301945472603127860) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 91269867634726) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 891803991053746214) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927598900822020) (lf 900819990696493110) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 138551887888456) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 138005084799056) (lf 7986815079) (lf 7986815079)) (node (lf 3178841) (lf 9076843038133824847960) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 6715326497336932417564) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 138553498501216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1130537662727225452) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 900827138327379996) (lf 13490004103) (lf 13490004103)) (node (lf 4362461229) (lf 105563719991326) (lf 4362461229) (lf 4362461229)) (node (lf 64327135043605) (lf 891797947900542990) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 9076870015751124008968) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731932296) (lf 1008905279020490804) (lf 9731932296) (lf 9731932296)) (node (lf 106115288719541) (lf 98967723868206) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 16845946950) (lf 761939) (lf 761939)) (node (lf 14093884496544902529086) (lf 108863999754296) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118759605059720) (lf 138546921832515) (lf 118759605059720) (lf 118759605059720)) (node (lf 12819292335) (lf 7896161326730020814902) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 1130522266074546232) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 1071964470836330564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 127555698213028) (lf 774704906270769180) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663051) (lf 747682759421771784) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 7305586267904576503816) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 810734798842003486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 10604232734) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 747682760227078164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 8781397854696597929998) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12147925139) (lf 900825483422752832) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 7896107279136445759534) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 16509788278) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 134153707094086) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873428) (lf 1080950781652107294) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1071964473856475204) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 8560262136579375169606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 107213927612460) (lf 1006706695) (lf 1006706695)) (node (lf 3020251149) (lf 8855392004271011168284) (lf 3020251149) (lf 3020251149)) (node (lf 5436432455) (lf 1130537656016338952) (lf 5436432455) (lf 5436432455)) (node (lf 132507057823917) (lf 747672310303211528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537279629) (lf 1135014319085289502) (lf 10537279629) (lf 10537279629)) (node (lf 9002857885867424759972) (lf 8264961094718503436332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 10403102742) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 891794095449096212) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836371463) (lf 1135017065582231619) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575901) (lf 123156980039726) (lf 4362575901) (lf 4362575901)) (node (lf 2072797) (lf 1062939680268189732) (lf 2072797) (lf 2072797)) (node (lf 3178765) (lf 134156257230956) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 1080959577745129518) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1130537660177088582) (lf 15906709733) (lf 15906709733)) (node (lf 3359055) (lf 1062977062656868432) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 131954482741360) (lf 11208417415) (lf 11208417415)) (node (lf 7449468971) (lf 7379472335485979164702) (lf 7449468971) (lf 7449468971)) (node (lf 1513271053890756680) (lf 1130531059214909452) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 131957436268774) (lf 1153030365385375752) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 96216999387271) (lf 864786796906020910) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855638) (lf 8855392013067104190508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 1044917583902015510) (lf 1024123) (lf 1024123))) (node (node (lf 118209782210711) (lf 117660831432790) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 7896107282434980642868) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1130531060959739942) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1071947978161913894) (lf 3408159) (lf 3408159))) (node (node (lf 15369347237) (lf 1135007171320184886) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852103) (lf 9298122900026426048596) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 17181925456) (lf 7449927751) (lf 7449927751)) (node (lf 3440987) (lf 1153051262549065832) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7895918118056491204636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 16107159664) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621353597059760200) (lf 1130538762373087342) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1122437) (lf 1080953531236483100) (lf 1122437) (lf 1122437)) (node (lf 167133283991596) (lf 109961766567966) (lf 167133283991596) (lf 167133283991596)) (node (lf 102762974708232082422267924) (lf 972862741193359374) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347177) (lf 129751768203276) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422740499) (lf 1135014320561684532) (lf 3422740499) (lf 3422740499)) (node (lf 12953526455) (lf 7896026214343152943150) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 14496784472) (lf 1810643) (lf 1810643)) (node (lf 141304224686305) (lf 118760409858116) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 221203) (lf 810733704497758236) (lf 221203) (lf 221203)) (node (lf 1441187619047702584) (lf 954863185017077814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 1130537659237564472) (lf 942147) (lf 942147)) (node (lf 3244337) (lf 8781623064364780814404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 127555698196616) (lf 8264925057125391384604) (lf 127555698196616) (lf 127555698196616)) (node (lf 15906463941) (lf 1130511267736879112) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930667) (lf 107761266884616) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094170578948) (lf 864777994370547742) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325255864341) (lf 8855220876281263800364) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 1130511268542185492) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 1062927584633421838) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147990677) (lf 1080969474624847936) (lf 12147990677) (lf 12147990677)) (node (lf 1564827) (lf 7896161322331974303790) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 2097403) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 15570108496) (lf 3326211) (lf 3326211))) (node (node (lf 10551960965571011592206) (lf 783720902826508332) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 1153040265150922822) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 100065222352950) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 8855401011470265925660) (lf 7315234853) (lf 7315234853)) (node (lf 5436399631) (lf 698140415009931276) (lf 5436399631) (lf 5436399631)) (node (lf 16980484325) (lf 7969876220142187741192) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988677) (lf 810742501865848876) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 7822284272944942678060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1130494776001740822) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975162455) (lf 108861718052886) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12282159251) (lf 963886874261880899) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 1080959576537169966) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135)) (node (lf 3490067) (lf 17181818990) (lf 3490067) (lf 3490067))) (node (node (lf 1400995) (lf 819754097892048948) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 1135012667670364224) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 138003205521488) (lf 16443613413) (lf 16443613413)) (node (lf 3375445) (lf 1071986461069115472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 138548129792067) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 774706005782396958) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933395) (lf 1130537656284774412) (lf 5704933395) (lf 5704933395)) (node (lf 131957436235950) (lf 1071931485487497224) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 6420178585566483398790) (lf 963865983540813870) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 8265105209906579554348) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 11006861348) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427))) (node (node (lf 14563860629) (lf 1135030262339436640) (lf 14563860629) (lf 14563860629)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1098969578946330662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 1071957873766563896) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 105562780975168) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 138552693194836) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1071975468972752984) (lf 6912794663) (lf 6912794663)) (node (lf 3375457) (lf 1153052362329145452) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548883) (lf 3260771) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 116557897252948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 131955757547606) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 145140366778374) (lf 734173611149213724) (lf 145140366778374) (lf 145140366778374)) (node (lf 131404458745999) (lf 98966650126366) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 16845488142) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 8707836055084459556872) (lf 7584211053) (lf 7584211053))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 13153894427) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 17181212708) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563844233) (lf 1135039060579942512) (lf 14563844233) (lf 14563844233)) (node (lf 8523341879) (lf 12080627764) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942040) (lf 140754334040102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 8707755023276515573828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 6420241642551826022428) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 698136016694919176) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 8707493781512778776584) (lf 15638257865) (lf 15638257865))) (node (node (lf 1646729) (lf 10469531676) (lf 1646729) (lf 1646729)) (node (lf 12148170899) (lf 963857190132301854) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1130534357884059662) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 91268994875406) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 819750798149206062) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 15838961772) (lf 1827019) (lf 1827019)) (node (lf 141304157569216) (lf 135253084520516) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1286173) (lf 1134992877669023772) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 123157516910646) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 107762542051396) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 972886377069412422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 9297978754052024352796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611341) (lf 1130522262853320712) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314358828) (lf 129751499767816) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293049483) (lf 1008893184392585246) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 8855247897879028072492) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1130522263658627092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664330421) (lf 107762072190996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 963880277192015939) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 954858786970566702) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 882795697320525860) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 2097232) (lf 3514795) (lf 3514795))) (node (node (lf 999886538786652302) (lf 1080958478233501740) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910645915652) (lf 117660629778496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 972886381565771846) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 1153056757825585222) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 109964250185800) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 131951865233436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407054918) (lf 1130511268005314572) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523751535) (lf 891787498379329544) (lf 8523751535) (lf 8523751535))) (node (node (lf 2080497675) (lf 11543085091) (lf 2080497675) (lf 2080497675)) (node (lf 31339772698647) (lf 9298023798844391161900) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1130512368188047382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 135249997512726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159239) (lf 1135023662652096579) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 8707908128071660404772) (lf 3326231) (lf 3326231))) (node (node (lf 10773132750418740527108) (lf 1135006071808557108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 123158724870216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 130850138996816) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 1108019656671526992) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 16912613500) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 14362329174) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1108013062084804712) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 878297595318222876) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664260750) (lf 100066161770526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1130494775464869902) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 9076842994153359736840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724123619464) (lf 95668451393582) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 11543756844) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 13288128539) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513899808129212) (lf 134151559610406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118757323341960) (lf 1335422) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953575607) (lf 9298023804341949300790) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 101165472284728) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260711) (lf 972885277557784644) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 7895981168451274506268) (lf 15637717129) (lf 15637717129)) (node (lf 1044945627757707400) (lf 16845438984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 81372987424776) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9597722763) (lf 89620667678748) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 9298239963929923944478) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 10403086356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 1135007169977540662) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 8855301942174068244526) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 16846323828) (lf 2056403) (lf 2056403)) (node (lf 1157563658807279808) (lf 127556637229126) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85837127663780156267462668) (lf 864777999537930270) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1044942876092203076) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1098987168514834502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 86871082819614) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 864776898818342940) (lf 11745452171) (lf 11745452171)) (node (lf 129757137682572) (lf 1071941932593037320) (lf 129757137682572) (lf 129757137682572)) (node (lf 15906726061) (lf 7969732104954111623176) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 13087522846) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 7084369473998944649260) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1130534358286712852) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 134150351650836) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 13422362659) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 1130522264732368932) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 17181638744) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 864786795630952494) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 9298167925027583557696) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 1130533262130511942) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 1098997064119550032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 131951059927075) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 10470015004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965257) (lf 972862741059141644) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 8781541966586139164680) (lf 8523735087) (lf 8523735087))) (node (node (lf 87420906365067) (lf 1135014320024813612) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258007) (lf 109962706092076) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 1044920335768289302) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 882787995705966614) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 105565196386356) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 137999850012710) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 954863186225037366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 13422805064) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 135247849717787) (lf 7047274567) (lf 7047274567)) (node (lf 3277145) (lf 9076870059731589120088) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 7084261378811794538524) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 15033417824) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 1099009161364930670) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731907717) (lf 954848888547205148) (lf 9731907717) (lf 9731907717)) (node (lf 7583686701) (lf 864777998329970718) (lf 7583686701) (lf 7583686701)) (node (lf 102762974726248130400632900) (lf 1130512367651176462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1153052355618258952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 1269840) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 135252279214136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118759605043336) (lf 138551552360572) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819292319) (lf 8855392018564662329398) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 1130531062167699512) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 1098986069003206724) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 127554490237064) (lf 6715398554930970476572) (lf 127554490237064) (lf 127554490237064)) (node (lf 1925323) (lf 1130494775062216712) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 675614716265152520) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 7084333445201925619756) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834291348) (lf 1130494775867523092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329415221) (lf 8781478919489890746382) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14295408787) (lf 954868679756505152) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 8855337970971087274030) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 16846340214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 135253218738246) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 10604380190) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 9298059838636526469184) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130534361507938372) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8707836089169320017990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 95668451541038) (lf 1543577607) (lf 1543577607)) (node (lf 7315234859) (lf 116558702215196) (lf 7315234859) (lf 7315234859)) (node (lf 7449747531) (lf 1130538755527983112) (lf 7449747531) (lf 7449747531)) (node (lf 16980517101) (lf 8707610875103090622472) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 89620801896478) (lf 11611021453) (lf 11611021453)) (node (lf 9002857885867424759956) (lf 100067101294636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 16845553686) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1062930883168305172) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 1135017070347386952) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 9298167915131978907694) (lf 8389140541) (lf 8389140541)) (node (lf 1810589) (lf 1130533259848810532) (lf 1810589) (lf 1810589)) (node (lf 3195149) (lf 135255768875116) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 11678122030) (lf 417827) (lf 417827)) (node (lf 5839069255) (lf 1080969472141819968) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 1107994370387132486) (lf 16443580645) (lf 16443580645)) (node (lf 3408207) (lf 1071984262045827152) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 1335440) (lf 13355901063) (lf 13355901063)) (node (lf 3154436111) (lf 8264916051025648255006) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 1071941932861472780) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 972852292208951304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938927759) (lf 864786790463569966) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730988573316399126) (lf 116559775957036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 1130537656955863062) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 1062931982679932950) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091037) (lf 109963242962996) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 140748629082150) (lf 3440927) (lf 3440927))) (node (node (lf 12148056197) (lf 100065222836278) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 123159530176596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1044953871208480856) (lf 7449927719) (lf 7449927719)) (node (lf 3490139) (lf 1153052362060709992) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 8264852999531353325596) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125705) (lf 1135039055949430896) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551800392) (lf 1108019656671526939) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 13490004101) (lf 1080949679992627228) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 9298059819944828796958) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1044920335231418382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507124990184) (lf 134149814779916) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 82814444134824463330082835) (lf 864791188308672547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515703) (lf 8264961095818015064110) (lf 1515703) (lf 1515703)) (node (lf 1810635) (lf 14496522328) (lf 1810635) (lf 1810635)) (node (lf 141304224686273) (lf 127556503011396) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1286299) (lf 819740903752515612) (lf 1286299) (lf 1286299)) (node (lf 141300197728441) (lf 8855401025763917086774) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1130538758749208632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309873) (lf 9076770969544670511172) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 891797947497889800) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1206988890263601156) (lf 900806791725080606) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 891797948303196180) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 1098956382189256718) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295474325) (lf 12886237248) (lf 14295474325) (lf 14295474325)) (node (lf 2056383) (lf 8265096203806836424750) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 747687708499165220) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 15838576720) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 810742500590780460) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910847266882) (lf 116561118134336) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 9076843028238220197958) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 105564056191040) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 117658213859356) (lf 7315234829) (lf 7315234829)) (node (lf 7449747471) (lf 10403020812) (lf 7449747471) (lf 7449747471)) (node (lf 15906676909) (lf 8560172030501967134728) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611119757) (lf 864785697394393132) (lf 11611119757) (lf 11611119757)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130504671606538262) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975162423) (lf 10066984982) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14429642899) (lf 1008922871206674499) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 138550143057966) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 1107975678689460260) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 135256305746036) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 864790094165835828) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 116561655005256) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 127553751547984) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 1099008059235991632) (lf 3391829) (lf 3391829)))) (node (node (node (lf 145136138895364) (lf 138551552508028) (lf 145136138895364) (lf 145136138895364)) (node (lf 91277957943849737030778894) (lf 8264925058224903012382) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 1107970729880502284) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 1098953083654373384) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 1080959579020197934) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669463) (lf 8855401020266358947884) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 16845668388) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072701) (lf 11006509092) (lf 2072701) (lf 2072701))) (node (node (lf 12416376969) (lf 1135030259721961539) (lf 12416376969) (lf 12416376969)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 1130537658029604902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 1153052358839484472) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 1080973871396290632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 14228111444) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1130534362850115672) (lf 16040927463) (lf 16040927463)) (node (lf 3408225) (lf 1153055660998295662) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p31778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8228b5c42307a513460e982e709a2021a8b4c277040d459e13881068bf30ebc2fc84bd07b1205640a8792a2830b9c15e87ab22814596005801b0bc6129c1e951638ff61e428b0c527089116ce30386f30b6619fa8afc279040d457633185b30d95456e1d685cf091e0f12874ca0d0cce2842275c3b7083643a2274c4e90a4a13aa851c0792145456623f84e6a2af1aa42f185bca2ab12441e251538bc6129c8755029876a40a28a8c2f1228120563db88150c313a8e01680291d45453e2fc84c507b14536899805b2297204c04287518ff61d42185c60d00da0f9a184c30906720c2a86dc1d121b545060e99140a293074c174820921f6187a8a3c4d507cd45160e982072287122c04251418be2018410443e1876e0f8289fc1d302320b9c10481590f1e1d9640d876485bb01cc1f242d985ba0cc416c513d8a8e44ee2b88588a27305942ba84e696e304fc2a984b09597134c1f04ac395962dc41b08ac295970d5c1a8835315951b5635c8a568d9f1b542d286cea26f152c38e858ca26b1c9c2c751338bde1872898c5e703fd44be3198676a25b02bc070512b8d52178c366421d872e0e6410e5129872a0c0a893c5a10b4619da892c7b71029448e0a482d6a24302bc080511f815e03f2378c6f90e511bb637685ad0de120c61968831105d16461c890968b1f164428d858ea23b211c3dac32d0f821ed217ac2f5223721043d4c8290f51446637586e90602139217fc2ff09c906de0cf81b6a22f15cc2c4511589021ac2889c0af01fd44460ee824b0049443e1748208a21b0e441d0510b803216f2884c3af00ca0f6240fc81b103d441e152834ca20b076c30585bc89a30824245c67b0e95048e09184d10915440e213862ea203020c3bfc77f21ff20b43a6479d90461e7287ec61b040e43ee33d880ca1f320ac3cc50f7810643d63e6882b0e9543ce00b801d01fd43c620883f7188143be1248288a1db367415c8cd08fc320a43f050eb876a1094874c04307a51ab62de86fb0d5a14da418c83d0f5d07be0e8907703dd1d0641887410ffe15ea1e1c3ad0785439e41587cca1cb148c29a844a83d707440f547018dea1c02871c2890cf143862ff862ea1bf0eb42e28403078543763ac8780a1b70ae42e3803703d943662e284070c391eae189878910561eaa86bc6c70e1943560b28575039940b61cb902ca1a7153c1e4844aa1a3066c1c480eb0381433e36186bd0b79433640088030f7907260d081c8a19714ec27b85788eef1d0c3bb50c9833215ec24981aa8e1f155438743ab8df21c3438786a90bba16f21d4c3ab065e0ea239bc74d0e6b002439b873487d301dc1f450c78afa1c64862c83b0ff90fa61db84e10c1a0fa2861c68b0bd6187a860c5c703d542fe156834ca17b153c22750bb854a0c123d6d0b10f5942e61da81d9009e009285bc47f0a6d1fbe3f784faa16b10643c350b3994e329429b47c98ff61f22858c82d0efd42be35486ee8f0f180c856473f8e7e1e1a05ac1a501691fbe40887eb90361fba3b9c7eb0ee50f8e1db83e2a15b0edc1f250ab8c12184414550a3876e428a854c1f300491d263bd857d0e922012853c333051d427684e8772903b199414747d9903a1f62852c6330ce9428e30883e4a143076c10e476f8a9a1dba84fc3730369427641e87fca13704dc0a18024a13316cc366509784920a3a0dac553036942562a784aea1270edc1f45091a0fa15f2847c32720a542361db861107d141ee0cf907aa117076c308821c8eb3208c3ac508986d60e9a83cc19f20f11f5641e87d48ec3206c3b0481990462062843c6a90d95421637c870ea10720b43e250818ffa1f8e41e87e2a0ff1ccc3ff47458e8a1f6283ed0210ffd1fae41e882e8fcf200c3f547438e861f9a836c19f20d941ee2ab907986d206da83bc7c90ff61e1283ac55508a141ce1b3904ca01f155c807506d8ab241b2838c7c5105a203a837c1a1034a03fa836c377036d41ae3198662a0d31e9c4148834a0cf092414550658c0218ba831c2490cbe07d413350618b5a16cc33a505f8b42168c33a505d8e8e20da82dc0b70c76413282cc6070dd541061af9040a0af20ec41750558dee15ac3338712a0a70d9c1d05051864e0e82149c3410525413e0ee81df06994136124826aa0970ccc14550498df20dd43308710a0631bd48184795a0720e723b5c7bb0e6720cc3b542478e661e54123504783e20db4132504587720eec29b44cb88f2132a136c0dd03f609b2821c1270d6612c2820c5450c7e1c1281fc2a5207b09241b6834ca07706642a281aaa07340843dd503786de04f4804503581d626c2819c31f032940c62a28702a05f05140cb502d8342058c0e4502b8bae18ba814c5e307a519f63be867b90561e22082c67b0b5619f2081c103002a04123dfc7490f7d207640e88428f2f20743cb502797260c445bb5025824200920e5c1a10395408e23f84b0a04320cc418501b8dee406a80fc7b9203b20f43b9501b8ada066c333838d0e32070480cc8450ef3200c3bc483b907a20ea80bc0b704d540561d0833106090c8619083650741404e1b68266a02320ec41e87b8a01f067c06f876f86e606da3a3c7470edd4036238900b8abe15f20dac19f027e06d2804c19f0369401e0cc853f06aa06aa802c19b0ac60dfc0df5003814e065a2c0c437089115fe2c085130afd) (ReplayFast.packedGroup 6 0x48ee1878190a47304f41b78557201148de01d85c7246b186c8f3c80f21060f0a229c5f123cd1136226851f08a5486601c9218a46717f4032867b230a081a918ca09141648be2788a02a45b196c34f522b850a182c85051e9a3d2482a914c397060d489e24486af024946d603191b4a44b0c741d052238af61e843ff5221854a0b4a90fc2510b7948760928024a4370e4c1d3521989220f0290bc333036d185e2e18616a31b01848c652158f621da2909c60921251f1e05387c6a3cf46bc34a91e6a423171430e520f8a921122906c6331005482e01a90dea413173c1e25207a372458c1ec520589520f4a901c32f061948061b49008a3ff0e4c0e24ea58d3618ba3e3c7c71d4947f62ab81b29df73bf41f68efaa3f7153c8e2c4af0a5a112a3edc5270b111f1e8fa91c51dfd18863ed87c68c3f18842c9861ea3f315cc0e351f7823200c40558734895712ac81451f580da0f8a8f9cbe102ae2e4a8f8c06d208147be21c80b4a3db35246a58536a3d70d0418651e9a0e247828f3d0fb23c147962e18618a35f017c8d751e38be2081a8f0c5c50c35477e30483e6a3bb095415a875ca38b117477e51a58b8618827b3c6950d263d9a8c1c3950609455e0608024a2ab417c870514fa0c2472a8a6c7230751452641f90210fed44662b981caa1fb17fc85250d78a9a06ca864c7610011430630883e6a083180c1f3483d8a7e4322419c60f223120b62f89148905701648a2482987fe4532412c5f121f9208e2e091a4903717c48e247ab80b21eaa405c3fb2351202602a91ae900f01648b44803876a455a400c06523051fee1d7914e8fdb01943f641d183a243023fcc6f921ad06ae0cc81aa8377066c0dd41c183360702383c6f50e0d07a60e881e883cf07440f341ed83a207b20d6c199035906be0cc81ae835306640d443bf875a0efa1e0c3ad07810f1e1d683c68387066c0e141bf833606fa0dec19b0379080e0e9820287b30ebc1ec420783a6081a102c1d304091c5637b87148e371bdc38d47178dee1c5a389c6f70e251fde37a90408e071bd438147058dea1c1238cc6f70e311f0620391548ef71f043bd47718f821dc23d1c8030f45047e401811e8f6f200c400473d8f6e1cf23a9c7b70ea51cee3fd873a8f9f1fec3e747a790521e9a3d0c8330f411d76419875c8f6320f43d8473990361ce23fac81b10491f6e41187da854720b41514757905a1d5a398c82b0e61167e405859e8fe720242cf47f1900e167a28cc7f90a311ece3fa85188f631fc428c47a38fee14623d0c7f30a310cb63d9832c8ebb1ec419642a38f420a8a39cc7a30545047e3ae811e80131ce400447318e62002239dc73b00111cf639e8008a2bb1c242ee915ca32b067c8ca51db8c120f8289ec4fd227945b6032916ca2ff0ff48bf42dd876e0b7210ec1db043944c60ec9130a22b1bec88a41238776048a86ac1a121a91c3e37c870ea1a315b486850538722414a3b7c19f0edd04960d181248d631bec35841b1833e06c20d9c19f036506e60cf81b883ff07640ff46398dfa18e2386c6f90e191c2e37c870a87cf0edc1f342b183be0ac20e3c1a1038d07360d081cc838b06840e247118df21c42818c3632061468630691a0a11701e484550498aaa41228ecc34106760c128e3c15b0049470e340867484df101c8e342098be2074c8e1820884d309a4199826ea3af106c8565155807245528eac06d23a71824856430b883e0edc269830aa07f0e5481f51d18c161a6433a51cf8872113a8e6c6a7098a0bc441351cb8c0e1ba287ec1d304f21a2c87e51c9a1f6186a8e3c03921b241c48aa482782b21b8c3b3c8270ecd471604491c3a1f618728e0c5c5226546fe29684ec9597183456551bd8ffe1f7e41987dea2ab0eb42e29154a36b0ebc8da50af8c1e0bf4857508d80f2423213ec1d304fa081a1e2c3ad078946ee2e1861ca373074c104518d83a617c48c651b7805602128dac4bf07b1457e0e9915ea367428c18451b18c2246b28d7c5f122d146b60399092a35717142f5868b0c3546a62e19132a24b1d4c892861aa34f44943a951a58d22186a3e2c7c501091376245807e89b3137426c51a38c060fac856441d80ee10728d0c3b700ee13841f3513f80c244fa8cfc54f0961467630183e5876e01b41f250c78ac2431a40bc82d102d1eae17487ab01111d6e415875aa3371e2414e516b803a041a410c5d922d51e4e3c986bb0f6e20828b5c4a922d51ebe41e87af065945ee301917aa2d3074c8b451998d521ba23f6c2e722d91f363e6882b0fda13ea8cbc3b70c0610841f244b78dc6209c3c944b38966147425b518b80ca462a1e9c3b507a546562a981b2a1f314b429384e28f1343e43c4519386660a228c8c38f06060cc41d0518f85d61b8a8c6c2e70411462e2fc91630113074c04451898c62190a8a3c4b90dd9107630183b7083a451a8c3c5af0b6200928c2c2710201460e1d782f1229e45b48b1d1630f9d10fe221843f0a6d45ee2ec917a89b3136429b518182d606528bfc05b0bf144be34b912e904f1edc413517d8cd63072887c1d300b202262fd910e810f021c0008088a2f7106431751798d2e17fc33c51778d2e42928b5c3b522d545d634b8678a2e71ccc3ba50ff84a20d323e2d0ff0f8945c60e985fb05e208228b7c603076e10741f2516b809a45aa8b6c1d30bfa)) (q (ReplayFast.packedGroup 6 0x6940d085ff0c0a0a2c08353e78baa1a5c31753e58d0618629f1c77f00fd4f8602b807ea7bf02ac05f53dd9a220fc469153db80b606940d08107050a318c9ecc5fd277d449602d86910b820ffc2f79124a7af0fac208929b1b954f569ea8dc3081e371a9eac3f907fa376a9e9c7c507854f460d281a1050a041a9e7d0b10f354f362b1938ca79709ec14e478984f217dc02c829d0f12081a9e4d3c904f609dc6bc53c98a6a14ac2918531191a4f1e13c90b2a78b06940d08106a787359413b8c92a7830294316842ea77f06940d0810704e245129dec35527770dfc1ce53b98b2e18629dbc5350a46113a9dad24d03a14ece858880f0c311fe62a883710ff14ec6105831f04754ebe0a283250325194e27b8a008c93192432985bca75b0eec1db84e4a75707740ed828887b7195c2aa847f09fe0f241ed84ad0b02433a9d4c5610dee066429f87a0a74f093c14753a5876a0ee422453a38d7e1b142de53a1872e15d40ba81c8a73f16b42d086d0a73b10cc216860321254e6e1cb816303894e662ba8165038d1fa623487450fd14e5e2ba816503914e561cb817303894e4e83f857a87b7188c1ed842aa723036c0dc538f8a5a149c273538d83824e2e84e857aa71314049b84a978ac2158c54b53879f2239e41f98fa8a70b082c146538384220c2298dc6f526354e060468112a6ff0ddc38653638ab24d8a9bec0a102294d9e2ac9366a6f708341194291863e0844119428d85220cec1465195827e46529a3c36f268d4de605b810ca6ef195c224537588f21ec29b9c20b06114c6e98d8704a6e304fc25751d984164764145536f81c604329b6c16903294dae2ed81fea6d3153481b5367827a4d8a9b2c0d520d94d8e1bb9008a6c303540d9535f8ae214142c4535d87220a2a9adc17703290b0e35c82c2a6b3121c0925357872241429aac36924494d4e1b5872107494d461b58721074d4d162b7838d0dc24d1224dc49b10694d3e334934d871a15bc38c534b814204329a4c31d22194d1e09e81b0a5f7049c97d534582ae1c6c80c81c2903b038c40e534386ca0e92962c54725894d06105828aa67f17942f08710a67b035483d533b820a3fda99cc83b26154cde1bb81b4a0d31ae4834449b8fc2126a99ac2172251192e32a864b0b794cce04b8114a6630e0438b530b8ad64c2a912c38f24494cbe1ae86b90e054cb60f882a705a5033e2a485888187033c061532b8ada0e3498553298c0a18ba993c6690e31030e0618024a64b035c33092f6a647149c22753218872113c98fc44b263b177c1e9531b8f4620da98cc4b1262f14b4227511ba2361c5a98ac0d7022941a61ae90690e054c4e282858ea6130dcc984531190761c62987c48302494c3638e858ea617199c38c53098a9a4b02983c3630a8a4c1631d8704a60704f416b530183e20b5297fc36725a94bf623f84e4a5f71acc16b52f98ae214142c552f78fb6113a97ac12705b10bce0a282d684e709cc17952f3906e1edc2bc52f18cb64bbe06b826aa5db15cc81652d78dee1b8415092d6a5930e6496452eb871a1c5c974d01903811f663ec8466a5cf1c8460d52e58cde1c62971c6e1180d41a683482c2a5c3049c0d552df816e06ba96ed0570e054b6e3d18844a5b31f8424b52d7a23a1c6a96ac391074d128e2518536a5a715ac1eb86e109e611e426352d18a9a4802967c6e10e2d4b3615087aea58b15c496252cb825e06ba964c0f722314b1e19383a8a58b13f42c547e78fce2112961c60d07c94b0606981b6a57f0e340e18717257b053c36b8306a577082c14450798a9a41e295cc0eb16b54ade2a681b69dd701dc1f143a5871e0c741d24e339dd64adc03280631c654ade7758e5300c238d2775c05700b2016c77550f580b20ff42fe808521ea0f6295ac5d324c547c621091f0862749bc15d8312a567015403f52b1a4c21dfc04352af807649bc83b915aa04b01bc81252ad8bfa081a955d10124c54aa63a88086a54f01c491552a58d2a187a8b5c06f22d605da951c02d22024a2a950c57503914a7e2f885c7253b1a5430d529b80e6474a904c4952411481e25c82df240d4a668419297805e49da94ac5f10c394a4e15c81e6a4f3179c93c52918ba20afc03f877f03d94a3e3f284c6a40b105c902528d805620a2945c5c724c54a261c78320a49349240435287810649263a89248a50b17bc1ff802d0b8e4492941c6810c3d4a062e385eb0d164934931527f805249f602a8082a4f7135420b90c0a4f3013c1e95125a24a020a3b0c76103d949de2e283c2a487174c92144ab809a12aa93ac5d124c5457e2fb915ea4e7096c05f527180f242d2937c2bb0ba207b2936c5d3078518e621b8638a4d70a9418347ad8c060b72189c7ad06251d863b08130a4d3122c10352678d2a0fdc30d52658e621d5405f523380ce04240579232a4c700cc12d81eaa4c300e415c81eca4bf018417391b8a4bb13548fa525b8fc21eca925c03b07e2492c0f65259854a0e5418352578a36139a92ac36d2099494e06b844ca4a30514811524f82be049287dc391064143668b490fb21b14936858880f0c35492e858880f22654926409861ea48f14942c4473f8076174c92182b90f961cfc0f6524580ca17f48af524389220f12920d0570e313a962ff8ea4a47f0d9c1d0923d867609aa3e6d1b5097e1f323b0c7610f05) (ReplayFast.packedGroup 6 0x14d429585230a6231a412d91ec95d70b6c1a393f71a2e01fc9db833d05122bac62793c918c23194019825b197e4a2c3c087850eb21f24664920b278533269ef8c950086461c8eb4cbf993e09dc6b94c659a7e09dc6444c618c6645e2627caeb067a0d1c14482db066a4fdc132807f189e16c446d825b1a92475c8724c4f80fe4394624c1a3034a0ed4021802495d70cf41a3828905b601fc6348c6318b209dc1db81a3034a2bac8c38025215a029442b4aeb8a6a148c021844a85b70b6c68b845d1909237622e8c8890a7117464942db95d60cd41a393f704ca345c03f93b70a6a148c62f8c231892112c0d181a50086009416d88dd19f6096c052885291bb238c12d8cfa85b70cd41a183eb07ee0fd498e8d511bee129c254825b1c16332416d82bf11b931269db807f0baa4fa434b910321c9308e1a3833d21b92bae29a8523076a112a03fc347067a06940d093fd00fe370c6278de515d60a2c083846519312bae03f8c4327fa370c02d8aeb18da308c62481a3034a076c6308eff04b6089c6c78cbf18ca00941da8da707e63a8a632c05b18ca01341f98da6997f363c66193e32525319612d808325561d342e990b11b4e4a4c9fd4c6198464ff41118c48989f313c9db863318464ff462486970bfe19e403f8c431b86016c5758347067a318414493d91ad931869db8c2327fa312434b85d528024392627d3fd184631249db83eb0efd2bae0d181a5186242e44ea49c3a2ee31da03fd3b718464ff4624807f138628ae2ff9176938730fc3cfc45b189d1dfe2ea89c280ff4edc61193fd1892175429a81a30a56148c29881a50efe0fac1fc840518d2368c85c91ed04b601fc3cf8dd113871a5c870479f834a068434693cb053a459c64a407f80521e6c3cf875700071d4405f800300fd1dfe61193fd18921dfc63481a3034a270c63090b913aa116c63b845d27b631624e1c05b276e175401680830e9a420c9368c6508b631dc34b940118c611742fe93bf18b11dfe29a852308964fd49ff83b5066a0d1c0f08265034606943bf8025022a214a3bfc335068e0784132802927fa067c02683cb079e270c5158aeb021e48ac65f812f010e1dfc0f3522b805206940d0805b08b64aac04185930e9a42c40f38107277e04bc65a8ccd041648aa9ffcc2327fa31249db85350a56148c29893f723da00a42ea845b1ab21a5c872940100b6500a9fac25b00524edc61193fd189217549ff93f508b64fdc6ac869721ca5004a01cd3f08ba17f49df8c88a8030ed42ff81a3034a076c01283cb0c5d4fd612d85350346148c0d293f4a7ff4ff429a81a30a46069402d93f5a7ea3522040c0290101312629a81a30a4606946398c4904b65002624cc731892377c6e585350346148c0d293ff28034fd46a853ff80b60fe401481a50342116c04192ab1c0e1d342c9875727be327c9df8107050a35ca9fecc2327fa348a6edd3ff1b5610146ed53ff8812103c6d353fd8a6a148c85a844aa7f7013466153f99ada10146b244dd80b213748af53f39bca10146da53c58d2e45ea87bc4651919437614593c493ab00a40178c64939f34241f98d10938f0cd419e83a09383273c4e389c1052e27e24e3c2950532271a4e7c9bd139e275284cd0990cc5273e14d89ce9d47174c9554c3ba1ba02fa33ec67d22bd30c6016802918c130ae02d90f722fd309e2ff867498474fcc61583eb0346069461d90b91d46308c6188c4304b600cc94583f70f0230fc3ac929b27be309a751c1a5034630ac61d90b927e60fac20883ff18da3a8c77f8dc325164a6c3c28c990ea24aca9f9cc2b034606949f990b9187730ec20584111b4d30ee621840318754fce61581a503424fcc6118c4f18621a2c12d928b0f021e749e5829d184e09c408a80fca7e7104c205841107fe369c6ed8c6d1d46379477f8dc30d16096c94587810f0a1e743a8829d04f235b493d91c3a7c233a28adc107021537f66fe91ab1b55452e33d88089abf1d348419276985730b461593b722b631bc636869522964fcc63085c7010e1d44409861b0bd217b48e18d5ea2b714d429181a503464fd4616915b19f50bee17d823ca7ef14d40d18523034a4fd685c844a817302e439853f3a2960edc0d181a503b2178485c802518ca009c0258c5b010e1d343a89083102648248d591e118f631dc2f685f10c6631fc63186a92209452e0d181a518d24fcc2f7805b21723194017914b23c14fce6308c69250b016c94252818106016c68851c389a6424a857c4d3215d30ae0d181a51856470c6118c3b217230c494590b1101e187c34a8c42a38734248e1928127e34aa440952818c3e1a5463651c3a2b606940d190b9010e1d44409861f0d2a3bfa8adc02904b64a2c951878100061d6405f4d5f98fe357c951928100b2015470d8d8127a232aa615cc2b276d314e629860b0c0e3602629ce1b0c1e35e261ac05b07b130ae2e281a3033e30d430e826f101e204c84190b10ea2021c6118c2b006a4ad41e2915b18621234629804b05a2053261ac5e90bd630d43a6880f27e6187c31991c2986b17c42f781a3034a420c85887c127e2187c4098751010e308c61f8c3518564ad40ed8c3100960edc01253f3810e313a9f8c5eb0bd2171434093f1214a313a9f8c02f07854fbe3199104a7db17b430e53eb80b602128c3c1a3034a461a9f4c347067a))) (q (q (ReplayFast.packedGroup 6 0x2e40768d270e9e4fc403c80830f824f448d58de48f83015464c40ed8c2e02e461880ed00160124022804718b21a5462e93d118e617149f891ab23c2356466685ed2562386c6cc8c63235648243e08e17215e37f2639cd470b8e36d42f593f10c35317634a8049008e01141db8d2718e6351c65d8c930b8e0154041874d0ea242c440981ed0c360afc2f685eb1b7236f462e8db498e7437c631c7cb18bf1d4c0434c5d8c661aa42ee910498b3021c05c80ed008e011402480111862185c3a8881318b231743a888130e9a420c1db8d271aca329465a86950c66182490491e11afa17b42ee8d810d5216f262ec75110264a7a62ccd471a7e171434a85f10c3503b66188617076e02e469381a3034a4f742228c5918ba020c3a6874b210619ec86f8d471aca0764404802500e603b262ec1a3034a014c02c802503b234fa62cc0b91862185c1db93dd18b2349c222874d0ea2420c40990df253e359262cc08318a701646804c318c2e0edc05c807d1a4e009c017802d00564f742228d471976178413181ff059208ea30bc0b91a4e185c615c02f088a3422401c2151a4d185e30b8d271b86016c041874f8e9a420c93b82148c2f185c3a692808c2f420c30b90df1a11185e2228d268ba317148f34215888a369a076c445192502e610a80b900fe0d1c19e80710516200a05cc5d11a4e18cc03f821500de01c4076861701721d3c6e58d7319de20049fa8e0e8e9f03b410a86170e9e21be95487908e9f03b410a85d10c2e02e4693863300fe01bc03893f50e9e35a467291511bad1d3e03f821500de01c40298c530d2a35b467488011be102e603f806f00e2014c13880f50172372c6b48c3123c502e603f8053075e02e46398d73005217f48a240b980fe014c03e819f185630c48f18c6319b61a54014886f134627fc041823b08621d2c3a781890f3a32d414e8119017130c603f80530f221d44041802918bd30ae6368d6d0052450c8f14617a796377c1ff8dc28ba301fc10a806f00e203b4029868118b231742e88c2b04e2502c03f805301da0854038806f0d02174463b8c7318c630c42f791e30d5219ec63d880d0c2d31de03f80530052020c3a5867b00fe085403880531a46478c6804c5d80fe006400d86491a4d3166340860718a6372c6348d6919ca370c6eb80290822450c8a84c53986200a462993e91ae633bc4008e0e98a70ffc9434c3198e631746318c7f07fe2002615c215100701f490545d19b9631a46e1802908224a1a10ac0ed042a372c64a8c69197e49fc3a88813254a370a10ac21501da01fc02985d107fe30ac618802901061d2c3a890e71026314c8b3805300ea32043fd8cab0bde349c2f0801b0cca18cc40191051952499a629c07f00ea11742328ce91007014c00c87fb238208046298d271b4e37946f88633100646a46f54c2b985600a4618cc5908ba31b2615c33d068e0a2403e807f00f60ffc0298d270a6a14ac291853101061d2c3a8867b102630c4646915f216618cc6158cab25064fd2615c0830e9619ec6158089193a060c6484c3187fe01fc02980830e9619ec22e91af1ad923762fe88068ba3502464f421581da01fc0298347067a30c48a580830e9a42c42e88215041a0a222e8cdcb189e07446a4421580fe01f411b821500a603b48a585d111ba322494292a30d1631da46ecd270c6619e4340928511ba3bfa2e8c07f00fa08dc10a807500a630c469380ed2296020c3a590e70e9a42c400c8d5118e6327c67792b5255611943fd8daf0ba2381c707920d1c15452e8a5940b87fe4fa61fc8ddea297372c65fc4111b85322664484651ab103b603f807d00f203b411b4ca59ae635e48d58d6481db01fc03c807300ee014c65280ed193e104464c40ed997e10446748c6d1ada00a4055827701d932fe6398cef1ae632fc01480ab01db03b43a593e0994b01cc03b807900a632946398cef193e35cc65f93e8994b014c03c807700e64f7ca06914b191a329462c802909b9452ea05845f0e96452c6bc53df993233a46368d6d281600a4055827727bd503600c8d270c66178400d86090b7a01cc03b807900a61a54a068c8d190231642f8802901061d2c3a8867b1026454430d8cab1953170c3548ca8a81b01e4a05874b0cf646bc680540ba4fe317a848d0910e09502622e8ddea80f162439254058e5a1c32a01c16b0321500683793ff821201fa9fec00b007a01fa6fbc1a3034a37da9fdc1a3034a16d42db8024a7ef196c07053f58c0e19e23b0c5d1057e1d829f4c02924fe02ac9efc0ed0e954f760d181a503b601e4012510188323a923add10103d503b60e9875b0cf6081c10180ed0b36054439853db8a1e14141f053d9a30e42b29ebc45d1a214f3e2b781c0a7970fe49eb46218c420f0a9e1c5c10c354ede0388106a49b37948af8d6ca45715141b18704a03f407c1ce520b83420454081519ba2ce117c8bcc45d1ba1459e29a852b0a4614c464c90b308b63252881d28b21bb4f3c14e50c984f2466c8af4ea3a19204c26e3d0712375312601d85d318924ad267dcea319f60fc42038dc69d47368c6d783fb1b5533ee67d8dca9bef169c2d480249b1f4f746844cfb87de37da624d07707852bae94585c724990b6e1fb84031b4501fe16d807f0a6a148c0ed8c4908950b6e5758c2315d60b6c03f90e51a22332620d929a989f) (ReplayFast.packedGroup 6 0x85616d83eb1a4e4ff4214807f088a06940cf80e104a608540d1834301da0edc2108daf1b4e009434a88708853024c16dc2db012201fa16dd3fd00a6349c2958531100e111416d918700da01ac033806909ca1f1c1a18cfb0bfe148a1a1c1a5033e038412980ed0a690b6e69393fd088a201c02982db06860f041db93dd20de08d40bf8d231a02321466a8d1d1a1217c403090d88783349c0d2819f01c2193c1298807042a014c67d84291aa236bc076c5d301d90d0e9fe8d27034a067c070864f042a01b4035806709a2148a16dcd2727fa08540d2819f01c2197c31740538f3e014c036841f27fa4f6205cc18b0469014e0138c2d00a6344468b845d28023212029d3fd01720f046938347066a0cf41a181a100d6019c14480531ad2370c64a91af04ee1a543c687c10f3a0b6c14e85df22a643ac2228253189e12a40ff822b05ad014e0338c85078202e419e806b068e019c144806900a606843e083af1a4e0fc41fb8da71ada33a42ef90eb088a074c8d784a918da1e2c8fb8cc28f830234212d03513a102e605c8d22878302e41e0879f084a4ff43e08dcb1bbe214c22e9401193d214e033845d193d1f063e080a510a5201e0cf81a5100d214e693819f034a4394403c26301c11f0687283eb1a4e0d1c0cf852b067a14c40d280a501c2094c327842900d6019c034852305124fd427687c70b8e03b429acda310a6369a214c19f034a038412981a3230e10a401287c10b8a03b429a8efe8f83369c29ac69510e910a6837842881db00ec076442983b613448cd916718b2370a1e0c027185a0f0404a807e8783349c01e80a5042902e601380b9085230b205ccd270baa02e499480b91a4e175487083c10f3e019c04685238f8214d429585230a6237946e8845d21651f061a3833d0516201a3cfc02718591dfe01d85d303d50f06013807f0efe00f41e0477f9a4e02e42ea91870c5d0f0661f879f188508560cf81a527ed02e6693869d1a75009e693834703460cf40d2807d0172009c10a83c10efe076c30289c30f82273c1da8445004a01c4147810f100d270e1f593e68eff349c05c821507d61dfc10a83c127aa349c10a83c10f820d1c19e828b017201f44e78445104201fc0298807021e01bc4ea87910ea2270c014802b18b527568af924d07f235a24e1d1c307f24f8467248078342040c8cd916708ca370a3e0cdd107f237921e0c0270172349c1a3833d076e4f741e0807f00e60a244ea93c9067a0d1c144807d021e275a1e0c21507d6349c22283b7004e4f741a381a3067a06941e0807325364fe49f98025051609e448243c19a4e0edc01393dd01720d1c19e828913aa0854693844527e6345c202845f192508561e082151a2113461a3833d21c50f063e080271a4e0edc9ee8445078213446298d09076e4f740d281a3004a07644e1802f01061d3484193bf0b260f0a268c3b7004e4f74268805900aa3232268c33d076e009c9ee8347051206940d183c1004a07649fd87c10172349c222860322ea201a1e0c7c10172349c22283b7004e4f741a3833d00a601dc039828913aa4f244038263045a134401780830e9a1d2c841867b07820f0c515848d0b2630c41038d8489a333846b28db51b1217dc2684a2b805e0f0c2c985cf040e35f24eac603225d201e40389d51b4e49340179142900f35644038db493ab270c8af87910ea2020c22f802f1925270e69f8d65100f00b440347c1842a009c03f87c100a6006c6e193dd00ee01cc9ef47c1a1ca01fc00d80271a4e02e403e8347067a270c3e093dd00e60a2408789d1278a4f223e0c07f00a6085405c8d2718d21dfc01480830e9619ec3e049c3a1ca01fc02982150172349c20c8c690052020c3a5867b14561f060298dd122be35a4038919a842b02e4693805b042a00a401587c113aa316c636882118de021c3a590e70bf231fc300845b13851f066938c2b042b308c1ea802701721f0410a9167233631662328de4842b088c0ed81a3034a01c401283b5042a016c041874d2106369c9368efe8f83016c041874b0cf61f02611c0b91456349a404c01b22151f06695915f1a0103b61e1907703d5009e07680271a22345c10ac45b1a55009e05c80270c0a45dc6934027804e03b469380b91456002c6b48d79184643da013c0ed1a4e02e410a8a2b0402009c0058c2322ce016410080830e9619ec8af917924990856005807f0092273a076c00b00fe02e4076916f00b2180c02380450092009c008800b0026349c2ea8ddb042a1f04658880781061d34841926c8f8301246ed8059004e46dc3a6874b210619ec8af83c3008e349c2c985d3040e35643a7c271225d08566ed80591a4e32ec6a391b709ba4a443a58db51b7219ec31985bd0d5236f42fd8807277e324a076c0b9001601fc02380ed1a02085402480270e9e089c40480870e9a420c85887c11b12490c6a147c1801601fc0248045008e14c429184af004e1f0490c8d468f83349c3e0929324de094c6dc8dc118631a748ae48099b5635346c988038ba64ac23e0c5d324c11d3e005807f008a32ba10ac00b22dd03b600591a30173349c05c80ed1a46104420582148c2f0764023802481db348c05c8d2701da185c01782148c2f02e4076880301da185c3a7880900a601cc3e08d6c90131d3c0768d6d00b217c49df87c19932450c404474f8c2e)) (q (ReplayFast.packedGroup 6 0x1c1e2a283630e0e214a98cd27b0e594c16023804505a54c0e3708c02a4db49b43dc530187024c2a97dc62d04794bd6147828b00e2444a975c02100260382974c56f071a06fa972c3710d8e154438852cf871a4f3a960c36522194af622f8718a577093c06491eea56b1acc97a52b18cca038c14644ff89fe11fc956c3c921294aae2ee8662a553436438c529f83ba076c1455293a69a0e342b792e8a523019c88952878bc2198a941c20f051943fe37e90fea50311fc27f927f8a9e0f2425645ab8b56198a0b9c83b02e608fe332934c82e71bdc1c2819b203a20ec9e782ef01c61ebc11f828e82db05cc0b6802485df0e1c2b78c6d05de06fa6c4c6fb1b1142de2a790b6a247002c0804dd18aae0dbc6e8414786de051c8915089905e1c126dec56f071a407441d90889a930b4c2f282d69a570a946a44149829236f416c82a91a5549ee2aa86570e2149de2aa8710a4db20ec63652678bc241aa885c14122154986024912ca07340e4818524d8a9e11220bac57502ea0732925c74710891cde39b8084a4870e4c19047078ee21c1a914c72d0ff1487e3b5839ca433019c0358288a41b059c99a520b8b5e16d433a50b38dae053c85952098e3e1c3a902c363207547de39283a8a15f0e342b790af269947a61c39338a3cf0fc47335175871a45d28f1c2a5060540063379000a2f302dc8bc470790721c1a8e4c82f107631728e3c5250391470e13c8f5aa3831b2c16a51a98c4a16f28d1c6010dd544860339120a33715a41c68c5d02ae42ba162c2c50699461e0938192a2f31d1c429517798d220fa8bac2490512419c0718665279e40649a6516f89261c0a32ac567197d07f632a81fc8353049c0d451698a9e4c628b3c3570e05191e3788d3c8c8b09241b886590e220b2c13341a9816e06a22cac6470b2a19128aec72d06e21fa28a5c14505b11c6e36b86650e3545160f88268a2630c64a01512f8cb609a21d5d0450755448e0fb82d2a21707dc16c51018d8e35ca387c6570e1d43de2b592e4a1cb019c037818ea1c3060c0e450d99aca211a863c7290d4943060b483dd09d142ce63690afa03206fa844cc6d257a06fa837c51d0a5a114281ec1df1b4d381e1c08e06903b4d3440e93cea06b34ec69e903e9d4740849824e1ba0ba214a70bc51b2645383e29c90369c171bf4126834c9c0f20bc41c8dfd98b635926f8c161238d37ae0ad930e9bcb140423f8b709bbf15143824ddb83460a9c81e4dcb8a8a0d8c6e581aa9baf141c0ca4daf89de065207dc0fb1b5d37460a393909b9741748184d7d839602bc6be4dc38d960b5a09cc139028e009268ec62d1a3935e62a78d789adb18b46b64dc1879211326dec36f224536e61be837f14fd36661a08333068e36626dac34106660b526d7c0f9004936ae09a80248d630aa43584da7854e00926a1c54f0792350c2564da3816602bc2254d99a09e487c1a64d9386fe0dec5464d8985520d326c2c3b5076e10aa0ddc15703751bbe2d285a10ddd360640c87809afb07240e5806f020135e61e484489ae70f2428684b29adb082c053823a9ad3093431c4d658f7e0e726acc50d26e135462b481c09a9b0dfc0e04d49872e0d326a3c1570ad206fa6a1c52d089134fe12789c29a5707e42de4d23854a48a268ec0a70f8107f61b681fd1a0309241334cfb8ce219cc2de4cef806e4a42674c6f7218d33962f893c299c30ff49f54cdb8a964c9266ac5d3249533362f792669987100c8f444538806114a65fc38b264d132e2ae84ca843b01e410e4cbb8b864fb265ac5d922010a460488290996311fc9c44caf81ea4e02655c02b27c132a62b792ea994b0dbc9814c9f86da4c020cec05f22d1047e0ce811e8e73075c39c42a383ae0a8a123c1d5048d31b62b78c6c98bb0e1c62e485386c6214a64ec03b24d9326603292ac992b15049974c9380724822648c373258132360269204959701dc93d47fb876e2b2a031c0630ff532261c99118990b0da40da46178bc2185a640c3b727b931fe2ac937e98f701e48604c77809e44c2637c38d203a20ec6374c73a65643148064c7187264e5a637c56f18da06fc36b814f09cd31b61c6871698d30d8c2a28733204206ac97d903098cb0dc40a286c705ad318e105912898bb159c9674c5b8ade407441d81bf05d61c5a62cc5610af5314e0699346989f083c3399066988703548ca4c3f8aba14fc2bd4c3198e231bc29b4c2d865e099a615c36f0369308e05580311d4528ae2b186f70afa431c3fe8665203a164407181c093ab1c7c84449cf8af6431438b44cb89e2132a4e1c395257521661a0833103e2099a429c5450359201e2ab81b68fd3198438747c183e208f23cfc6e117c1185e023826303fd14d621e84410a6d148e01785c51051087630890930aea08740e444d18aca11e43f484c8885301648f143c1884e46721a1c1a3034a185a16dd1c9040d08261738208842b01bc0bb405380de041a013c027185a0854029806727fd014e6938053042a0b6c04683eb27fa01fc8c38445215a0cf66848d1d07de344216dc21527fa068c0d2808b014a321468b82db004a0edc9eb42db990a0cf40ed93ab11f209dc6804215a7fa349c0d181a5085201fc222821503b600941db822907810856214807f0342444c214807f27fa349c40381a5068e068c19e8289042a319442b88590049) (q (ReplayFast.packedGroup 6 0x535e3dd87bd1fa71ccc81087b7107b20f48184fa18ae60e4c0e441ef8ba607ba745c25d0eb51aee7458fa11ce916662cc86ba9f7b3f4c7d98f8d08023ef27d0cf8d08123ef2745d4d71d160fcc7d054d787de0ff47324fd3a9ae3e841f68fd2a9af0f541fa94d6a9bf035422654dd805a020aa6dc059010544262fe9108a9b310041fa8f8ca9af3e641f78fb2a9ab0aec7cb54d389e230faa68cc7b0605533e296851f095907be0f783c6a99b035c1345077a0ee0f1aa65c7210e19408e2a384fd204553262a2857920fa40c29c0c0b72701531e9029173037d0bce152831905e5531629f89a4a4130dac904464d8c060f8231cc64d0c71530e32e86c30e21447637b8241223a32fa24dcc950d72126aa60c35b0355070e1c681c2a93b0e2ca41473d863a1cf2880c145220135662a98d589adb0c7c6b64ce1805a33829e4c355293906ee1c281baa2170c7c9e450f7864a442a6f5c1371bd50d1e1c590f6866b0d1c013863b066a09aaa5fc02d1dfd28ae1c68a2aa57f15bc95f531b86ae4c6a96bc38725ad473603291cca12314f484854bd870e2c5a90fc355243d0abe0d182aea6231584988857aa9771354a544e5d9cba100c74254b985aa12ac16954b786c21c0aa5ac53d0a7e22b2a59c35f035952c616b94af865e0c1aa4ec35f29391e7e3cf8b92a43f487c0d6524f826a493aa4bc5d9292d2a9e2b085630aba2a9aa56c5610ac626ea80bcc6910a60d0480b49cf8ac60e344e754ab8ffe15f2a54c07707cd529e00a800b01c1529630885bc968b2d142788b4ea91f3e0c72e948f1d09528e1af81aaa6234c443fe549183b25242a50c5590e21527e1c08ce8a93b0d8c57344a585521292a4dc40b1f1d34ae0d08d2aa9331964972413982724022a4bc04907a552561dd85b90b5e1bac276549386aa06b27c1cf831f360fcc7da549183ba099aa47c3f11cd13e0e1ff840b1f05523693c844ca49f121c927548b82d6478a88dc5d907a52f0629e853b17810bde1c382f693b71b845e342f7a2360bda4e5c9cb13b60a544fe5489954613c45525487981e13c45ff548586e24e8c38854838ac2273aa40c557089151fe0a79466a83b0c940a2941ca8e30764a3847498ac61d240de547d83ee0142a3dc4f523e551e60688024a49f0a9c927538b8ac64e2c0de51158d920b52252c6c12229128e25284a2a8ef14f429f853b14b151d639981aca8e702940894dab808a36aaa38c1db046551be7d38fc907fe39daa36c30f073951ae0a08050a8d30d541a98357146548760c2817f2439519e2b1938b037d51960c782c9032908260308208a8c726ac4d75453a8a62f1aa30c69d085d517e037807123c5369e8278da70699517603681129e1b09ec13b8f0c8ca7194c50145ad8b5a168436551c183b2077c8e0545b80de019c0c9480781aa201a8e0c5bb0b5247024d5c9ab052a26b2a2cc5630381515e2b1837f213b15f484e81c0a8ab2efc27b8bb4a8a713c45df538d8a3a04926e1c56306fe4e326a4cd491b8551462ae84c6903b20ec80e8249072a2072a27d37122e6351aa26c01700160532a25c5b90b4e1b42a24c0a10225511e1c0837f155550562a890cf0e19377e1b187332042214c6ef80b72829511682b8704a8870a84a10544182ce085c184543f8baa41aaa1ec5e50d9932c62a98cb0a87717840ff421598ee07fc2f0844881fb03f410a543981b204ec0d85123801a448aa1bc17f039150d6006800b01fd03f600e801701f950ce158834ca86308d411980a70c5d50be19281f7013a08ca965c35b0a864b2a50fc1990336287aa13c5570276509a9e4c15d27914f1612093c4a85b0c741d4542b82ae0bd2a14c57522b14e261ca9388a84f036c0d94b1396260c4458f542586ae1c12356c60d0d59508e1c2838d1751508612083590eb9507e00b9112a1670e54105838d0ade318c85983048cef41ac3198676a4370da490d541383e6504aa0ec50d2005506e1ba834ca83340ec3ba51a98c5246a2a0bd095225612c2a0ac63b04d14b361c192cca827037413253e7979a4f9c5d35411855a0c12a07c20b072a45d2160c2a105815036105839520cd4aa61c092a8a8174fec38c5409a72e1bb2981d303174d0abe37d82af0699500e2d885b70ce9500680e883b10394ffe39292fe8fd30dd43f453fda6e2417464a53fb86c620fc4238d65a0763592609c1d903b608d25a9cb5318262d629fcc1f301ba09a25a9c66f0cce2d4a33bc5a10ced4fde1b39051872641429fac2ab060d4fce1c993eb86ce0e9a9f4c6570e154f9e1888b7ea7c3029c0c9425984b21eba415c3fd0bfa20aa9efc33325e91aa635486eaa7bb180c2de4c138cd6304a9ecc331060d4f5e23c849882eb0e5c0ba53d58d524e7c37549d5872627529e7d3cf13854f46145831f279f0d0463153cb86222ea281dc36320754f261558c62a78b0e0c334856725ad4f0e07189c28e7b058c8c842f5870e1b8417a8c5c825304a4095873ca133177484c53bf842e0a229c8c2ab06994e2680e883b1b7a0d0440e53818c7611329bfd2ad0a5a434a81dc733204240ec15e9030858704bc161537186b6150c09781aaa0d315140979068a6731eec99ac37b0739416e1b185450e66408482d481d871a20726a3c3851a8d416e429905b0e094cbe1c3930aa64f1ccc0d553258bae1b32991c3910745) (ReplayFast.packedGroup 6 0xd1419f8303011208ec2ed82050dfa1bec8e585bd04760edc1a2833f060613841df87f51002315c6ec83f31b7d200649682e905e2337a3facc371ad60fcc6b344e1876e0d1419f830307d618b4270878f1b0e38943c9c2e912591e3e19b833f0df21b8e1d0872689c3358c66f8d8d1002367a1dfc5290a5e0edc2768345067e0c0c491894912b61b846cf8d8305ce33e2185c30b188e37241f98dac86170c2c61e83fd1b490c2e1f784091881081637d91a281130884115808907d60efc10284e125860c2a35bcb211b5a100c6ee430b86160d1419f83030a5214bc27286ec86170fac18586b724f20d1419f83030a021bb235bc345067e0c0c35b83f119c6359c6c582e71ace0d2437d833f20b20a2c40d8db68d6f53e41a2833f060636346b58ce71b4a46342e2867b101a186437d868b20b2374a270c205077e02241f5822b0442205427087cf0a5214bc276927922a6123425486b71b3e360c67c8cd32282388235bc337068a0b5ca7c833f06061adc6b18cdf1b1a32e46ce811923991adea7c86b719ba35ac65b8d7f05d6131415e8b668d6f0ba435b8cf7195a339c2e182bd0d4e1e4c8b646b7a31a1e3c3fa86b7098a37548a08cc08d6f0ba437c913f17462d9c37186b719a11386294852f09da0d1419f830309c237246c68d6b19ce376417384c117412056102808907d614a4297881509ce47d25a0c2791639205610283bf011208ac1108d191a0a34dc66b8d0308061a542f6918d1a1a19ec8a9880d23ca34ba1f4c50523e9081604483eb07d2081426a8eea840b02241f583e9234201a41df822b04422d0440a8681164235c42f891d304092c862038d0c902b0fac590840723a62052590c345067e0c141f58d711b2a380c1748bab0d1647546ff481586920cfc1458345060a36fc6b38d8b1b6e0ba43458279164108166b88d951c0637fc6d682e904f2171440a820496830d1419f8221045602241f583e923420c141a491cb0c120a2c5a08d711b2a380c4168dfe968308841f491cb0c1202241f5822b23420efc2068b4099072c2c5ad829517a52d061a4833f05160d141828df31ade36446f4882d85d2206e13c8b2287d302241f483be8f9f1f3c1fb84031b491f3e6e283f11b5116ce1fb8ddc87d306041f484e187f634821f4cdc9081a37121ecc5c31bd90efe1178d24811308ac110822f067e0d14a7a867b077e365c6ba83d919e202246e683e90616107c7088305105a52ea044c3bf045e53d433d82211aea439c0328c9922da44248af827105be022425c85b31c110fa6117822104560efc40d83b729ea19ec6cb8d7507b233c437e83490a660d2c294833f0a42076492e828b1c1217dc13c820507d20ba43568e1087d338246d88df90a4214bc2f085e51c0a3834256848f0d0e1a7c5a043d98dfa018492f82e722be17a410191a51c110efea7a90e70cf608ac11086fd067e0d143e7880f21060f6418194fb0be246bc27083e90df614a42978cdf190633b40338c9319f20efc67384e500ca1bcc8af860719e90efe37e8533069614a429081d9076e183435691cb0bc217946718cf3077e33da649cced0a5214bc36b82e92316139c1028ce704f2484c67a44e1a35e17c42708cdf1906324c67c82e922da08146738279083e4a6c67a4c938616339c0328c992212457c13884b90b6633d2270c5f10dfa0fa6030925f22a2081c8af8d9b1b3e09c490843d9844208ac3e7880f21060f642f485f1192653e21ecd4f50cf61bec1f494fb23720b7c04483d90c1a138437943d9a1ce19ec8af91b905be081c13886ed0dfa12e41ec9502811308ac68294f50cf6022469b54fb8442340a649c221076e1bf437d81d9239616f46b385e51afe324c0bc8cb687d353ec1f494feaa0748446e954ff844234540328d02a9f7088411594fb29fe340a92ec33f045649741db822f0dfa1bec19b85290a42076430486750b7a178435283a12a03162437854ff9a0a0ba469b54fb814e08841158345067e0c145c9525d883e4972a7ac22f044208ac40687cf1a4953c62d086e8a423181c33f51cb8dfa1bec0ec83b50bce16f21dfc5c9091e0efa8d2c2710cfd20b66ba82e906920cfc304828b1c1209e40538b1890370edc6ba8d970dfa0d2429986fb069614a419f8521068a07642f3841b0d5a16f470883050c120ba41458e0904f22c623e7c6fd0df607643e783b71036179c2de860929dd206e1db86fd0df6076440d85bd0bd2182490890c31b6d206e2f085e5103617c46bb8d7f0d22469240dc823237638523e7d4ef29e253e4a7b827129f653d43e78da523c21a546e247cf8df6019464c87910f9e442425c881b29fa20b48e58dbea9fb1a546d4481b80ca17148f08ccd10361a048a78df2a9f736346c585c5199a3642a7cc5ef0be235aaa7bc61f0d020412a7acd6b29ce359aa78c6fd0df607641da85e70b7a17a430394f10c3e1a546b754f1a9e253d430f86951be6462c6e254f58c3e1a546c854f1a9e20194a7a8d951b3e454c65d8d9ca9eb46eca7a8ddd1c061a5441654f5a2a6388441694f38d2a37b2a78cdc92376454c6ea54efa1864a946f446218b8a170c6dd44758b96188423a54cb86d6532aa76c06505b553ae12e81eaa9d3017c13b82daa9cf17141f89132a9cb0da40d842db8be20b6aa71cc59219a4cd2a70c65b0d4142461b0863f2121))))) (q (q (q (ReplayFast.packedGroup 6 0x329ea698970892315142bd83b5076e10b437f85a70b721c1c62f851b275a1b2c4b283b502f21242649d05d245531f63999021240a12548184c678d66049c6e54c5f87720ed49d2844b0c76315e05b8c3d9c3648aa383c3b9076a0eec2a784ad249a112c359863b016e1c1a404c80902010f1e24a83c6986b17347454597833a165c3214c2f80ae53723adc05b005a1d6a614c5c70c35309e36382f297d70d8431f853d0e092e969769408806b172c01a4b3b96763d2479d83f71e592d9e5b38edd09823cda5b3c4bf097a3b9a248c4911d8e123c7674491892612447924b4188ba3ac259dcb3b1e7a0fec7954b3b881a0fd47974b378a8e1622590c3a907420dac39249758b8e33321e2c03b078925ae2a594ca929346d466f479586c61e549154911888a1a7a480c45b18a120b602c82e89047373422d8e088c2717c434a8612902b09e421448018dfa309a3e8c6fd06920cfc33a81050c160a223c9d0df20e217bc34791e0806b00d41e1479188c21ec23c7c6fb0c1e0bf437546f392d6199c4ba46ad8cd619bc5f5462787f2346230ccc2f07e634322cfd0f1188a0ffc6e243d98f9e36c41f68de0840b14cc290844a825304a42cf408984f62af2031c20500c60fac851862680c7189c0318089040a088c0ec861107b2178469286ad0d021bf430c46ad8d5a187a30cc6910d1619d470940639a1a018c10281d90c31189e0318d148c4300bc86f46198bce34541ecc6fd0df60edca524089811230ba164c60b0dfa117433f82851851018e0448c2f00c608141118d2480c7081437e86fb07fe0b241da85e7220a53bc10282c92396183c37e86fb0bce0ed488283ff101a439c4098751077e018c8bf8d36877f116c696406380b6021401580631a4205f4662406399d6018c6f942c987fe0b2401785d129cd0b261ff85ef077e0b2461a43bf98be1f42164c4b907b236ec2f2820507fe17bc02d83bf19c613846df917f1b5a186463382c910261d44042802b02fa32f2164c6fd0df2208c30f8db30d020b2230cc3ff0df600a404391250ea236cc409861f21861a046db920b27dd138637d860f06021bca1dfc4b90df6018c1df8dbe87b334341ec83ff252d135e37d83be87b30ffc2f78dc6877f183c374430b8df60c2a102cd0301120814617430b8c1a134c37442c984c64a1a102c20506160b2433d880d077e0ffc26b830b2266187c2e194f2877f0b2433d880d0f221d4418585f1040a135c30c91cb077e01642e085c307b23854208808109c10efe1df841125390efe6e28609077e37a230cc20509ae0b2433d880d0f16420c18586210c3210442058da88c3317c430d929729f90efe34586188593016418582c907d610441ff91af22be37a46e2929b19350b2610286fb0df20efc18582c90c4e1e3c02c820506160b24409875122be10a4138879322a2338c0bd8083005632f23c9cdb70dfa48446df478f86160b2431386ada532203a313c6212529135e37d86f9077d0e8e03981008593016418585f1040a08b48af84d71bd21a541d182cb0592386466785c30056184e30d91a729b50e8e02c915f0bce0ed42f891b905be1bf4299834b0a5214840ec83a31c3a1ab46e980870e96439c8a39108874701648af91af194e472c37d86f90dae45443098cf500e6189c63c80810ea2204c65d83a28c4f016430b80af1c2642e467281211026333c3a891b689c3111463e44d7861610a413880870ea2204ca7b43bf859650f21d1d43d1c310c2e102822d1a490ba634390c8840b0814044823a840b0efc2708205066e14a419f83450a5e07642ed892305d2189430086270bfe0c14185879309c61e3c1d184d70df60cdc37c83450a0205f46a447938f1e2e4c5f78be10dc2389226bd02717690c2e1a2833f060a07642ed8923061620046ec430b87f21e3c6fa42e983b2176c49183bf09c2081404486fd0df60cfc1a291cb0b7a0ba46d28d6b005e135c1858815060a1e4c6ec48158df62cda26bc6fb09ae35ac02c8dd92286443a174c2e907e620b44808345067e0c143c988150f1e361a480c349067e360c4a9862d24160a2c70e82791222199c480482d8df6135e374816b0dd50ba637d8d670bfa0ba46df86e90dd612e426b82df061645b48b18c3485d30ba46b343bf877e1384102808903b2312c2ed882d23962522416cc3706920cfc1a286010bfe0c1462b828b105a31424a4c923188230dc37e86fb0b7a252462b8b2106162cde26b86e8964317f403286fb0dd2481c3754949986e0ba619f83450dae0ba4182892c92471bf437d83b727b91fd6301823a89c313846c591cb077e365c312878f1b411386044823b011230e42708d8d07e6358c1a4833f03b2176c3fa86250c4e17fc1458d9b04f223ee59d8667166d1fd66b186fd06921bec19f85bd11f60a2c6cd82790fe923ee90588158c5a254a3fac91111f6199c316898289c31bf437d81d9076e0efc6cb85db27b90efe044861504750b9e2e093e4840b0d1419f830301120d24294852f047608141df86250bfe180c14584ed09c2367c6c18cf91c3a0b9c40d44e1867e0d1418184e10fea20061a4833f051635ac4168dd28feb0d2419f828b0fea33746bd82eb098a2c8c5d28669173d1fd617487f5103633d23fac2e9098a2e82270c349067e0a2c1a283031ac6337c6c68d9b05e213145a043bf83b2) (ReplayFast.packedGroup 6 0x482c1dc83b51c1210aca408584894703dc251442b90c610ac905865b0c76382433288e11c06221443f8851107e408429e870506c22152428c665269a2142470c8b3115a2234444853d06c22256a22934c90c710ac90586970d32196c31d8e090cca16d42d783b7076a218c70188b3115a223433f85610a7a0d8407b839908da1c1444a882f085e20ec38c838111223e0c0e24863a416382431d865b0856213434c921b10c621fc29e88e10e09218e905842b109a1a6490d882f1076221433285610e320e0443148e186ae0d84470442ba4161a5c32d8e091b0a33b42154f8382fe0ea2215c665132e23bc1af85610a7e0edc1da846d12ae10ac277857b26221ffc43f838b0e6624340d680f7016e04426c2c53f24161a5c34c8e090cca0edc1da8ced132e23541c6931109de53646c28956930f069c7638e25269a124441f88ef0e6652ca450c8a10922261a792c0e326f13c8ea3a87fe9df7018c1334ee1876e0ed47cc8fb307e23f6a712ce2511110c6e944831a9d9f0d7c12f81ac9d8f265c24888b29a2f018c1a4833704cd31f668b83b7076a3c6c63e8f2a90eb11c443a491d915a4dc448e4e8b911e12444864e438a7e14ec44c4e2589222352433c87508e6219a70ec3b7076a38749c383f11c430ffc72d4e1d876e0ed47c08ceb1f51386e1dc83b50d2e520270cd0cd073935fe29c8d7e9c2b233c86889089c23153c25a4e0d876e15d40b293a1292938262aa8d7e9b170ee41da865b1b15380e1dc83b50aae03542254df98cb2340218dc3910b4e004c18d820b0742414c19981ff051608d434d8b209beb1c7c3fc4ddd86ee1b326e9c3770371154e2a984b49b630d946d84dc78aae4d826dfc3f31c8936ee1dc83b50cc2035c83a4db786460ea26d9c0a3032d327e2a884ae90b3216464f476b8ed606aa6d8c2a5062a0b5a6d2c3d71e7136861528315071e0c0a6cec1f105b135261c59310996f32dc2848d489b37420c64e4d97829e364636b84e89b1f11c44504d8b8aae037c2284d878ffe408464a4d838ac24cc26c0d0c50af1333e1db83b5199d35fe1dc83b526ed34be697858f0e3a359e1df898c9a5f21ec69785af0b4e0edc1da8ccf0c5d34462a586f907720eec68845858b0a26326b1d00f0cc535264ab8491112934be6c28cf49a2306846884d2996ce3b82690c57109c933d633e895299c70e4c86a4cad8d0218ba649c39121dd19f66498ce307ea33d433e8cac99c70ed467a83b71e3133762e694ea995b0edc1da8cad1f0a10347c04cad87f60fd47c84c93876e0ed46718d2119ba3ef47c78cad0d36116c6494d2199c60fb479d4d118ae614da684c399272d33ce28d900899bb33746798f4899bb338c1da8cdc99c70edc7964cdd87e23c72656ccad1f1e0fc47e44cad87ee0fb47cd4c939f9a0fb47ce495ba37a12624a6cf8307fa104c2048f8491830fbc1fd8e5e83df00ec0f74707880e39aa379cf1d1e5a0fcc7214585892222a2251c39903950efe2a4849109460efc2c2850f077e124425185850de616d42d78589222e19d42b888c10b6a16bc33a83b71e66117c3838eaa9183117422d87071d5d1bce2da85af076e338c79d8f2b0b1219d42b88f41195a3d1425e86f28e0f006c0108cdd01fd161619e85b50b5e22544a6854d12b61c1c2c286750cce3d02383c95b129a16d42d783b70cea199c7994585867a256c4a683b907761c1c2c285368e0f15cc46043bf89220efc2a688a8877f1c1c2c78f47076e3ce41df8491067a128c1dc83bb0a6e15cc28788c192b6230422e845b25251c1e19e89530922128c1df8707076e0ed4215869d192622a267cc5492749324e1dc83b529011e4e2a49116877f0cf41db83b500c6343469e8d1519fe34641df803b0d361a6469287931a5116162da85af0cea199c69644a3833e22a219ec3b7076a0cf2248c3b7076a1244251833d992633e42c2833d1a220fb46714cf9876e34541f883ed0cfa34922c2ccb719260ee41dd8cf50b06161429b4cf5876e33e433e8b3a996f324c1db8f3919ea0fbc6718f4e992732dc1db83b51a1a3ca478c8d0907ea1c1c78e44a3876a33b478d849119da19f42518c7d87e23cf2251c491076e33b433e8f2f080e3cb468a83b51b1e1bfc2d383b90b7231f435986cb0946156ca64897a98fb12441db8ced0cfa3cbc203897b0afe1ffc3998c7d10a6259405b8c928cfb0edc7958f47196e0fcc1f585af0b4e18bc752869d1e82390479f822f0452172c77f8f0b0076019433e94ea99f310041f68f2c99db124468b8cf5076e0ed467c86810d361a74690840507da3cc471f8f330b9608bc77d803b04ba33b4a754d21876e0ed478c845b1e45345e1db83b51a2e3c641fb8f1e9a2f0fb42018f2e99f333cc2484cf5876e0ed479483ed1e7133ce1f58cf18b5e169c3174ced9b024622675c40b23cd324e1dc83b50776153c25a8451024e18ec649920499cf0c64a454ce583aa075c3ae4ce39a2e34643838f4699bf0e640e44cdd80360ed4052939c999f028c2164cc5876e0ed49e04cbd824e481265bc3b51e3532b62d785b90dd1124624889528e0f16142c1904489231c1c3ff8c5f092213bc2a2897b0abe15ea248cc5f0921329e1c0839c892312444bd4c5f8a92317a383c3b50e0d12461da855f09221ffc383c7332042214c9c0922a89231244653870712c9)) (q (ReplayFast.packedGroup 6 0x242429d88a08b7318641db816b09d214042d7832913260e0419e897b0abe259448d853b06a215ec3fe88050f7e16e2365c31924b1186600988cf0652264c1c0833d12f6157c30c93311952210442287430f6e25c436594830afe145422e94508d97006c19e897b09ea254a33ec993067a25ec194855f266221143db801b0702520c2bf853d10ce382443f461992e2006c19e897b0652254c33e84f50a2221ec30c8dc30a7e310c45446199326224419e897b0036254c27a8329070211b4075857f12121ff4402881d0f7e23b41a985b9873a0086187938880370ca419e897b0036333c431850d111216bc6e180e3130d006e010801b002603fc4c345af8026233a2d3d0070b0b21d4093923a8aa71314796442b89861ec21dfc33d111225ea19ec791067a254a009c013077e25ec2858d2e877f264c2a986f90342004c2a890450aea0ca42d3853f077e10ac2d785b90702316445994830ffa0c3c374889110760d1c1cb91d91211154e2a985848b4f22a42a9c55300250efe277867d12a6333c43d40138026264a1dcc39702c60c64935401387720efc4bd8e431c1a18642d38397205a058c28d88a912f6390c2d3832910d616bc2dc86e9002622cc187830724d60cc4a25870d0e22195c3964619877216122d3c329070221ac42643b987720efc4bd8e0d076e169c4358f2c8b4f38344b883bf12f60ee44b2855f085614ec27884791e96347c68d846124450ee61df8e0d0a22169c9b1818706ee15649b383bf076e0ed4a258c7f0e2251841dc45a7877e383400985af0b4e16e437487290d963d8c7b088910c320a9418c8ca4877f1e441df8d11067a255a4b4c0f727351e462878d2e8aa730ac2d385b9036a37742a9432b8ace1bdc23c853b0af21ff441d87e30e2e1c4c263832b0f21250e6bf8c58923b1b5c26548d58e5a1fa2459c53f18b2433443a48ada03a20ec8028d97266122863379310911f15842398d81197d128e2ba84a29113380c721487586aa329a248c5770e590ee6009872c8653004c4a1431b86c606ba009c329267a0c6c43a8c5f12f60ee42af857d0ffa20ec48e80131112223c2488ec711aa32fc5158e8a911f0ca46dd801291130c6c43a8c5f12f60ee42af857d0ffa20ec48e80131166222465f8a2b111d21d6194801318be25ec29c853d0a7e32446dd88ac86370ca418d801318be25ec99e8dbb08e222821dcc329002636ec62f801327e60c6c392432986520c6c62f887512f50ca64c98013201e247462f897b0ac20ee41da858511521554330853f08a215f405b87ff0cce1ccc67483290359247618d8982862b0e3c18a490d8ac232fa477c39120cd223606982648637004c6c5831a910b13bc67a4315862a49aa435c96509e225c242ac38b22392136448948287b34bcc5f54013802621ec66283d88c33263448d86b912c90f6662f92c70e4a004c43d80a30226006c010836b26ae4144083431ba4121612009c953002633c463e4013802618644a9867d09de317c4bd920908560edc00d83b9076a00841ec93a5249a1a8428d85390a220284638811301c6041c18d9495029e4e2c71243d992a6317c4bd846d07b120269ec922487b318ec013861912a619f42778c5f12f648241ec884d016e111c822855b10aa14f4979880890ab13bc47788ad0a7e0d7c7918578909b18644a9867d09de317c4bd920907720ed422585390a9e157c2bc87fd0ffe20ec39990211012265c4b48347121a43ec48e48098e0a48ac1b0888c802718644a98c5f12f6482400983b9076a0084070844b089a153c31d888510fe21344358561245611b483e90ca8c33254c1dc83b529020da42ab867d18be25ec804818708da0edc1da8e1d0d3a21522dac5eb246d0f6621583b719f237a46e283d908ca326a1ecc3b719f237140318eff0df216d42d38521076a0ee4224866308960f6408486191b090f661db8dc5085637a42fa83b51b52018c77f86f90b6a169c29083b90892198c34083370b5e16e4010880925aa1a746f083d9246d33e637c85b50b4e14841da83b90892198c62f897b08da33e46c2c3b5077214842248681066e0cfc1d3869d076e0ed46928d0d1a2a17bc91b4d678e821c1267cc0630a52148421583b707720eec6ad845b23d933b6031825d1dfd317e62f87211acd32de1a48efa98bf15242c685711ace4d4c2d785b90dd222447b14987930e10ac1db8f2b1d56117c79949878856261c22e845b1d5d261e756842b08ca3d02498c1890751224649689930dc225c2215c42b12f60efc4c6842b12f62244905889986ee1c743874891a41610ac4bd8cf90cb6382444883b50772152422592eb126202dc34c86651132317c4b48543130d226665b8d2e912333b4905842b12f633e432d83b50772152422592eb0c7624c434c8e091a5e199444888ad11662224a3483810ade1c6441f90210e0a150465b889899db482c215897b19f21a649634931885625ec2da85af259219fa470c31d20a5218e2778cce90ab3e647d983f31d05214628d84ec8aa70ed41dd813f0aa510ae215920b0d0216d42d783b707720ed44288e1b29021a647cc8fb31fb63b842f785c5246e3bfc91a802f1d06088433f8f7704e253b2428d20b1c1210ac33283b9076a3b1c2b088a90a7e1244674857d06520e341c387ff1c4a24c439981ad016e112c28d902c8857) (ReplayFast.packedGroup 6 0x1b3c89584ae884b365415d8e008617375415d8d8c85933494164830a876b004ca3891a886171be469e8089066e0cfc18586290dc50c2e00980630dfa1beca3885bd0c0a08ca164cd251a7a022419f833707420b2419f86f91a7a022419b83a10e520c2c2ec80430a160f4a185cd3d01120cfc19b83a1076a1a7422442c98a521484a8042bd80c60b246a28d5d057a32ca164d0ed05760afc65c41cd8baa0732102ca9f14322a149fe8a98839b1a74331418580c6358415c8cd281db0164a6e408d89c62f82044cd3d0df614a419f85210df214bc07682c9008602242ef931d030a062c2c484b10d9a0c843784089859202341128088811b14a419f94368113167c18580ed10c608141a4833f011209c414582890cca038c94d808d0d6e09747028dcf1aee171c34a94ec811b2bc49498a7481130c2c07682c910c602342cf82050852073433e8089084a09dc22e8ab90b6b09746e7442588ba35aa044d0ad0b82182434f80890d5a35ea0e6cca1191e16d46508c8f1936328c64b85c70d2a097403282db15e21e4453a408d8b3e0b241a48529067e01ac0348067039a0a240468425190d19f66f08de31ade171c34894e88b3f0c2c07682c910c608141a4833f0b3e01ac03680670eb60a24045867d04ee26f435b825d08ba373a33ec78f1941167e69e830b01da0b242cf867c8f1f326c1fb8c968eb735d46b583f71add19f60c58b3a8b3f218c10283490df60cdc294833f0a4214bc0bf818b0b123494112867d0b3e0a2404491df09ce416491286f08cfb35bc2068d708b833784702869304ba35d41a4833f19420a2413b8abd23a61a7a2dad1d301131a7c2da80890b822af433e825d08be328a2e0c5330a5214842978277278d022635b8de90112326a2cfc349067e4a6c14584298b3e10a22dac6950d22378a2cfc529067e042440d42c981da08141858d3d00c616d42e0878f05923bfc7b38d531866352c2088aed0d3e08dc22e87cf19150b26031875b0b3e08dc411880f216207440168c451882116c1648c5090474a946f18dc50d221f462f78c288eb737847028c4b1b9a17341fc875a8f1f170410286fd0df2177c22286630d321e3c4118de08f1f004c3c7868100c61bec2cf88e315e2192411b85e9041e30a455c880f0cde42c49458c788f1f018c3e845c1840a018c37e86f90b82177c22286630d021a643c787d19dfe352c22d8d5a8f1f096c63a8c25250a31aa2e0c0630d6e1e3c2e08d571c0a373c34a92848b831e3c031825d1aa6352c20885c127e233323e7c6fd0c160a1433f478f80c630cc12e8c4c8b6b0c2c2da46b799da378a2dad0a3105910a62998521089d08160318349066e09942228cb681db0c2c69284491a7a018c2da8eff1b5203b46f485eb0d1648dc6d486b70816062c62240ed9b52018c77f86fd0df21a641028c45081603b41298677255609c46f68c9d0f86420c33d880f08521e3a076c40b00c603b477f478f99761e3a102c205067e1be408287d10b524eac835929b04a61f3c07645b5889234f429985210d2a343420185b510ce1a644a5844b0fa321ac3e88013007a0d1429780af243921ae03387d090cf34b443185eb0806214634a92368b6b34f418584491a1a100c34a86fd105a21442da91d118a116d603185b518652146428886380c633fa428c30b105a1a5494290a31a2920b60318236903750dc88f44498a4214cc224478f9be61e3c6b74627891a1b3a30cc6910b9600ec12e93b48617089c69e86fd06920cfc313830b0c064a6c34d90e286170c2c0318349066e14a419f85210df208c430c828b04ce206c6288dff1bd2384c33e840f0d26238c4168aec9037018c428881b1a9e35c462388011bf521460318eff1ade378c12e82790d0e214240dc0630d1a206c61b8c33189a09e412e8851957a236c416481b80c6103c40d8d771aae213613c85f700b249a4a6e481b8a66148440d89230bb2112240dc06311c623e412e82791a810c2e1a4833f06160a2c1a2833f083a0c34681884d103634da426c41d19ad206e69682f1103520b63148922903b0974174480184ba20b2313cd3d0026345403186fd06921bec19b833f0462200434d869d0c4a18a414582670b7a2134313895911c623e4337867c900308c468a8801103a189c426c901188920761a4833f05161ab4696470d8e1a2d2c3338b508e1b19bc3358c0a8d5b1ab447d467d80c6356c12e8e128c331a74a0345e18c021ba22dcc01304d6099c05790a88b5f09244e18395069a318c013806f0c76006c13343bf80260e5412482a5207e376c0d28335260a0094a2f93be87770d0419982d2876f096c88143b58df21c9a1a1c013018a51e219ec013019a455a194c0130bc24fba00dc013068601fa009c01b110a004c1da85b9077e1b5c2d786190652264c1c0833d12f60edc1dd89650a76519c0a78851206d004e1da85b9077e1b5c2d7832913260e0419e897b0026157c721857b28ce1ff4402814f203a1efc70a88a90d9621d462d892c877f186400d870c876b1864194899307020cf44bd855f076a4cc4a4188450a7e1edc33e857f077e32c4a5a89431b1d16e630c801b0b721c362808cf48b731b5c2dc8993067a25ec194892d12ca246c29d83510622538a2dcc619076e05ac27485010b721c323c8c34720324342386c32913260e0419e897b12ca))) (q (q (ReplayFast.packedGroup 6 0x1ccc00c802301424d7c472811502ee06a40c74887913a221c80d88ae93073c344c148db923623e446d49bd923624fa472c5b10b52076c0ec80a10a1e23924cbc30f13190a1e14388769327143c2c742878b6e16c40ed81d91e263c1c0508e4b005a13747ae8113050e19e24c6c5b10b52304ca3880a50c5d261e1ba8df893073a9c13c8eae921f0e041be890e92fb04a44be497189ea30fa4a1c6b3128521262a1864a906715c40674129825218c62a4935e8b9302dc96543058b6216a40ed81d9063e50c20e7c317106505560939326825322942d885bb0dd2260c4c7838112da159c182856713121514424838106aa073c97688cb27761bf43ca89530c96487c3dc814f02aa172480e883b12e20704636934d122e02ac36e86d90c6204a2182c98903b6077c1878309060a053c197839712ca232c48b9419037d25960ef81d912c9260e452898f130e21d43dc883b1305261e1878908930725b462e892892f71ee480e883b129525c60ed81df03b20c648f1832f12cb0b4c0a291c092c31a742264959910a3a7412fc25f12b125261bd837d12922404478495984ba3a6a4abc53d22cd254e81c839c92974b3c958934c927b158c29f839d243e1ee405b901d127925261bf837b116d250e0939022927b4dbc0e0490183b607741cc890091ff158438c48e58c5e08da46fc5591ba5236e46f88db11ea0a6c47f48df927a237c14c88e4927b0a5414b893c84eb20ec3d782750e3124b633780eb268920c612088309247128421f491b864e242646b887691f7262447d8916920303dc14448fb8d72258247cc66106ea5242379c3670cb65242102c2050de523b62a492f685eb053c17a48cf8622233a471c1db03be460a46bc0a128e1233e6ef933891530dfc1c088d69123053c974419f833e1be41bb904e911342b4274488584be096c780487f865e0c0a43dc09d03e608ca435c6c724a1219e30191ac90c711b423889fe9067082c85d482d8cc21c92411c8c11cb1206e147929f01f51bf680f81be802b005400586fc8f9f0a9418c82d68f1f1bd42a087a08ed715cc2da475b87324462235c3d708d518e612886388e830e6407b81c48dfb15cc27c80f3038d1bee2eb90868d6f0da42a692b70d6e4022378c55d0b811b8e243816f09cd115637b845508b61e8441f87128da7144c0e046b79f42011464446ad8ac214ec3a08c948653092484b8289209a0ca4132464b86aa1dac43a46498e66408490290430e05189e80e90d08c330e04a414093813e024c01245f9805e101402c93d2808b02bc02280128bdb072c19781b68bd309246169066891701cc1f142a3a35e122c959411d823a0b8c151876302b1170629d857a8b7b481461188528b6b15242c645b382ba059c1a140138026409209cc0130271166600994848a67004c81e452f8026369a294c013282914860098daa82db004c0b644f9802637c20a4c013029103ee00980fa89c3004c6cc44db8026192a25ec01319f5126e009909a87b7004c1ed442980261922212c0132745030e00980c2878b004c88843458026441219fc013219d0cde00985bc804b004c01242d587c60b2626f84db0a690af603691d684df170c2cc91ba84271a549244205840a38fc1f78e3c840b10241fe8f18811b14f42b08d668113170404682c90c2a0224031823c811b34f4044808d0592018c19b8529067e148437c834504260e84378818705a6402428585050302135c0e48cd7060e47cc1024213a14634541fb8d1883a311e40c2c541093502362e090a30b820f140c2852f0a66018c294852123da07442d982130dae0232109c5c1030a14bc03185290df620cc6b041d180c612e425e84bf1ac2138466c41858026022416485c104de16cc0ed80630dfa1bec19b8529068a14bc2e382bd0bc612ac2de82d30bd2183c30e84e3101e42c40c28b7916ea07b4109803716ca1b84669418580260b242e380890b8216cc37d86fd03b609bc15e85e30b7a17a430e88110fd62034873880f21621be40318345066e12ac16986d3091a14bc294860f09c61acc1e2818505aa17e425e800117ca2f8c27c81d1041e14f4a5b8b35061720bc41d834685ab363415c8cc0830b06146cf42bd81120b242e383c50b660b5418582bd0bde44cc406881321ce1d448da8d050576338467b817918a90b560318345066e022416a85b316ed0f1613785b30592022403185330a5214842978d4f1b2a171c30c8dc92266203c85890db198e12ac700842524de07a40198c31088a10a2137c5b30b820b24044826f1b5a428c0318d4f0b8e1bec37c8dc919aa44cc1598425101e420c85883c50efe123436985dd085309746fd426f8b66170416480890c32218c68684291b1a17bc2e38523226609bc61c880d197205e487389488853171c37d85290a5e4abc21486270a4637542f6803b0b8e1bec37c908321620f143bf81ed091a0acc36985dd0b69189e2e386f91882315466a91330566203c8418627078910a62148d148bdb203c9f688331bb110a639f92af0b8e1bec29086f90a5e17bc66a91330566203c406908321ce0f148da848d0d5a334421486d30bba17b2356c17919ad186685185c08bdb332c66985ed0c3116ce16485c10d5a428c2d98dc88d5b0fec20690a31b8919f682b8c6c8b83022403182c90c2a08d22cfc3112669112696184e48853) (ReplayFast.packedGroup 6 0x79e7a881e71e6e25d47a241e781723c447a8861103d6108430882850c6619fa0f0ce4901723c447a8803703c21a4466e878521621d4440781e71e6e18440f58c29185e17ac7738f5b05f64a9a0f5c3eb05b9079e1ff87d080ab3d4442690b1101e02e478885c71e8a333479b8611057900ae0f5802b1c92106c0f3402b83d60fac0158f0500063d4402a92a307821f0a210cf5b0bd61a2c61443c180063d440158f051da200dc66e87850ea21a4405c8f1124fa32ac94284131dce3cdc5658f4c83d700ac78280031ea23b4401b81ea8547337412e90dc83d702e478881eb1d420a8c16ad0a31e6d07ae2e381ea854717bc2e384451eae1a449d98cdc8057000c7a88ed1054600ac724822105a90a8e1518e4904420a8c72480031ea20b5678891af0cf620340f380031ea234cc69b82bd00da106c3048f5b04560f0417382d51ead0f0678b8f1100063d447688ee722823d7c8a981908547000c7a882a3076f0fac1098f4485470a8c78890a303cf3cdc0bfc45d1e89000e2ec8ed100063c141118f1102fe3d34211822f1c9200ac26e8f5b1d4a3d8a0bfc0031e0a08bc277822d032d000e76880b91e2200dc2ec817f1e9a108c1148e49044e3c5c15c83b7094e0f4c0248ea104b6079c3c087850eb2000a1dbced11c923d7c677805b031a107479b417f81723c440bf82291c9105fe277807d044e065a076c41b0a02122a05cc4211e4e174c72480ed1e6e0edc7588cc91eb63d141e08f5103c2080405c817f081a3d321dbc5d31c9203b479b84211e4e0f047a88f450d2a09dc8d783b70f1a3a843ce8445053a17e612e8f5688433d142fc8eb10ba639240768f370d2e3d6c94d83eb08423d442f888508d2f174c72480ed1e6e17dc3468697246e3d44210873e8d2f03b479b85d31c9201b41f584030f0e3d422fcc5d31c9203b479b806d1e8a114c8cb8f5083d7096c05581ea8ba71a5c79385d30bf23d1234bc02d00b203b479b86971ea2171c492915f235e3d6c758929b07d6184a492c02d0f1642c4426d28b19ba1f0e75084451ead1a5e016805901da3cdc20c86970f863ac413b927d0e9a1d2c858867b19ba081c7ab8593088a498c75047c381da3cdc94d884d1eb51a5e34b8f4d081e3d1234bc0ed1e6e10642ec8603005a3234a5d8ed11dce32ac3a684dd21623d6c8bd8cdd0d2e3d5a3a7c4051e8903b6076874f1c920fe47a2474f81da1d3c79383ed1e891d3e49285d901da0fac02183d3091a3d141fa8f4d0302454c4108ee71ebe3b442fec03702321d82076c0ed0f863922076cf45005a24942fe806508b63d6c07685ff0e9a1d2c858867b19ba081c3a78f56924b3d442e38925124e392401686138c263d12493c9250f871f0c7a249259ea20fdc7a247ed8cf648cc8d78eb08f8717f422e8eb10f863d442e38ccd0fda20349198ea08f87117475889251d4248cc3be87c3193a3c9c21384451eae08c42e68cdd04ba3c5c01b81e91da20aec2558f5e924b116c7ad85fd00ca078405b8c4904b63c9c2138925124e1df433d820704e231841348aed0d363d8a493c0330bfe337493a8f571ebe1a5c81549258bfa1fb47a885ff18923c9c2ec8cac8fdb1a54575473fa33a1fb40c08f4d046205e439f8f168fdb3cdc1188ee71e2e1fb46cd878a8e7f1cfc768417f83c208041e08f510b8e209411a817f00c23b9a48bc3772941242e08c82eb02b123c61c0856128150cd609781d0865314140c392270dd1085e1ca82490512085c37c83750652030c0d1939086530dd437c839504920cd485f832891df028c0ca486b8eea407481087fd284a1a4c2be43c78a0221aa01cc039078d23061fe88c091d3100c675408180b20202173c5eb05cd234602c915e919f1a5ca1f46e38aea1b8a45bc371184d21c62aa94c2838715bc0e1434986760d2242bc64f1ad10eae37c83aa8de712e4a3d462786b24f12270c56725ad04e61b7813885870d8c161434986921382182ce190af5077e31387fc83bb0dd433092ee81bf035c897402791d207740ef830506ce524431d802701be19640d488ae81bf0d9c0ee81d904ca037c4c481dd03b20d9c13280b7292218ec61e88a4860b23a40ec830504d2035c43b4305860a23a449f8857065e21c40d486f290e307740ec8265016e18ec32c887703ba076444688a5187a262242bc63b004e07740ef88af0cb61bce3798857053221c2457c6f928351bce0ec81dd111a22dc452836d122e1bcc14c8985119e2492379c1d903ba2234452890b119e23c418f898c860b0c1449f88e903b623bc3799402860b23a40ec8877120222bc18289871152249c1aa81d903ba22341ce87bb1bbe25f446880a1127922be0ec81dd111a2292182c877120216dc2d881db03ba0c1445783950cea0a2a457c8af124f0c3c46b48af92920d540ec81dd111a028447c897d127a2342182c1d903ba21dc446890103b61bfc6ef88b702521dd4197836d0512245c07188cf060a25244574925860a249a467c355119d23961928964911b0dcc44648db92f64eea13dd2cf04f64d3245bc1dd03b2035c13241eb806630ec0f548af916e5164492488b86a60d54445489d8a1e445a443c2a128550a1e2b988e50b1106a60d488771202236a0d4c87712360cbc14389bd11b60e544cb81db0b6e16c433a828d01c60de44038555110e0d54396839d0f76)) (q (ReplayFast.packedGroup 6 0x23ec0018de50dd10066008891b0032232c49f88a910ee009c1b086d7052a008c1ce830f11c62412011c1d90f721eec80e902101aa097c088942501c61b4a00fc91b0b6e07647b08f03004e096c12e825306c23a7c7aa8701039a20e404380d518261efca36885e803324a42d885bb0dd6000c2d486cd03b6006401180a91ec2007c394817701db15349af40a98b5216ec36688fb119637944c7919b12d9007e78782f11dc9004648d80a9027224fc008937d10ed004609488f91116004400f80b701c2235c050830f0226229407180ed243e0e7428987b9203a070446540ed8a9603b209cc93f01522424452830f12ee21dc29f921f023f02dc9be40ed810a0a1a05ec5730173142c59b40a99236021e04383811152243c4808880810f217c4a2838d071622ec48088f4810b15cc89b408386de201a040c53d25e6325202dc36f11c9015623f84fd09cd00ae0fa8d008053140c89d401380ee424a001c0131ea2000c793802908063d12014c02b1c92000c793802f0052004c2e88f50806b33cc0e44029806a3c440098f5100063c9c8d58f5b0c1600a47ab863300aa1a0402d82850cf1016e0098f5100063c9c0158e49005e3ac46af927c80ab004c30f8f50805300a47a680351e22004c7a880031e4e46ac7ad860b0056392401785c50d22186c2f78f3700f23d1431087cb0ea6020c02b909309aa3b9a014c013000600ac01484ef086500d60158e4900063c9c01780131ea21714309402b9e8a00d47ab802b1e2202e4782804103b2004c7a885f100063c9c34a8cc300aa114c7508f371d620424057861704c601b48968447027100d60098f5100563c442f880031e4e1714348861b29d2203c758908300ce00d47508109015e3d1486f8001230a0b6a015c0131ea23d1434a80031e4e187c40790830442327478240298056204c3a8880d0cf6016c79b80031e4e00a4724802f00263d4493e8eb125360b747ad8611102a3c4202dc0031e4e00a472480130a463d42015c0031e4e004c7a885c52266187479b80131ea217c4015402980b63cdc0148f1104423c140098f5100063c9ca738d9b101d016e015802980523cdc7a2805580263d442f880031e4e17146668695101a330c3f68ea0805301540148eb080ab000c79380131ea2114c7a2402980263d442f880031e4e171494d8f5b104a1a2c000923480270154724801300523c4202ac0131e2201640018f27005e016c8a1805480b7000c3a78f2680ab004c788805900063c9c01787c500263c4402c80031e4e00bc02d85930b96081c02a8f5680b7000c1e18f2680ab09c40098f1118c2470a009c0031e4e08a4724874f00063c9c1118f050026366c3a6401380263b440018f270452392401782231e0a076c93e8c2f1d623b9c0228c491d41004e0018f27045239241138f1704463c147a284051005000e0018e4900263d4402a82291e2101560098f5100063924014c22f02f1004e0408003014e3922001c0ed1ea2016c77380031e6e01dc85a4003800603b47a880551e0a08b478b804d00b63b9c1118f1100b2074c4108f4d03b2049c6988d35075e0ff40428eb1008a004c75080a90052021c39b882b21ea1d343a584bb0eae19ec8b682e505c2047c05e80bf06be0904196408580aa3c140768f510006088c78888211e9a0ff443788dc80b7000c0768f5110420154782822d00fa053c0ca405581da3d4402d8f3724e2015202dc00301da3d444108f4d07fa016c01680b91e2205ec77380850e9a1d2c85890e7236a17d47ad81e102fe3ac20f0c28518c233747ab417b81723c440ed800301da3d444108f4d005a01340908075004a3384054874d0eae3d145a081db008a49cc75040ed876e0206001804d09563d7c2e1808101da05ec72481e11e0a00b493790b1101e07ac98e8f5705ce3d6c0f391331e6e01e48e941eb83c23c14040800309563d7c0bd8e49005a49bc858880f0f06207c15d848d095209bc2098f4c83c305ec72480ed03b6000c2558f5f0b86013493c848d0952428c7a68f37082617bc3e688291dce00a409b814500ea3a8401280cb18ed05ee076817b04423c120bdc17b1e9a03b4040800309563d7c2e181e1000612ac7af82bb24de07a40198ea1088a17e20f0d0b1101e202c16a417b800612ac7af80810b8601342549279263a3c147ab869104ba0aec0f487812162206440793b90c8503b6788800301da12a493c817981723c12076cf4d01da10347a240ed8102185400184ab1e223d7c2e182091dce03b40bc8e4881db0c3c03e823a8103000c2558f5f0b863c5c0768f0503b249e424684a90456087c7a68e491e22104c02c9295104a203440888131eb619ec3f58751235e02047588ea1253601145b384fa81db3c5c05c8f11044a392401680ed000605ec7738057254630d43e140ed80aa089472483ff05a9015605c8f108057428c788400380563cdc0018f511e8a0fdc0018f5103c203b48a98f5f0b860154782822b04423c5c788820903023b9a076c1e1014e00ac79b80031ea23d341fd81e101422802015c1e100aa3c142f3802b1d62000c7a88cc9083613ac7ad8f4501da3d3420691f51e9a123425c87ef218503b62f380ed09d507860f08e4883cf10447a241e180063d447a28411042501560158eb100063d44768803700aa07847ab81e7101e42c494584451d41) (q (ReplayFast.packedGroup 6 0x23844754423810e069c2a682072402049c4c885a9010e166c1f584230a821bd419f83ad07660ec44a888cd09e6066c26e44238b1a021a18ac08707d60c542a084230b1b1c844c5442387d60c542a08543010e108c455907901aa21f2211c31507d6150c043833f0846224c90485928847021c1b5833f26ca1c3c2118864862b0c540438723067e25442378980862b26442a4858d0ae6156c2c784ef010e0fac1d683b307621bdc2d485b3114e06643d984fb093a1f8436b86e1029e1264495812f062916ce04383eb075a0ecc1d7920106d2049c1d284990fba1f8c2ce84c703361b8445c45b18dea1b5c27d4315862a24622d4c63112dd16761d983b10dee159c3d843eb87d6264227dc3b3075e13ea1f5c08707d632144b143eb87d6229a2cdc6310ace15bc44d820711890fae2cd808712c62334285838d0b1e06643908723131626042a283ea8b37021c3188fa125da053c4b7892b0ace0f6c3a1884118b9166637b85670939164e237889e877f15b41df4585a69a14b622f92ce8a5348142a29214810f021c4a0449d87660ebc24e44dba0421ccc90289432061108e237887280ab15c402a4087932221e41d9808709de108c6e39365100e049c4c5836f1232061426d4423810e13bc37b83ad07660ebc1d888a70332141426d896f0a86159c3d987e10e86126424b84c9098e049c09786b3029e1b5c370891912560a9418c94b0810f21e42a49117119a15bc0cd83810dee0cfc4a883b30762108c4c0930d13160d5c04388a70a8a1ec41d587690f72053c2c281aa810f509c043452382ae351c3bb84c8884711bc2114521809240a228ac3ab0a27130463644238ad60ebc1d884228a07139430682dc893f1bdc1d983b1093d13ee170928e89f34d8c4c544a985be12a2275c6ed0005137692d849889b7142c4b144cd8dee0ecc1d8856725b6317225ec165128d0fae37b83b3076215ac1f544bb8a961c9a254c6ed0dc2000a16ac3c905aa1acc6a194cf0c76315c869449f868e15ac96d449d85c21f94264449b8d661c1431d8d42867f0cfc2b984538a1e033a223c72327d50cfe19f88cc88531604094433f867e264c390894110f20cfc214829b0a1e336c4754429867e264c38e898088474c0433387d887b70ecc1d786e109990eae0cd83b3076214643bd81be86870d5c9dd433f8a1e0cfc1a1858f0e4625021a1c98b067e143c2c780cf0a4e156c1a183ab08464b4409f83da88471bd40cd83b30762260422384230a8a1ec44178428888f1bd40cd883f05c2151442543ab93160cfc1a1850f019e156c29385250dea066c1d983b1267a0eac3d887a1105e20fc4c0850f019e149c2c78423085348ac31d8d7907b5108e99588b0875715142a08423112e4ab46bc90d3028a035c84c43438a1e44d219fc56d13161bd419f850f03360ecc1d8899107560d0c41f87750f6231b43b4882f22ce10a44b18c95092624649b49205114d10a689e896f09824ba2212c0a3031d108e93f889687870dfc2ce859b107e1dd43dd8c6d037e463c9dd433f867e0f0c4b984218a1e20ca1f5d2db26150f0e19f83eb0842229c9b483c30ada108a1e1c3c312b9108e37a819b075a0ecc1d885410f661f8424b86b912310fae19f83eb084344f44b743eb8a8a1bd40cd83b307620fac1bf856d075614643ba87710382214c0718879016e106e051810c87d7143c2c783db83360ecc1d8896312821c8c2b6898113221e3c41f932a8787153401443c1887205fa1dfc3af0762119c439866711050ede37a83b307621e8c98d88450d0e1c6219fc5690a1e066c1d983af0762262c37a83b712560eac3f284c9029e0d0c28c87b30ee21f8428783bf067e229a1dfc3ad07664da448c83bf12c61ae424b43bf827e0c7c0c84343931615142a088a70686258a1d5c98b0dea143c0cd83b307620eaa1dbc98b0dea15a4287819b07660ebc1d8815709921f941d5c78f05c2258c2a288a70687321416d9134867f0eb41d78f2d1e3a481420d8127031d0cf696c87b2866f1acc4b542fb8aea4bf2173c49d0a2a127a172c39504160a2c46d8341061e42ca13dd01d107609ea170c3b107661e8216dc3c90a1a153c09f8d59004e4714241848102f20324049862308650b562a78dcb2062049c41b917923890aee0399040816b079c90b80b4852704cc0f3428796fe2fdc35c8c1484df170c946416d8ae605b40e4425f82c64e6c0c680ef01e605fa129c65b20e5085e19c8292840709dc02f82028427147498b40118022085a022c011008900560088014812700440494209802216ca103c0110d6d07d600883be83d700442dc41e780220cf20f0c0110685076e008859883b3004429441d3802214820b6c01102d9073600884f8829300440a440fb802203ea0d9c011075506a600884da833f004425e417f8022126a0bdc01107b505e600884288273004421240c38022030a094c011067d02a60088336804b0044012406180c245c2043c5490b12149c62180d5263e23b202dc1450a1a009e6bc852d2559008e0d881b3065e146c0e4401f8aaa4fa2008c01110ee246c4808027127e0a54482401981aa0452008c011123616dc2d48019201e007c331872703b23d64783825d004d007e0d4819e8033004400c83770b5216ec99b93670da249ea00cc01100b600442d885a90b761b344c4801f0032) (ReplayFast.packedGroup 6 0x488c1aa84c9000a1d9c19e449d810e1584003853f07660ec49d487ff0afa1dd441f8585117911a600380870a7e0ecc1d886f70332158491184ef07861dc49d487bb093a058c43c87410b4e001c043853f033211a224ec0870ac2001c29f83b307624ea43ff857d0dee066491184ef07861dc43dd849d08da218442e886506aa0e041ce9007099a0c3c093886d02ca4f8224ec0870ac2001c29f83b307624ea43ff857d0332127c236849d11e62484251c0f728e512760438561000e14fc1d983b127521ffc2be846d0332127c266849d11ee128c49d449d800e021c29f8199099a0e1c1d983b10dee158491184ef07861dc49d487bb06aa0e74803830f024e36cc25e819088d3127c47b43c3800e021c29f819907660ec437b85610a310efe09394c0866f001c0cc83b3076214a2170c35502ae15a437e407d8c6a4212003c07d000e25e209dc3930aea11a46714023a84e032406d81cd077d001e45389910ac21bdc09d8007066e0f0c4b3887d0a7613dc278895512e6008c05188d303360b843ba80d5021a038c96743c3a6ca21e21d6c16920da036e06480db00490eae1e494cf089504ee00393371315001e09d8990800b001c00283b30762066c1bf87b107561ee40ac82eb073904ee19b813b07590ede4b784f112c50ebe0da919506620cbc06680c107b50eb64b784f509e20ebc1d684d109b90eb64b784f109ea0ebc05a83b710d20eb468383c910c90ede1c085610a7a0edc439886505b612721d7c6f50a7a15844b784c9075e0f0a264c3b30762066c96d84c889bb41ec8fe813f126d134606480db09de07344b18c85036a04fc49a832f238e4ab205acdc701aa155c05a43c3a32a0f0a05ad427026602d2264c38d0a29127643684f110d10f0e46284f1118504ee2b0853d0dea0ecc1d8813b036a46546f2832f069e1acc9cb8703105e1ec40cd83af81aa213a09dc561066e13bc4b184f7027605949cb939900460cbc1bc839907860ebc0398101015e06dc28e91390dae1c5c41f9021192a216a1d7c56107660ebc1d884e90dae1c5c41f8d0f0f1d0f0e9cc8165027a4d1c927818f015e024c4a8413ba4720f0c2b0853d0dea0ecc1d887b10275119e09e924f268e079c0b4808b031d0f0e0cd88cc827720bc64a89188047008c9cc813b0266105219ec3b30762066c3d083c2866f0cf44c88087066e25bc29e86ff0ac21bdc03e83b30762119c4668c7109a1119e29e86f708cd008e0b293972732008c19c832f01e640249c681e6866f229c27c849d12820cf44b789910dee021c2b08127114e04fc6388963119a066c19b449d9322021c1cd85610dee229c19e807d07660ec426e849d26c613244b3853b09a3488c3948d3889934d8c03e8501099112762b08127027e134424e896689a30eb41d984d089bb0eb41d9897326c64cdc093895d09a314ec4ad85c089931ca47a7449da6ca21a2234c0450391119e1d983b10336158c911442388e215e219ec33d114d0fae0ae816703cd0f6e6f58415039a071219ec07d0aae21e462180d5206e06dc8368dc7284e0cc41978133016a0f6c463897f0aca257c48a819b06790f6e09383db07d6262a05ac1b7065e10540e285ed02c202d40e6441581e603bc01243eb8766230c0c288b487b7157409384b9075a0ebc0cd83db12ce0cdc6858d131a3e0fac20b817d0312534449743db83360f6a1f5c3b3075e148a1edc3b107661bd429e9222877f43940e2433f873203ec0e2433d8dea0eb41d983b10a821ae419e4337875a0ecc1d8853b09b90c56079939485cf14f42bd40b58a4e02d2043c97900fb0b9c03e808711620da4403888285cf16a4043807d05ce0c542b4833702ae24cc1c7814f07d6150c0cc8423063a0e949a98331132a16c4183433787d6150c0cc8087075a0ecc1d784c9093a1f9437a87df132a0cdc24b431587d60cfc279895085cf0cfc4a883eb00fa13cc46c8315010e0fac1d783b119123e84071814f09a101f604383eb075a0ecc37b858d0ace0b9c0cc85430b3a1f7403e83bf09e6166427d8499092e053c3708127025e1acc7d088b91b6222d21dfc5670dee0b843f28087067e22fc7d0814f07b64bb4490407d8b1a159c37b83eb05ce150c0cc82e10eea16743b48423010e0cfc03e8d4726e224849a1891280fb0b9c2c683eb0a8606642ce87dd0fa60c5404383ad07660ebc27984150b32126403e814f024e04bc0c6832312310b9e453854905ce16342b38423010e0fac19f8207077e22fc27985b2877f021c2a49201024e4cf4173858d07d60cfc1d683b3033616743ee849909e62192173c08707d61504173920911564cf443e42e78b1a159c18a8087075e0ec417387dd0faa11a423380e30cce322444f88c9267a0efa173c2e70846164a173c3eb0a8214e404383ad131625ac35982e7024e4804453458d8dee108c18a808707d618c41d6858d1136166c2a6820724020da446281270b6e15044b993650e1e25ac2c783bf0d6613bc3eb87df05cd16de3188087040e23140cd854d2402049c21183eb075a0ecc1d887b30fc212642c9c4ef0b1d163637b8423062a021c1f58631075e0ec40cc85430ad60b843eb846908ce038c332866f11fa0e4485392d4884718c44b78423114e26442b386f7010e1c8c39083eb0332150c266859d05c224ac417883f1316260465f87f7120e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc25746838a7a14fc53640a98dca02a230dd0a30c35191685192c3061101ee1ee821100f518d63438fcc8c371fd42c0c23b0d0608ca248c23b0466176c75244658eea407439990210ffa20f21e5c3c71faa1a2c7ee43c78d0e1a447eb43a3855e17b2136c35d06b629320f2c413080e396a02dc05b13f5077e3698f5282eb0d8c41f8fd3108903ee0ef900c812715441e3406d879651aa02dc17506da403ca62805b0492024c136865b03fa495413380fb295a02dc06580d903ca493c277802528ca019c0368eb31e722844232845d293d09b6049873f201e016c04981751a7a34ec81f866520c241640018d09295a28444f989a5136e42bc1aa82eb255103ee1b6826c8127016c0ba836d201e15dc24887292932261c2e581fb016e03eca568555019619140f280930ca50796a62857b0ffe1ccca4989a480b7016c277900f0b021d2c0ba85750cb6451428c833b1af9016e80794c502ea1d2c32d81e50c3611fc0a2805b2262467c4eb8a110d8219bc3c88f5d293e416489c83a28c3707947a7874b0e9a05d20f2c74b02ea403c2bb872903ca184a2c0d4c50c35079682486bf0aaa52640b2874d0c6a1b5c274938f03ca16023a6c61d0ca51d2e2bb872d020a1cfe8748f5c8e6f051427f4613936e184c5084635a98a186450841e582ca17e49c7865b2182113c0f286348b034124362865b0b020f7c31a912302020f4c06590748c6b493c1b690d50bc20cec13645818cb602a4856800b0b01079606581008127493c04941db8aaa076a0d9ca5109ee295a0bac9fb02ea07942bb81b30e6e07940ba8635141d1cde80789a483cb403c4f289a50e6e0794807855f13ca2694a62857d136e0dfc50193710ed2407441d81c1257a28420f2d00f13ca269439f8737298a403450193710ed2283441d81e513ae0d1c508473f934a18cc50141b38fd205ec396407d80fa06ca39dcc9514d918d69408c6709fd05d64fd81750aff11b450043a388da26c217dc46d13c105d680794c502ea158ca2b857d01c61ff4402901d0f7e40140a789e506a2167c9dd89f3061e03ac9e789d682eb26dc4f2900f134a15dc2ba863506ea05942bf847f0aa20e8c28082fb22b2140c30681750d5250122bfc6530afe1cde3ff87330e6b4dc45014635a98a157c2be87ff100a18d43df847f0b3e1cd428085028e6b05d44f947318aee2352388c53b14ad16f62de8ab28e1f14f429f8a4c8e0314fc29d8a488da70fc479c43a3834219642a883750e2214040b281e507451ade1e780dd08991aae5e18b7326e2293a34bc12f0c95193e5c3864f17fd140e0b285750a0644e2341c5db0c5d16061e985808cf3280c32fd3711349193e9b88a6e8c873f6c3418fe08c6b1ccc81085f5134e28149b889e68c674ff450746238c4618cc1f88dbe8c673cbc2058e3e8c473c6478f83ff1c79188624285ec8c3f010c026818e8bc3178406580248c3b0c9468e461b93f626dc4eb80eb1b85185e2b1909c8c2b2dbc5ec86b9177d184e3c889d68c170e043fe8dfd100917e628e92568beb279464a8a028be3280c50786b913c917be152830c8bdb197c32780a88bc3178401245eb8a7a14ec50242c580c60b122f2d38711d238847c0443b87020e2ca5e43a38df215d423f942905f61af429b860d0dd604a40ba843b074517861e291ee8ba7428c94d90668ba305ac36545bb864a07c4048937a8b3f0d442cf40d982d216ea063c0c701b1172e32c904c83970aac45740fb8aea0e640e581c902de03ea2e2c5072181170e23880808b7b2a8c35c8a868b77057c012430b86163252049c507004a024c9b645b99262163a156c2ad0bc11426105831f282113461e4850908590f066e08d79004e529c1e041e5a092261c2f2824903420e644578c4f0d56067c42b80a881b3036401241e383c6079426840098eca00222dbd14f051516ce1ca93408b63302c9718b9e8b530d5c81d93ba8b4f04f46ce403582b604cc01a459d86b606b22cdc7f715e5166683094328b270cbc6be458d816e385a296c373287113ce82b8c9489a3134427945298a1a0b52291c733202d01461e580508a3307c48094515868e298a27dc3471815001600285bc8013001400444f9800a1cc2279c0050fe5137600287f089a3001439d44cd800a1cd2264d0d1169907f61cc81a10cb60db412481fd24aa362468b80dd033e376c40d422f845e1a9225ec0fb2575127e3868f5c893b14fc530449b89361c0a234c3990eb607240ad80fa878711c4333949e877f11c484843b780ba03941d8c73307610ece359919e876300141b18545240a06b408c803124c90bbe1c686f70336407441d82ef0f5d0cf61528317216506a61248395207e45d46c48d17043206a2043c5450ed220bc767922a800f0f2c9ce400593220ecc1d88087000e4ea441f80050eea4d342b0853f066f1ffc296857c800b001419b8c7111990cde19b833d000a001c043853f07660ec437b81990ac2488c27783c30ee223344b784cd12560c740b188b703220efc48c4337867a021c2b080070a7e0ecc1d886f70332488c27787a3106e0f0c3b8898b06c60cdc42990310e0a049c05b86b30c7645a219ec005010e1584003853f07660ec49d487ff0afa1bdc0cc92230eea20fc1db8c710b0a2332002c469093a233404383b30762001c9d4883f1b0614fc37b81990ac2) (ReplayFast.packedGroup 6 0x39e073805d07610f461e880248137079404d470b8662480a37ec3310249079637e81e510491bf6200840d081e397a32cce7928de0fec733409b9cba39da047c09b011e009228cc1dd06760dd41d041d783ae0f1606b937c859b06bc0938191031a028c288426b832a0b340c7426984d209ac0fd833b049607340e481c50a4a03cc42b83c4876b196428c80a1064a0ed442c41d3a732493c20a41c7839a147428d81c9038e0ce4079841503a604920ebc1d7160d0bb61c686f7048219bc075875d05da09fa312d24f2732105404b80d10229075e3e09209179a22040eb87c103b70dc493d86bf0d8a195c0cf86390d3e18940ed45598e3e36da136d39b02c60c5418c826c894f02840c6437386b209041b941d7960e2dfc3e092090ab2075c25387c082f7140423f817b0a59129e32b80a128924df407780f301a205fc2a881cd1bd6063c0c683310672438493d84a70e7d15665e6870b27ce0d640eb93370f8222045328aa9182e21d43dc883b203a15bc2ac894b0dfa1b5c981820f041a053c280817b1111220614a8b548aa31544440470b8f82075c2a8888316aa195c44546c38aa21c2c35086c30d7a067a449c0f1274d1d2e280874a9117028418f820b22164ec4119886d0c52002c0ff487f866221fa424c2ab026e4c3a0ebc7c12412075a2acd26d10e9075e5e6855927ce4d945328bf7182e075c424455996fe220c2ac896916a915664419365182e29945548bf716aa075c2b78543298215643b44883852a2f3213dc27b26e1220632b886c8e37113463b89588ab30e3480e883b259e4ba4071814f270a1c6c2ac486d83c221b23e0c7c1182121f6051850d032d21ee3e8883e8faf06440ca81370286022c012824f0fad21e6050903290df199c3358b5889c3138460b47c1960e1f04437887786d64d5a439c50d1a8521be5e68c1105362c1a235c46f08d5174636b85d090db113422783cf08720092434c21923311f5e09b817f03c247ba3e0c29716a9197632e81da8ab30e543eb422186ee156499f822085230a441258856876b1f0412686bf076921960518dd68a5b140c9cc44e18dda4c0c00143738cde1382136c0ef0142215c0c6425f81420c7c12f41b1864a09b2069c3730a5a034c0d8934b02661f623e2c3eb031909b613681350f89218615083112855217e192900290b71d0407b815b02c2030c9a5456b8416442c2b5831f10b52176045802490b703d4078887b004909b6124826c90af04d40a080248b77053c8c3426d8b7609b2428d3cb17011dce3b98d46877707c419283ba83af2dfc0978bf683ab07540eb87ae909f199c9a2484d824e4b7a425c1fb004920f69db8236906702dc052482d8aca4dd2415c66911290bb617681c283530db40d4464986c6192213dc27b0ed1206e40d83e09053436499842e186220b82412cf911f92102473c4823a15a0b74a2e481b8916206a0e5c249072a072a40fd48f129a208a40dc60921460a3236ec4330c0610b2002c119000901560a780548db314f4a1244dd8dee0e2ca4e87b50db21b7426e4819849e1f92128cad9052a2c9a0ecc20b06ee270c14687eb04a2076239cc34106660b5a26ec73909b920561e189f0902731744f948118dc2520a407c9db1719203662e8347146d202e2bd87fd100720ec3facb31068e2f6a3f9cc5d151d0bbe04383571c0e0bbc12b922a8fe311dc3d847ef83ee08f2052c0a502291fb601087688fd719cc94147e9841608e23f2c395220d086e10d828c8fb303c407a80248faf082c8f589c28fab0d1c55a47d3829e531a3e8c38b0dee510a3e6c1050e4a3d7213ccf4104f23c2a3e5d1271d491ac68688a24878f04e4358409598e62d8203dc09500f50b861c282e08757153c1d542cf8d260f1a162c2cf058914261ca85088f8b0db499645a7864a169a378c4f10de10efe2af83be875b057c1d6416d872e05b2254c4b90951172e1ba85ca8b9f016c504456b8492270a0e7c395039d00e62e7803888ab15ac22a47c386aa254a37ec37f0df90cae278832a8f67158445647a386c6535a3b0c0370ec107d61b681f48f430df41c0837f15051dc629e83570609166611d908b0861164629f8355060907660ec81290d32245a295c30f0a450ac614a8b0e84db030c82342539b020d1a110c1ff0096011c46f41eba8d209b456140dda79206b202dc05b0ee24bfc02d877103d631c4129824907224bd434d80dd22260a1490c875881bb094c06e83670722164464941eb80b61dc4470877100b615dc87d8c71072209241b387250ea6088437c907321e607ac97a859902d2418429582b08b330e44124836720e6345c2cc92f48f1f029c31687588a474084291478d8ef626da3b3c3870ecd1e0e33789cc8ef703ac4eb4777a1a2275a3b8c05b18e2184a291d3070a451d9e1c589cc8ecb19a46a446d380ae33ba2e9c47114190f362a783cd095d14c65ad866f18390d3636984e88563092482c82b10ba614c41a64759864e08ea2e9c4ed09ce141c2e945918492418c1068759033d08862c88c9321f609241b3872520be1d4c830904920e6099c3689413064e083406582210a0205fc3adc0d903251d6615785e08ea7196c416474f82fe065a3a6c3850c2d1d2e23f8c9e8e7f146c8b043c5868204941e246eb8c0243e2369c4850dd50eee1dd90468d531834354403f8086)) (q (ReplayFast.packedGroup 6 0x14c04b810a8fab06dc51247658ac211b4129475b94f21d9453e45ff8abe15ec3fe883b0fa9169e1b18563279a519c2bd907f000911961b18464876b0e2436c42ed83360d1c41f8843108a1e5c3bc82ec85971e4450942b197fe13dc5f741fb859607ec2d3852b0aee0ed439482b106da173c32d92f10bfe53821dac2b1076a173a158c79105610b4629f853b0f22296a165c1fb0a561e445ed41fb8b4e14ac0e381fb1549092e29e853f144507ee0fd8a950496229446c424b80b626aa0fdca9506e249ec32b92e5136e236497880df1156092c16881fb0596028c283875a91b30a5453d48d78a7e14ec50d449d8a7a127208ec11d0f5d23563c88bfa919320fc1a345bb905e20dc80e8747037e16ec902482b8c7e0d8441547d38142053c9d745a78fa614ac2d388c911a71e4460e48c9853214aa2d3cbd30a561f4c2d380831496230e29f80fa8fa7071c2958a9505322ab236cc0eb2799169e4648a088b33153c324452b80122c52233cdb30146049c3e9819487d7049c46143bb89e213dc59a4337827a4d1c1f584a680f74a24191813d0776129c050916b0225002603d8009038e2a044eb8323066e2d0c94488a90837140420d433788ce28fc2b1832306ca14f40ba832116c20ce49a68c690eea0cda233d33d13ad106e050902e87770c8c09e94e5094e030406680d8812b141c6d9407b838e0eec5408b3100f62afc4eb81f101bd01ee0048467147e0254277835706fe240c2b1853d010e407480281c100f62d0c00282d50e66229c59c407b8ac60dfc2338a3f010e40740e080e3200a053c4eb809509de13c427b87a308362d3459c80c501a2493c051859900f60092233c46718562d0a233c09509de13c45a6846713ad02561ab837f0ac6066c29e86f50af61dc43ff87b70e6640844ab86d90d6614ac51f80951d9e2afa295c30f194a0a7c19682570b4e2afa1ddc0090a7a071c540856313ae2cc45ad837f053621ac55f81c118a6038c06b8a3f012a106c5a181450775106e27b841b167102561b6837f0ac614f42bd85910a561ffa002c05d000a06aa004c1c700122a045af855916b64d9c04a48c3864606fc0a784a68013071c461800915022d7c4698b4d09e22d0c45b8b6123362c8a469cb310f42024c2b184ef16862d8429d84f71672275c9b380a3147e234c591831902d6064c09390070ed21ccc80e883b0ffe07049a6845f2015234e9b38a3f06aa028c5a1853b16c21e8416f860b201623343dc8598919b158c80e883b0382232e22f934c8b334ef4187862d0b3100260e3800915022d7c2bb8b31169a232c29d88891685232e1bf85630336370ca338157164622dc5b08b430dee4c4423c812d88c6488a004c1c715022d7c2b184b90126240c5988b4316c20dfc29d94830af6370ca3387ff00ba1ccc9b38a3f0b22401ca498119121604b4055800891872d7c5ad89d71662230c33080d72289232602d89c091870a6c55f48bf8d0e023204aca3f0a7e0252312c4c500050f6642086e10e86131a166c55d15822d8c1ec8b46838f071c1668b1524862cc21edd2791b690b3645f83c5118618945c386251592189445f933d14820d1c41f87330a7e06641c586f70aee09041af875d053e31c41c9832728924df407780b701a20f6c0e682cc918f022c0798112918b037c115c22b2629230e31281c716dd22fe31289e4917b44848ff48bb8ffe1bc21ecc4f107b122e60fc9114915b266414b89a28c4b071c45692430c4a2f6a45acbc709ea2ed2458c80f2001189613686250dda203c00148af921a31745c544c78a7e066423c84f1098e0caa456c1c7248627ea263c455098d19b623684f50af119062788a568a471b8452244dd8dc227ca0dbc90d14cd04ee2ab9201027606da08dc38b0dee09041af853f033230fc988949d011a1ff43ff88050cda1b8432087af0e66339426e811b0355071e29181c71629148e0e38523078a0a5456448ab81ae196ca4680de913f1ccc810889e8cff2c8c2548b60838f071c29180830cfe09b4454cb61169a12a4591467f83a605944508097028213bc5b08a3f0cfe0632453c46d295519fe18788b28bff1a9412685ff0cfd09a60f08114838f148c0e38269114e0e6c398426984d2229e45482b104da4d9c1cd85770e5a1fe445348a9856209b49b3865725ca229e388837d052a2b5c33784a926222c0427788a0838f071c45385228a2b203428a48a7873615dc134872b020a3d748be81050cde3d72134c0d706da196c13448a586da0e6c2bb865b25e20934452867f0bfe431a452c72929c1071e29188a5206e4d1c06680c1038d229614a8b0f0a460a54518853f068e20fc399811f292522860e9814103a6059404b818e8a47148c4eb489f9d9e1b62291c9e50a461f9c02d9367298a0df444d94990aee284491888a091370a64506489795ee13dc577488b807a44b2444c3710d8e4c643fc47118a7e1c42291d2390a45220e14a89c48a47283c3f382990a451f9e14a89c88a470db42e789a5141a0c9430e852314021ffc4b8478f898a3ce2265c6e118ba1f9c26542f78dc20bda248c20b01424b1c9ab833309211d3e280874e89230c9c1c8878f09220a2a440c0f12891216606a81108f8b465409f87c484b3151437a80870f2a096490f4209841221240f047c182ba4fd21d5c3c921a610dc22692ab0755) (ReplayFast.packedGroup 6 0x79e0ed806c82eb0a941ca87cf0d9621a4181411d86e20c8c3644051823a06cc08e805105362fe2028c11d053628340ba84ef09e2079c60e8c0700a2073c5d54051a49e028c29f837f06a6158c305857d119a1da43dc94b329464eec05b8127061e064c028888103ed05d629f837f06a6158c2bd83050ffa0c3c60e860b27122eaa08ec11d02e908662b1857b0ffa4074a3392e9070a2e7208ec11d0a7e43ec6398bda839f0e540e741b38536299a0bad0fb149501b603687cd00da28c40368af728ee01b40d9881903f60dfc2b1817508ca08640e087ff0afa232c587421986c61ccc810916f035507ee1bf83630dea158c0cd857b1b86519c3ff805d0e6633940d680ab076106ce586806d808206cc51081b300da51dc02081fb154608643ff855f0b8108661af821883f706cc0208ab2836701b4a3b81b314da43ec52585630af61ffc81083610e0a1bd43fe901d03360dfc6e18771200a095c071814f0f5e07ec1718a44836701b40d9947706be158c177c57b047f1ffc10cc73320423b3c38241b3a8ee01b40d985630af60d7c3fe901d1b864014071814f043207ec5d742198c1630820d9d0fb17b1047687d8bd280db01040368a2100da0104559811d00da010455190fb09ee15dc54a8ab5153a1ca42b0838102ea1c64332862d0d4504760368041156601b402083bf155901b603694770aee06cc53690fb0e520474525836114de0d1470387050c7618b4352411d94da0efc533406d823a283c87d8bd917fa0dfc1af84ef09e213dc6108c0d17da028c49e830f0146493c4408219032605a406c81e100d908660938857200e0f743d98768823b17442b18577023a43ec3948a03177e0dfc043901d10760704071821905620bbc5cc831927110866051810f016e30f431d86a1047e2ffa08ec35f0ac6066c27782b309e205d423287a321f6224410c837f010e40141ce81c100ba0c3c08e80a10b7508665ed945528a631b496780a3249e1b5c07185c504312246508889109de194c19280a703291ad66398bdc83ef07dc06c411d8dea0d7c818922b0d6a095c08e45d1a1f617445ec88a58536306a2e8d0fb0ba22294a2945d1a1f622b414d8087183a20ec1778c6d0ba22eaa456c3bf17a5229614d8bf909e2301a0e7c20b19cd052e15281cf0296318a431cc73142119063208a5e8fab1f54580481f990a0b6c45a4819a1f62b923b9ca31161a2b5c3b990308fdf14f429f8a328fab13c457b47cd808229ea3adc0410e6f43ec54a44a1894214d2383cb89172214ec40789ce8d931c7c99146c5a90e5224278919b173119c6152920d10ae06960d288188cbb520439f91be80830104050804105b31d040b0815b01ee08660f0810a80830e6429782a502c60ee418c920d225208649cb902d2736149407c8857031a049419f804123320b622f7cb9b18ba3002036c1f700d914ce283809f032514be1cc9397091328241e3c9f3095228420eec24903b90d260018edf098a3caa096c19b0af61ff480e838d2622520c96792e9098604b21a2ca45067a29ba106c2190bdd052e0a7891c811f290c1688ace80a32204047810f01ea0144012409983c200941e7814b013251f200dc23b047a083400d834504760094299852f041e43fc1a48489078d18260f0844c8b4716842d1865c894f523c40f894d11821c1a24ed0ab235911ce1fc8fb487d7218c7a3434581321fba0a4c7eb06de0cec144828f0ce20d143648148869b1b5c263421b8ce6086a1a0c4a9148d0cee1a088b906910b461af853f035507ee18b93ce819b4234066828c826b0d3427240fb86e2195c93d86c50d7e067c31c828d0d3e181409c40cd8512418482f8609069102565db847317a901ee066809503f60d940e383230ab228241908c0d154e0ce41bc8aa500f6297c6348775037e07040a780e3094e04d408840cd83f615dc066832307521c942e7832106760772066c1c70a5607ec04a8aa5180e03341f5849d01f503361f580cd15fe230c51740cd980e0c8c1c4856305a214fc50480cd0af615f42398519290e44045f2451986be14fc334890d215e20fc0a7841b8e664b8425342d185a20fae99e8a0885a3297414b8a2e859718b4218424b852e29aa04ac1fb0a56092c16582d1064603042ac924f0712025420d94770222038c9e6879105610446089811101160782168c52b04961e4450842cb83f6092c29582cb05a20c8c2bb91f685a3234c049832301820b4407d41e789ee2fa2066c7ff0e661ff480e835f07d606aa060d24f027a4d1c06080cd03ce0364045818c8597071c295824b247215dc28c82cb0e6e1c94081886301d63b02165c05b28ee22b43ad83890ac603ac0e0846505951466125852b2472024c16885188eb703ec46a451981f62832125c1fb0a56071c12542d3812e2172125c9b706460d9491c82d30ab2092c1d08339012a2acc2af85190afa11b45508a1922ee0d1a28cc7fd0ffe20ec634834714490256283809485a715dc16986ff0f9a19bc3358ab085a715dc1698aaf0cd61f32169c3230a3248e404988d706460d9416984ef07420de404a82b10cde33a4238846d1535025604a80a3014a044c21cc04503290b4e91c809311ae157c2bd87fd0ffe20ec39987d50eb652cc1af80b70356049c9638323012a024c1b283a10672129c16982d724f21c2483a843901b2))) (q (q (ReplayFast.packedGroup 6 0x13d45f641758a7e158c2bd8dc30ffe038c39993792925052e0418149021e2b5c5808139a3362c3a087c0930106008492785010a7e0284098814f02d240143ba8733292602dc08780f1013104c605093ae823f43ec09c4005905e20dc80e87470009024e0108c2b21f6292c010808321f62b9404a85630a7e024c00d8bd9023e04c42bd411f86be1ffc399811f0359006e0a480a1064a1be41b887f925ca319434c869d0ca21bb419c88930035024e29f8021010643ec19280a10292158c0a2850108fe024c0c9814f17b2076c0df85990ee9051e27788b505aa292a098c4ef05aa22d208cd101116901760e081bf00ba0464098875f09f2247c0ab8938800b06fc80e86f5033607040ea8004812b00840418c2b21f6158c0a28577064a028404a81b90292051c0a581cf114a0b9c14d84ef0326053c802901d02e9073e3ff873320420a6c60d853d284a3b3c0d9414b8ac61fbc0a59005029e064c2778b0d03f628c20a4c325054a082c885920d285e00940788d3e828f1c3c2b18ae5028e15ec27788b50326053c5ec8149039d076e1c28b8c839f0d8424d41478ffa1ffc0a3901d2042073c5f58b8b1a8e2f120e7cbc902ae2e3a0dcd0fb2451025604180a1064a00846158563028a140404981cf0326053c04a9005203a052c14d8c1b02eb021c533414b8fde2c344358b0a812b43ec0108c2b0126051c23f85010ac60514387857d15ca02541b0919f0d661c0c0a4c82f203a0ac204ac4ff0129051e2b187fd0ffe40748109005037e0e145c58b8f14861fdc5674083810600840a28325028e04740ba8a09037205240a5853d141d052e1bf85630af613d4507814b037e1dd481089570d6635cc500414b89de053c9f086f2829306e41bf814702ea28240108145023a052c19280830ac61ff43ff901d2042351c0e080e30dda12940a48339194a1acc4ab89f48373051c0ba8021190a052c0418563041e06e429e8bd88373207c2bd41758042051c19285010371051e01080830296051c0ba901d1392283c04389a482eb50741bf839b064a158c0a28577200a05d40e0814f01c606440c687eb0a0202441f38a090e521bb43128f38828f020c2b18021041e076c0a3870f283a22d42bd41478106076c50481470a7a14fc538833d2336291a0a3c14b07220d9404181db141227241928563004205140a3882f141e52dc1b086b30e0a452c16b87390c7607e4154819f0d3e088c1454147864a051480e814702ea351c5d841db93f6020c341802108fe14044e4814506060cdc41781da866f0c940108145028e2842181c083141d083e4e485630ffa1ffc80e9021041e28246a38175171a0c940418021028a051c19b830282eb0c940ba4303864a020c010814506ca051c50994b70d660bcc4fb420f8ffa40744e483250106158c01081450606051c10783378a7a284a181c1cf0a020c940a28191029e0ac60df92e9070a2e42107c02108fe14043ff90210ffa0c940418145028e284c0edc3b3296d051e1c8836510764074a00894b041e051a0bac2a5072a082c885920d060650bc012814f049e4f0c0de411d86de0c9408e80632441052e04185770e4a0084a0e83ea828f0cec3608738827315dc44440838042024c45b848880a313d4528402180a2020c0208021136d0476192836f054a442c0d2920d028e0092036c197031a13bca3f402180a2020c010806d03b617aa036c06d02720dfc02890fb064a047409e857702ea1ca4a338f4f029e1444053818c827343ec08e8a090ac6514c2bd87fd203a1f8c6a39453064a1c1c19e814b1785047608e853b140504761928051023a13bc0dc411d839e047409c83530ac615ec4f981e78c16284209cd0fb13f5047603688190272158c08e8b0f0af60cf458683570c162b5a0dcd24f027a0dbc6e885570372032406d80d903cd008602880410042047415890fb28a605d41a28319066d0d1636286ed00060a6c2d8417582ea0104504833d0d890ac601084ef00a204f41b7924f064a155c0dc80db02d2079a0fbc8df075a036c0f3c091032505d62778051027a217c158411d89de014409e885f112d0086028811d00da43ec0f381591c1e0dfc1a985630af60c140ba80210ff9079e2b18bc10af61ffc8108bd917d62f4a0bac3530ac615ec305829b1755056614d8c1c823b01b487d8ae5023a04e629e853b15f10476587837f26222c2c5868357117d01b69b38051808201440368a7a81f72bec2788b0481572b742788ade80db01440558a310faa493c277806d023a03ec4e4411d80a202ac44b806d06e21be4927811d054a0c649068671034a05ac2998024823b14fc0288ad7027207dc8068b0a8157079c028806d1462158c29f857b100a1efc3ff87330ffa407408e837101562b948029007277a07dc0a78127061e05d456b40ab8ac614fc2bd87ff0e661ff480e811d09722b946e19005200e524c0fb805d023200c4055815883cf0144518805100da0dc409c83550ac614fc2bd88050f7e4eec18787ff0e66401ca4980311b8602ac3fe901d200a0464093814f00ba07dc0ac84b902ea079c585415982b21d8c47384cc83ef0d543058b0e83cf31cc56c4139903201460f3805081f70dc432b85a30aaa49ec07d86bf01ea067c0f086390d3e113c09c86030dd501460fb804100a20b8e14d8aac83ef010439b805180a2) (ReplayFast.packedGroup 6 0x31c409780fb205a058c28d811f02720516277887882730e2c2af813908f21c3438c883f108a40843db8c950af211c4604413981ca0d1a08fcc71027213c423c8185023d04e60a28b04823f047c60f40fb825e157c0cc80fb071604e4278870d0e3220fc8108c9517461f4458141398abe066408c8139173e2bfc43d84fa827304bc23c8185011e2eb207dc13909e203ec0a2c297181504e609c8c1f03a2302a09cc55f0b86047e14b8b1082372bd45cb837317e1046665f88450f6e108a072c12f107e1ccc3ef93a92596126421a80b7077a112a02ec07b16860394638855f00f6071c002857700ba043c5b08b4d09e2046a02ec1c7025e31c42af811900ba0c740b1811f09de23bc1dd411f838e047c0e38479030a2d7a02ec55f027213c45a28b1d0e1a017464a41398236047e5a785c31695046e0978479011e0614592411996a22d7423882cc81cb01ec63880ab16862d842af8b4d011e2c8a00dc07b038e31c400285770176006c08780e514ad043e638902d063a058c28d8527014221e49be851101a218b410a823c81cb29bc28a883f20421cea00dc01b036e20fc81080e514aa28b45f58a5881cb006c0db883f2042071c64a8a33052e29a205dc36b20a102ae1b59224813313c40e84095812a2322049c093038d020e0e3835b0106195c04c902d27420c540b185251c2e1cfc05b81e1077a0aac092812728a606bc3b4876d10761f84055834717864f5c5e540ab96524f5c5954099838e2cc45ed8ae5012706641a3883f0fa22e32047c3d918b9020e2af8199038e020c9cd93a102c60e5c0718b3101261bdc1c5866f0e3220fc4208843108a1d0c3cb87b7011e0904a10829704fe0a7c5e28bbd04020d34186408f8156108c57140838abe071c0cc8083011e4e5c1bc80930cde1c6441f88450e6602543db92cb016e026457180a508e2432c56d409397ae0a5c574408f8106041404780830abe0664049883f01322b8c23880ab04a502663e882971715025656e87d11711024e2af88af197e13ea047c55f06b606645e18b9117ae2ba45e58383054211c4335824109e215e43fe8de70f5d020e1ad819916662c5c55b8b29165e1bdc21d82a1265e20fc399875d04aa4b2a03dc0a105b101761c392408083220408880f50043078499980248037092c51a400994de29140ab84ca800b0104615805d000a0104159801b00f6071c0048021156628844db8083052a2a52041c2b3028a0c8c43e8a9d09ea046c55a405d808230ac02e853f000a0acc00d81c71441017602086c7000a0acc0a2801b00f6071c02e84ef09ea12cc1e48a9c80430acc002802080bb0acc00d81c70126001602e80830d060012041cc2b008101b616d8a0c800b0acc00d807b010601b402e8009008212e4002808f052a051a047c29517b10016159801b00f6020c27a805d00120e240208145091a157404a800481070104615808280db0174159801b00120e240208145190a0c8c341808f014201b2047c05d00820acc642801b00f6023c34184f509de0d940048389028a12342ae809905e61acc05d8005961a28c41b1800520610266642868309ea13bc04c80bb934a0e24246855d06be283c50080050e0a18ec013409989ea1dcc04acaef0d6635ca047c041190a020e02e868301310176159801b0012010403d809501060174047829509720462047c2b3003601ec02088b702722b5a041c2b3008230ac04a801b001214fc52582951461017615980411856025445b801b00120e24246807b0aba12e49e6857b28ce03943fe87ff02ae40743998083052a290c04794b301760172041c041185622dc0418a28812b01042bb8df50646319419c8b2080830acc00d81c70082025491c8a20812b0acc04a811f0082006c03d810f0131047e7079476821f12e491c864081330acc08740958566006c0e3809500824d9c510409580820acc00d8009012a4d9c04c853b0e020a5451640998566006c03d84b900824d9c3208098812b006c02093670e220acc03d8009071202541c782a509721904191855d038e15ec3fe901d1b7a1ac204ac4b90c821c44a33815714890106159801b00f612e40e38041291214fc049c5ff0011010602082b3003601ec2ae84b900120e2404a8093010613bc27a84f117fa2f7c14a94530646119a04ac2b30036002403d84b90126020c04a829528a50256159801b00f6020c27880950632024c02084b9001215645fc8519290d043e00d8099876a002204ac2b3003601ec25c81c70d8a020a049c2b3003601ec25c87d501070acc00d8009071214fc36c40418566006c0e389b70566006c004807b0a7e12e42bb92310769008600d81c714f5006e00d8021008230ac5108083023e024c1aa853f0042006c020809915662a9404a823f187d026608f853f003600840a280410a0211fc559854f09fe19242af88a71539025627784f515660b5454e409380361d6a041c7cd0037020c0a4811f012602541a9801b06fe00840418c2b013229b429e8a5f148a055c6a394670eea13bc27a90210936294204cc501249e04c40b488810131025600d8021185628c200dc14b021e024c04180950036008208fc11f0041006e1aa853f06fe066c24682b3003605d437a808703aa40742d3900509de1f4a0bac0a10a7e05140ba84ef0262053c80287750e66524c05b937f181a)) (q (ReplayFast.packedGroup 6 0xb7c0bdc07d078d052e0bf92ac828b0cfc09b8190823f09747bd40bba73203cc077817f02ca1404212814480fb006c05a807b038e097c05d807d169a303c5d08a5f1602066408f407d8036097c05d86ed00fa01ec0e380b5029606841c5817b148a0d1c56b8199003601ec0e3835d0a7a1bd42a7883f20425084382829f0c7637ac463886c82f70d7429e86e118ba20fc81087050e0618ec359887303aa1f440bd8aee83ab06646f7846d14a1068600d80b500f6071c12f807d0296157c5d8835d0a7a1bd4150838314de2c3c0cc824128421ed43ff88390e0a1c0c31d86b310e619b45f7414b86ba2d840a58b2303320d7429e86f505420e1c62e8abf107e40843ae82570e0905ee27a87648297157425c853d029620fc42290210f6e1c14381863b0d6621cc3368a38811f0c4412c407d803601f40478c0d017715d40b2850108fe139489c81450d524a02047c07b00fa2d7c0e380b5184229b45d7819907161bdc1508c5d107e5084586407d8036023c03e89d502f602ec5e38295160102ee00d807d02f6157c4ea807b038e02d405d8bdb0716203c38b883f171a292c0cc87d115c902ee03e855f0cae02ec0d0829515ad068603d8093038d02ee5d8801b00f6071c1a8837d062202ec29f8305243e13d405b8dc117dd02ee05a8a6e80fb006c03d8577020a06840ea81f901761cb403e81da83f302ec396807d179507560d0807b020a15dc25c81d50176076e376872d116107560d080bb17b5068600d807b020a071c2bb839b0e5a075424f807d8df2153c0d0807c83ab04140ea809305322eaa0eac57707361cb48be8f5c811f023c00d807b02f622a20e8c3311bd5023e00d807b0aee023c0e881d518e22d320eac6f90a9e0684595872d00f9074603d810509721bb45b08b2300f61b845ad84710cce3f8a047c6f90a9e02d40d0857707361cb433f808f00fb15d49cb81650a0211fc2729139216e0cbc306807c811f28ec5a88b2b011e2d2a0a2c47f0a59023e29f83c28037006c0478a02826b1d9c62e878311fd006e09a801b006a071c0a2808f039f275c1858a0e826b006c0478145039e28249b1813320da036c9cc8073274231c42ba9427019207341bb8035000a270432b927b273e4f5409a85c522ca19720e7c1cf006a27ec90485d309e2158429d825313ad073e0418035a84e00d40ad84bd039900d61cc833f039204cc01a85250df905160478a1082331ae47b0408f816a006a041c7e713ad01760028ac88037017400d8a0280bb006c041805d011e4dc439987ff0de2282463889fa811f04640e38399039e05140478163021e1b5c50485610de2420426341cf800a31c44ef408f800a023c5044145800a277a08cc11918e227f208cc00502321ccc3ff86f11411017604181990a76006c02e81c726e21da4399883b0ffe1bc450481450dee15841c08d8318b215f447f86d709de44e423b84570f6105161cd89ca80bb020c00d814502c6284402e93710ed220ec6c186d701f5017629d8005137e0a6c4f1805d09ee35b44f0405d9166017430c41458a7605140e7812f0c960c444f941cf800a27920a2c00502321ccc3dd81450b3e27da0a2c00513d104669b889e881070464041801b0289052e28a880d1475051629d89a91342266c3378c710c82352208cc0830036266414a899a81f70c7c9b9408380363424504853b1a12006c3208005078e020c525853b1a12157c1cc86410af6058c23c87fd0fc620ec07d810f0dae1c4ca28845b0655043e18e880881f714ec684855f0c8215ec04ac7ff0e66193a041c005003626741a881630abe15ec40287bf14221864653805d8dae0c3c9b9401b80f6071c00d853f06b6020c81681630ab6017418e814b09de15ec20d87fe80bb020c00d807b00ba025429f8b4302c619bc0a28d48812b01ec02e8b4715f60a545e140838036066403d81c700ba020c6388bff012a2e54579811f1679025602e8bff09522e62041c199038e043c0418bc3012a2ca2041c1c70106046418880fa823315849cb8379067205949cc853f0c96164409384ef26b207440c7410f838e06640878bc316522b745dd83731711043e0878af3052a2cf2087c083012603ee56882951635024e62e90110b3d020e5a3829515f5017603d81c700364dc439987ff0de21da441d853b000a15dc041805d0abe15f404980ab021e03ea049cc71038e024c4ea8118812731c423884fa8107071c9b887330ffe1eec3b4883b27fa0d6c29d81cf274207540418b3115ce024c5ee41d5a72e0de40b293992742071c2cf839d04a20c3c2b0933118b21b5c27786e3032a074604b8414839f071c9b887330ffe1bc43dd93fd0a76157c2bd84ef03a2052c0e741d181062f220e7c59f163a0a54569401b839e01ec00d8a3e839f292c03d8a3103730a5451f41b7862229120bac005148105a68f4882e823f21ec1a3411b8a4629ba047c55d13d2023c4ee41198abe046408f84f10235047e1858c0c823704bc23c8185011e2eba08cd487181e04bc23c8185184103ee2af805d033201ec07d811f023213bc08d814b82c621e208dc19900f6071c638811b197e20fc810814b0b362fd20a5c07b038e052c3138beb1735052e63887d482330e4c2bb8119028f0c745904119823e31c42af81c70232046a09cc725258d047e57d829717f503ee02e807b038e) (q (ReplayFast.packedGroup 6 0x38c5ed85550cae14fc1c692cf19524f343ba87790dae13bca2a945315ca1ccc42294b3269a02dc332844f089a1a7c20c90f883b70e341c48b32829700c40a541c5821e032429f8031028a038c00282db038a076c5b68bd717aa0e349fe8617177a11b42948bb283b700c400d8a97019214fc0a280e30d6a11c48488617071a2ba20e2c10f0062006c54b80c90a7e05140718005038a2b8c5b68bd7071a0b6430b94b305a24dc423680b7024e2ef40fd8bb2838b11c4087803100362a5c064853f028a038c00285770c2e15f43a4838d070a0e243ff814f15d22e44599873301e203d4a5986ab02fe02dc42481fb004a1cb41e7874b0a7e038c30b838d17720e2459980f504ae0f8c6d2410f8062071207cc195031a14340a640c9949600c606480311391032607c801b0062032429f8563028a038c1bf81c1203a1ee49de87750e66401ca4983551b8613bca2b8199000a3b3c12a825b061e02dc0939435021e0ad43ae81f9287633f2087d00305f500c6064814501f2158c071837f03821dd43999007024e14fc6e184ef203a1ee49de830f28b61de4018810f03b601742d493710b3e2c3457b8ad702ba15420edc03104a22c2a087c53f0e66524c05b837f06aa4ef48038199000a0c2c14d829504aa3b3c12d852b056a0cb40fc8c830cae2d7a018c56301c60dfc0e087750e66401c093853f1b8613bc80e87b9277a0c3ca2d9493006202dc1aa877928ae0664002827101e2043c0ed868100ba16a415c82b5053a1e6c40b87570b2a02fc056832d03f2195c58641db8a7e1ccca4980b7200e049c00281db26e2167c11f91fb079e00940ae8ad6847f11c457a41db88e22b1a087c37f06aa158c07181c1203a1ee49de87750e66401c29f9493016e1de4a2b8199000a0c2c12a8ecf04b6043c0ed82b5065a1bdc0fc8657184107e62268c771aa9076e0028b850cae1c6a087c53f29260a6c05b9007024e08fc9b88bf908da07ec5f440f9803609fc0fc80c903b6006c2af853f01f2043c3dd87bd0e661edc80394930afa049c05b831503f6096218ac73326e2006c551430d808205760ae8848821f167c00d855f156a043c5478d6d04b10c2e29f889e81930514064830b037228d43c88a268617038c518856306fe07043bc8845203a1ee400283531482167c5378a4505cb4d3433282e4860b02849d84303907e1dd43ff81550af5023e1bd808e828b51240a289fa85eb0e3437b853f033233a42be86170ffa1ffc23187f10c910b663b48733059a52aa0a2d44913920bd4181856305b25124002830513ca0514508810f059a021c50741458ac61bfc5088145021d0c162b1800513ca284408782cd0ed21cd2087c53f033215f43ff88050e661efc803810f29250c0e00d9449136d0bd6a2489a485b351244fd944905b22722179c01b136d0b6e29f89fd18e627e216cc29b14190b5e45a880a83ab2ccc0ea8bb8859b407441d858485631bdc27a812c855311b45dc429f814614341e486dd0a9e195c214887284ff083c53d425988da2a7212bcbcb04a714fc639425185322afa125c297147d08fe0028b82842b028c1e484ff085a0f740bf41f9803607e4556420f852a2a020fdc50d26fd07e614d81db803629ea0eac38901d611b430b41c580362a520bdd01d1076055628992e8811f0d54150808e829700145b7413585362e0a07cc01b000a2a1a064c01b144101f683790948047055441f401b803601f40118a0927320324280847f0aea0594272854f0a0601cc08083c91b450326280847f0aea0594272839921aa140c03980f9029500fe0e482a106220bd2011c01b007e06d41988deb232a0cbc09f8c85266e05ec25c807d284e00d416d80c901b6008c0e681c709de07142458067031a04d4587831f15ca024c56b4135831a284437b85770e5212e418f86ed087604d40ea883f03b61b841508e991c463f1ca1083f913a107562ae8135108a1edc2bc85170a7a07520c8ca4b0126291201fc03f00fa27220a2ca0f0cae0512087c3590dee0e048ee8ca6807f01f40bd81911422043c904801b00fa153c4d28a0f03f227cc0b1902d063a1494293846d007e28020fcc07d0036317441f9021245618ec0a2c1450afd043e00d807d02f6064450883930a9e12e44d281f903f631744f98163205a21242928347021e275a0fdc07d298a157400d883f108a40843db922b0af218ec0a281a083f34824507410f867e043c39e8143079e183c8cc84b483ab27d41b989d8807f14348698195007e22f20c8c07d13f6001403e8a11032207ac0ea86f7298a15742bb8381134a06645078729095227cc4f288f1010e4fec0b184571b0610ac77441db88da27b20eac9fb0aba53142be88050f7e1ffc81087330dee0e0465389a503320b44a598ecf04aa1c143ae82b513cd0646002801b00fa05eca62854f0cae05140d089a5187e1ffc39994b3016e0f1c816852708a231dc44241458a1a0f0201fc195007e05120bdc07d003605ec6428035138105ee0c883930aee051c0bd419183aa064425c807d003615dc0ed816327361cb41f58ee90a1a3d3c25f84c11e72000c30691ac83b714fc4fb881513d507560ea819100fa006c2bb81db02c640b442485250e5a0fac28692ad02860cfc5338a4b053228fa0edca2917560a6c52141d5872606442bb81471489068627a8a008323) (ReplayFast.packedGroup 6 0x14346b992ad09021b3206cc129141a017400d812901b10176004812900ba00c2094c009001a03e60519473022a02bc074c0a30a1a0f2410a842d10ce10ca072c50d07560c9c045c0e528e500360068a010036022c006800901d2158c29f8a110a9e0ac40238a0881d300345078129003600340458a0d01b3094c508408b80620034004805d990a2692006c01b0ac600c4006853f064e02849be808b2891014609383b2801b00c40048c8514a203a41ac803101420c9c00d8009190a29bc00684ef00a2065c0ca8a5f028605ac06c8a4511020bb451f400d806200340048c8514de017429e80a1064e006c2b1944926fa038c062846d0eca15e451f87fd092232bc80e8a450e9e06ec52f405d801a00c4963871f00b903a60188009190a05d2045c0b701c652cc3b48733203a1ffc0de857b029e36ba02ec009190a29b2023c50108da0bd200dc2f30062002400d80a30a1a03a200dc01b153a006c0238ab5014200c4193856100360014543800928924df406280d100ba08cc100807102fe1d3c104818d154a2a3c0a782a105ed017663b81ff0b4218a416e846d0bc9011e179800d80620c9c9638009190a006c00285770e4a2c841b5838f07220034050823d046618148508017001601d407c88710c5d0036050836b10e207fc006800b008e456a004c00915ee017400489c880bb022c004814b00ba158c29d815f02a60b649b8415f80122c3a0a9c0091461052e00d800914f504a69048030801300245018031029604a4002800913ca05440e78a1082a30da49ab414b82520014004814b13ca325441b87470cbd052e4f38633134d04a6018920900122834004801b136e14ec4314009806200242778327021f02849be9449021b10e40cb40e9a8e6045419380e5814610e46d94099943a13c450d400980624cf40188099001251dc193812901ca05ac1c7922506620d3c18386d7021e03a2072c1290ac602840188327013251dc07480e5021a15ec9fe82190ffe053c3998cbd0319043604c812901d20394a3b944901c60d6436a8703106a1e9c417901d0dea066c522810d114629bc1c282a10dbe1b6c0e187af02a605441758243048a078c16040e98252026407441298132006c0028a87003628845598aa3192a20dc3a385c926f9043e0728563021a15ec9fe87fd1b7a2ffa086c6d514de19f438140e9a8ee043a04cc031241200c499e8099000a03a4094810d14cd04a604c80e9000a04340188877049503a604c800501d10266018933d003600c41b580090132235c18e816b221a219455a8aad1502223c54e4099800a006c0188a8706b20dac55a8a21155a2a3c2b08199054221549ab8a8081032ad43f98aa48013022c018801b000a0024a3b80990ac6043c1ac80e505de1bd42b1819b14ae297c64a808108f220bc3d8901d107604a418e838f244a0cc453792bf071a1c5c07186d70f820442094ca5f148a11640dd410f8ac600145c28a4106c20bba072c56328ee29b45fe939326e102665438aa3154a2884559812f01310026018920900620dac00280e501d204349128008821b158c388857b0ffe1ccc327937104a62fe2004ca570012297a074cb831482094c5c340e58e2200c41b5801b000a2a1c5518aa5155a28842aa8ab508f2039432a8c5d15024d2454740c98bba1b32041c16b206500c601880c913f501b618f87e8806300c406489c88063043c0648031000a020c29e856300da03a409f850109fe07142bf857c81d314f42b185f5105e20dc3db81ad0af901b614d85631412057c0a5806d05cd020e0878353019200c400d80e9027e043428081290f724eec1878a0f075a237c0fb941f000a27942cf8082825304fc2808a1108fe37941bf8563203a20ec3d98c6f038223fc26f80e30cca13fc8518a0f0eee237c31c821702524d641ef80da838b0d4c3fe880503ce407441d87bf200a4eec14a8a11029e0c3c3d98193214619144a589cc810727cc9e78082821b03240878a0900620434074414b86a6052c3fe410d86a6284414d810d0ef2211440982e5010501b603681a0821b158c1bf81c101c6466c507877713e6076450640e9821e0324018815f097203a40e2810d0f7107162b1835327760a6c1878a03000a17045078653141a088405392fa821b280c08681ad859a2842074c3530ffa079c5088a030ac60dfc80e81c1107623fc2318d830be6066c37b80e9200a14ec3d8847d08f6209a0afc3531412057c50186f10297201414a87bf0295057e3fe86f11405052e41d93bb061e2844409938913ad05166c386f0821f006c06489b6821b14ec80540f198ba1acc96e40dd865e4f7a064c0310117201c1998dc70266509c06a8c430aae006c06487d9014a04540459321020d03268f7885d021900c601889fb028a00c400d8a97021e038c06481db03821de442287f4819300140a280310192071400d8a97021e052c0af81eb0a9e14fc07180f101ea05fc0d6838d259e4f343ba84ef0e66037405b91fb079e0094241864917b106b62a7853f17ba14a415481f90afa05743ff8ea310d9057e29f80e30cae0a7c0af855101ea01bc03981d505ae32a42808d9082bf14fc0ae8b6f06b607e41c692cf19524f343ba86d7101e13bc399815f035a16348ac41f985521d345c8414b821e00c40e280c9028a07e401880c902962f649fe8bbe83f3))))) (q (q (q (ReplayFast.packedGroup 6 0x284450189c90a8220aa011ca0f00b622644eb889b00b600ac507855700464802040c00517ed016e0028a0a805700ac013889917b100ae80789c0804f00145e640238e4216e200dc00517a100360028c148013305c002c0230012001400681fd004e07dc00481a1000a0db4011802b0036317482d883e803700240028023049204a402d800d0732006c4f9402b82520692013c027005614fc0fb8009000a008c12481a10102317441f8733292602dc823408183ee009c004802b0a7e001401182490252016c006839900362052015c1e514da0024002802321f615dc8ae40278012001401190fb0252092402d800d0732006c0a181a080370db4695816306320ee426b91e2801b00240d0800500460db40fb800d0102006c013905b107e1fca013c02b00370024002802303ca0204006853d03ee06841b6919b0396079a006c1f70342006c0068027037a02060048005004643ec2bb86470239009e29f800902520014011838d02ae06a41a5811c801b0024002802321f615dc094800d22ba26e2006c009000a008c87d8577025200340fb81a1233645744fa400d80460024002824921f60db42bb800d0e5634ec69e87e4803707dc00480050252016c0d0802321f6079400d80271446285c00694990702235c04c40278012001401181a1025207948cd865b1a2e04744cf401b8012001401190fb03ca15dc00d915d1445006e0fb8009000a008c87d81e50aee06848cd915d0e5640d4523400d8df2006c07c400982522794094808d0102009c0f280230012068402d836709ea1a0c0d28093012a003482d87ff03a900365f6800d0ed220ec62e9225175d02560d0800906ce07940964093834213d4004805b012a521a046c1a50126020401381a109ea025404681a0812b2fbc2948c20811b283c04681d48127009c91781a0810304a404a80270342024c011800900b61bb450880ab0a7e198483993f7016e16743b4883b02f60202055c1a103ca046c00140958156024e09481f7012a05140d0809313e5051604a80090342016c0a1c07d09d5025609480270342002401181d9245d00ae0f28a20804f04a40138095004615dc00481a1005614fc61f87ff0e66167405b8145034200ac61f87fd1076050c62e87ff032240ec4598b8c832306840158c3f0ffa20ec0a18c5d175d050e015853f034230fc3ff87330b3a02dc00480230aee050c0a2d0730ea64bfa0a1c02b034230fc40287bf1762167c5ed402b834215740f2802b028606840f28340828714f42bd87fd107631745224095838e009c50881a5034230fc046c9fb0702050c5074027811a009c04a8023001206840c8853f187e1ffc399859d016e05120c8c00900b61bb40d081e50a46000a04ac027011a008c00481a1032214fc04a4191834207940c841d986ea0762013c023001223840048375004e008c0ecd0490e6221c435e819f281906960f289a4811b00ac29f80230012068461f87ff0e66167405b808d028b1984839408d804614fc0464095987e1ffc399808d8b3a02dc2e5873080570794537402783ca008c0139477028a00ac2b0857b0ffa1ffc402883b0e661efc04a835b034216749b88c5d016e17bc004808d207618ec43a9073171105160f2802728ee00ac0118009038e07640f281da812b079452b802703ca00ac3568a6c8057009c0f2802b0342025461f402b83ca296c53881450341009e0d2802b034212e40f28026805706840d2802b00120794388802303b30e049888665281900ae0f28023097200ac0fc41a5834207940d2855d0af61ffc39981e50c9d00ae1b58009209219849cf802b2332142436841c78046238400441bd89522a3a0d0c0090252173a011c1290046275a096d225004f12a437680030a4607645cc4023804607dc00483670252173c91281bc804707940fd81f5038e07dc09480090b9e53142b083510532283432d81e3134a04b462c84ef03420d1c011802683c7078c2e741fb825227ea096c19906a20e2c3fe87ff100a1ccc3df94c1025a0e720fcc12903b507de0948a1083b307649b841f58252184a0f5d24b26e1026604c88111429079e2b18302834b14fc29d8a5a82af00142e789f302ae519c30e81a081f30db418c81a501f20a94910920d10950796807800883c7280c0ec867883b7292c5df800926e2173c0ecc7331175031e18f87c1018e059c9c141d58aba14f42bd85290341072e82d8a44838b181418441c389ba28420dec4a913e506ee1c992a0835b1bdc37a8c2082eb0cc4a57407d80fa2f6a0afc1790d41054e33092528297035c32d88c5247d037e06b865b01be08bc08a406981e647fc0348112825b0ad4096414386b61ffc6b28804827b20bc41b901d0e8e0704792859c8277035c052412d87161bdc13a4129878a002208ec31903e903e618c867081b31594235407d8972203a02ec13d0239011e27781e480630da409d401b8346072a006c50d079253042ce8127016e050c6b985dd00f90026004800d1391002600480f9001a2bbc0068009025a00c4586801b0ac6153c02e8b0f008e2c02018c0d900620034094412d801203e40068aef01b2006c018805d001a04a427a85630a7e2c3437a812d161d04a69048b0a81b3017429f801b18e60034587405d801a00c40048c851461003602e8009001a00c406c92090252143416a8a0e8287) (ReplayFast.packedGroup 6 0xadc3d780ad017e1d5414c8246819b039c0df40b981c603e2049c56707021bdc0cc8150810f0e543e0804080230014008808714ca300c002809305363042049c005182e159c0eb8729011e2aa414a807b16a9023e002838103ae30545bf93fb269a199409e40878022024c52f8b7d010e2a9496482951699021e0438c0d02320a6c603408783324ff4043808f17e640745d0815d00821322049c011012602e404292c9052a03aa05cc09325924bb40088353035a02f40dc819901722e1c6108b6117622ffc120831105424b340a240b98022024c96481b9017a02e4964857325da033c27780f1052a03345af40f1975e0cd45cc40b98ae64bb45b58b7b18ba2104229874325a62dda049c011012602e4078811b02320b8a08dc119026a056425486f706fe066414d8bab061a2fe42a193710ed2407441d882d1aa2118c9a640f18022083c0088093023203c460e829716c103c63c880eb85362d6a05cc1190365024e008812f023605541a980eb15662ad42a280b90b7a024c020910b151d02e62a2850b0a8e02e4292804102ba04dc54780f1096103ae08e8143184203ac5fe812d0fda4dc20a1c37f01b1047628585470172149408e830d01d504762b4837f0a8a021c324901d0f7635440df93bd01c6053c18787d6823705540a1811b15664ff4551411b823a046c610411d823a4ff45ff41438f42142c2a380b90a4a055c55981431569055e06c829516bd05560cc81ad150e2e145c3837f0ad205462a28087203a20ec6a892e918da4d3426184630f6104be0088a6f144229040978295147e442c020413f80e6484a008c011027d05163d282c2827f0f1458740df96ce154c00140d9a6fa512405b80e310a645cc6a840118022037c0a280d914be04fc60640d9800a004406f81450d021c9c06c813f182a2c343b580eb053215ac5af413f87024fec98040d9800a28c4532876b14420364097856b147d03660028a2114ca09c44c980d9027d051606f8b7d15920a642548b150ad62daa06fc005002205143948c1101be2c1a09ec5450d4218ec91580a1027905160a283c5159105161c08011078a2c045188b0d0a8a051453d93fd27f62bdc28585470172149432487750b0a055479d4145a5da15cc9648ad7017203320a1c54506a22a041a3883f0e66408481886b3096221349be411da7fa1e445a1411b95662d7c13d8bfc81d72acc1708bae819b06641a883810dee0c4415086e118ba41a441f884116861d743d482728023046c066801117060a640ee8b14802300140eb80eb023a00140eb854b17fe303c5378143156a0dfc2b4864f289e1da45d8901d0382038c00890d116c1050e60e8c0f002a216c44e83e3020a2d845f7917d02530f5c2378fac81d700140eb8129023a03aa097ca45036e221a075c0eb180e297c5f9812d05320c445a6856b174103ae097800503ae050c0ee80eb027e143c66d413f85322ce2075c38101b20a6409f8b4281b328fc9a7866901d6210c3a280d882870e045518a21027f07ac985412f8ace0e045fc8aad14ce4dc42548769175640740e080e300224ae2096c5430d2d04a600281d70a96227409490490cc2054c9fc9028825300140eb811d8a16336a066cac902362c3c1a880cd15ee28c4097854303561da441d93011615033600281d70a96142c59b91170b1e1494293811d160228c453d8b0b15de0b8423783d70f22406c56b8f2b157e038c1ca80cc823b0f246bc87090959046e00281d702331c7489b930d1326142c00fc657003e1cfc2908e1681f315b46a640db80462824076805a8137001414386cf1ec1011e04d804701b620942028f9a81b71044a4d40c7800a2f9a035c4f318d900fe0028ba68047008c9b4805a8047008c4f240358ae611a2011c02302a2016c011803513f6031c4f98a11136e15cc1cc803e806b016c01a92ed13f626dc02d889900d6008c02d8899141e28441bf8569033606b425c86cf140617d423c86b90a8220bc41d87b10e32118422b84631f5e3afc0398d6d07c501ae285813f0a9a033c0358525282d01b635786730dd100d6011806d13f600d44db80c793e62184508406d80b6008c063806d0dfe1c9c36781191405031e1ca92ed0a9a4cdc09f850b036a465439383330b1614942578b710bc61b3483092f480db016c063806d20da283a036c06d141d031e01184b9018e1dba036c221004612e4885831f01b602449069441055a01b2063c395281a453c06340ab800a2c1a04cc20b27a102560028aa88047016c9b4802313c9024e8e48702805700145bf40238056016c01192ed0cfd00ae0158095201e008c02d8093027e220a015c0230056016c04981270ae611e40c284ef019d025625c80230056016c9768207201e1bfc15986ed00fa0254049813f0d9e18545e18b8915ba387c1b940958046016c103802b192a200c41740938a9a15cc86b8593201100ae4eb805b00562264507402b9136008c02d820713f5008e01589d70046427c3f340238046284437f81cf140500ae4db802313f63214049802b06d21c8c1d284b90dda0acc37f86cf0386025450389d3125a27ba04ac1030d721dec762406ba32a06d409f815d01b6059c0c7806b0e15024e013800509724d54270408d800a2d52015c023005626bc4d689b5190a26cc4dd856709e632fa015c9d7004627ec642900f141a)) (q (ReplayFast.packedGroup 6 0x1ee42d48b7681cb2fbc0638a01048a083c54e81a90e422fb41158b39072206e4072806b15de2f7c5c983610c7e15040b990888457031c0d4872117da2804122820f153a2fbc4a7822b267a2942122c0c717d21c8c0d4c243285a06a2121c631018d03660b68a9d06fe2f8406c937d01aa294202acc4314a22fbc02a8bed02da2a74063879116720774577829b17d21c7432b86c280ab05b454e80c700aa2f848cd879117262ce4049940f15dd05b60638549041e4b243b58be916721c745f78bed068e0a5441f8aef0cb6403c45580d7239e294426d86b702da06a2120d279297108fe089805a83531bb4001879f17dd02661ca8098828b15140a28541188606a211ad1b309d908be3c8808c827304e402d414b836e0d1c09a4139829604e2115c5451056090206dc723132502d605a80da84432e0c60d86b917f10866079800c841b394c2458e2883730d9c124905301ae08ac13240e581ca0e4484740e581ca0ccc9ab417b843208bc110823f1cd103d660e92e31755039687d80f50a8e023c391839126a2142c02080e503a212c40d1808902f60f3436688ed055e41841cf820d051d05ee84c919f1c22160c29a40f58722220407a921902fd03d6440811301ea05fa0adcf570d0e056a0a0c23d265208ca092c1ff0469023e1c883a9074e0cc42da80410b1e14940c181890249021e024811480ff1694a78406b811e01ac34080870722082c91283330b6d01ae03f808702824b2436b830d063a0ea48a692e7183a2ab40358bf8811f18c40a0407fa51201fc99e8a4080ff05049649289150e021c36b928902820e449a8817b05fa01fc5c38c6d107e408465480e305120ccc0478b830fee2e1203fd28900fe0924564407f82820e44944807f088e2b2203fc08702f60bf41c8828900fe038c145860705f21b5c9448ca9159a19d41b38e0a82f705041c893512592021c36b928920a645345c1817b15922e1c5c186d718da45245c2408b8a1e022c052417b951229cc54587f7105e20ec82a4141a51200ac4b48095010e1b5c0a0800918da20fc8108c95061a02020a3c54b03ad021e18e8086827b17dc13e412f82f6190c34286891fe9006e097813d0716006a097c38106fa04b2079c1d700b500c637b86f5025d005600a81d70d0200c40f280f2806300c442d80aa80630a6c013801583ae003434080150726051a00ac03109460052018c6810dfe1c9401893f3037228c414b814483734fcc340810503ca090c09581b9068e20fc810922b0d263f92121c7f7105e20ec14b81b3265e04b2120c669269e42bc94983b7107d08fe11783f71d0908be10c8221081a0fd473542218822103c23942198cb251bc20983fd1f5103ce08280f2842f107c8fa41d18a3a491a014d13d00520f4a0e6d153209106d63338b608333079499d417b9ffa3fdc3478fe482cb147c3ed41618bf24d7a0aac381105105060eb800c81ef05ec14c81b4818b03140dc829902a9031614b829b02790056340801500f6041200ac0152486028407b40158142005434080c501ee0414684816081ef00540a081e3073203dc3a093a7021603440e64141802a1a040eb80f38e563d72062c681002a03cc0eb811501a203140e691ff082a31c41c987250a2207441d340f38d02083c00a81d7028231c46848165273214b439581e3020a03cc07784871fe20b4c0128e970c3e10247d241418d0200540a0813983ae04e20a0c0150282058605a80be8283005434081d70e56083c19280a1032e40bc0ca81210282058477581cd082a078435d91ef09560f6a00ac199002904a6334917c802b4bb409480152592083c340854926be19ac08286ed08de3f8c03ec80f00fa2f2a107c20f018e04a45da42158b1e12ec2c4420f8332031a0b4c1690fed066614c801482b71a4c7f14129991203bc7d0815b05a632240798268802b083c9648681020a085400a92ed0ae6152405a845326be0f8c3768667169a11e40948b1914721b840cc85431fc611547e14215a59202f45a1420fa5922d82106c109021908262d085aa80ff068c07a81e100fd023e39192d4806300c499e80238046282202ec05b03ae25a404a82090e5200242b6808f00ba039a104c14900b5017602d81d7061e017405087c501371ca404d420783b63d82100c1d70e5d07f60bc8608838f17642ef86a4837b06f40e3839c83f70b3c1e5868d0d2a3fca0fcd0d1027907de213804307a5076620281d883eb124c3b041eb872a1b9c1064005800a36e20f3c00510a107960028b5283c7001443741d7800a075a0edc005050d0766002847483ab0014a2341cf800a287a0e5c0052845071e00293e68383001458941bd800a364a0dcc005157506de0028a7e836b00145ab41b3800a2c7a0d6c00516d106ae0028ba88353001459f41a5800a2bf20d0c005180906460028a8c830b0014548417b800a2f3a0b3c005158905760028b8082b3001456a4157800a29da0aac00515c105460028a52828b001451e4143800a2d2209ec005165904de0028c10826b0014555412f800a3062096c00516b104ae0028b0880ab0e342b784db107e1dd463681bf0dae015208ec5ad2055046e24c92b5092d04660f8836d208e0a4491040f1865e48f2075c00509c1039e0028a64817f004401340ad8a8a0d5c37a93bd243e1f0c3ca87b90f7618f439992050256) (q (ReplayFast.packedGroup 6 0x52e72d8f6b1f02234464c82bd1f29015e0ce81890bb600a477f82310bb2175c20e80571cb63e5c76986d31ddd015e0ce83d5031213bc2ed80291dfe17542eb862b0b42015c7ef814b05723b5a02bc029044e067420e81ef00ae176c11885d9035e3bfc02cd3e319b9015e02c80571dd907be0ce81890bb600a41188eff0baa175c73d8e7f1c62097415f849503dd06762ed8029046217640d78eff044e17542eb862b0b4a16fc16182b7033a39ec73b8cdd091e41da0cec2c30582007c7b88fcb19ba1df433d88d11f9a4a6c75d8203033a0b7c2fd90591fa10b0e1608f931cb63dac66e877d0f0a19ec3a888d11f2a4a6c9598eb885830b047c78e5b04a63e02160c2c1003e090c7d342c19cce087c73b42b185623e4a13ec27d1f290ad672d8e671caa0ad464c82bd84e2449a15cc4950bf90ade73f801f1f9d0ad615a8e671caa491473e42b5848609f44688f6c85633eac1218e7a855f39041218f2a855b0c9400840298c520ab40148a0c821338f41258f18805f096c72340298bb20ab42ea844d0bb618ac2d094df299a0abc41180291e32092c71e845d02123aa2014c02f043a38fc77e822902123c240148eaa855f17542ec862b0b42208c790821d1e610ab6315826484b31a4c12c821d0496398212ccf8704b639b2127c50f10ce10b20bdc42d01ca17640bd415f82be093c71e82591c89093e109824e84ff3b2c76682131c5d09f6121825b1f5909de7448fcd0426096c1258feb1f3a45ec7dc424f9e3e096c12742499d0e092c7db41fd83fa08741258e6483fb39d412d8f8c833f067c7d78e7f04863e5a0f5ce471e42090c79841af9dfe52fc01d8e5a833f067c7c4824b1cc5067e12d824882f30954720415f849e39020a5cfcb1f5652ec77b410783d6041a00dc01b0a0a05ac18c82770329030e13f827c8037016c0b583190036428c322830909a6065200dd289028e1ca40cf816b0186155c07385390a36147427684e50dae1b9c3728501115605e40af93c90d4a1bec3328179251209b400d924f21ee446c0fe844d042202dc673832f0f9e049c0d78769203a20ec0a5871521a204b20cfc16b249e0c6494480c3028e0a94365920d03d61ca4372815f110207f41e8819e854f146c28e82ac846b0a9c11a8f1f043a3cba11ac259048e3c62061c137062e0abc9a1924f0292028411a86e70b02084406280c3023108d60b583170a36147411a42af828e1c92156c2ff09c50aa60d88010854f3cac78d822b1e790a7e74182431f650a461979192851f214c073407b815e040403d80fe84e7417c1e94079864e01e43ac424f9e7a09cc78d42499ce2087473f40fb847601e611e8c7b00f10266127824901c101b604c80fb00da318a128c28f04a2087c7d1428f9fda08ac7cf428981e6421a143c06105e212da142c00b07a509f678f827d1e910a0e8fa848b02250a067a38f2904b208741408f52838f071c82f4225844a089c07241f983f20612140c64d1e7109fe13f825904d23cea13fcf1d03b23c6a13ec1511e7909ee97c82778a3a17e49618d2084eb2f5c5e28b831526221c5c541d18ae207442248160803f102400f42738816007a134c407003d0996237801e84b7101400f42598806007a12bc40f003d09561ff801e84a70ff400f425187f6007a125c3f9003d091e1fb801e848b0fd400f424387e6007a115c3f1003d087e1f7801e843b0fb400f42138822007a0ecc40d003d05862828160827b1a6c3e54119864a0462017c02f03b100461cd801082130424445405f80be04f20fbc5d903ed021604281d6800f002c003419383020ca20b8d1f50c9a011a0a8c401003d037e2a0854502a102a61b186f510621fda03cd2790199013e06f8d28805309742e68277053a1e6c3cc88170cf6165a012c0250c220af4014823e804b088c012828501521a7c0fd81370053179c02780790c22424c2a48028815318448d68441004a0a041418063009e32048518417043e179c30882bd059202a4292822b02e207fc13083a282e30a9c16293588153110421e80630a6e12142f68c77058a064a012c21f00c6013c64090a30c22179c845802502e202a421e91b109b2084c2ba8d230a6e18840ff42138152040c22280a5214502a62f390a3004a05c420b8611235a422c308821d0426385c22784e7086e02a210ec079015e087408341718a92110c1214025a11618440128171235900960278c8100c6428c3088079004a02bc12291cf059246b2122c5490487029402d422b990201e401287d90166016c29b861100f215c4849420f819a4a6c35142058612260c45441cd9676007a0a9d31503ae336c0e68152836b4e7c85641298a6204a40da41df840a007a00bc01d002e041a0eec10d0229011e0238433003d051e0a3854b00b5070e00f81df1e5106a61eb801e82f707dc00c416d8386282203dc07b0a5d0396218817b003d03660e383d2819b10bc311801e818f129c00f40558ada0dfc0668d4c803f03645f68a0101ca2ed4063805502da2fa438e801f226d05b60b68aef01ca0a6c5da40d9940203945da824301b105b6500816d153a2fbc3c88b39035207745f641a997de03945da8a0102da2a74063930914a2083c124905b065e0db4a0081a8841f20fc3ba87bb269a31b496792e910ea199407182eb212e0e545c9416d940203940b68bb48353) (ReplayFast.packedGroup 6 0x4da002c019001204dc0628019001204dc07980f700ba0064187801500a218ec04080e7245620bc80e81f9002a00143ca40818baa08b4040405180b608b4a66401980ba006411680851a020d9c0648050810b03cc00680ab0032002409b863f1eb2018e00480f30e4900662ea800901e6006446786630c6e4d740434019801203cc03193ff0031018e00490fd2819017602d805d0466018c0138085012e098c13081f3021600c43ec82ab0b5d025e00480f324ce4a1c31b80878b6600c2042c05d00b608cc0428263022902160138009018a04da040c00901e6016c6b1824d1119017602d8009004e0804028c009026e3d643498f46804f002407991f68013002400a8095004e00c410c805d010a039c075802b027200fc3c8808d07224ff42a2836302e602ac0408769105e140423f920500a252da042c027006201a699e805a80bb009c01883650432016c19180eb06420304927833901ce31a43ba92cf01c60442013c015004e025402d806b011a1e440044027804e002400a8095073600c4034805d045d01a62b7839b04320d5c07987290702016c1ce92a90f72199480e86a1259e18ec071879510b2039a02ac603104500c6042805b004e00c404b80f8806300c402d8219004e0d5c00a8775203a1ccc3dc937d016e06f407581af051d00c6042805b0432009c1ab806901420e743dc8113203a02e200cc219004e0d5c00a805b01e604dc3958019018a04140f18299025a06dc0a288950c761a44a66819903e208b40e08f7e803304dc01380690432005402d829b003204d4095819b01a606c4073815d03ce02b200cc015012a009c09b829b010e0064034821901e600c40cd8357265620fc422884719ca1de43df805b068601542cf830f01ce03040698166810f04dc10c802700d2005402d819103564cac14d815901a606c407393fb0359006609b80270032026c02d829b010e056204dc137053206ca00cc137004e005404d801903c60a640a1812d268a06da00cc05b0142026c09b8027043200540438019016a04ac4278156816b009c14d8136803304dc02d81a1034a05a400c80e68137016c04bc0e32891021e06982a8810b005404a4069802a02d2010c08322350056034808501d6141c04280eb0042016c00a813718e24e640e980c9012e0584041c043010d01a6010808500b62284075402180b60214041806901d606ec671816f01de0082041c0f300b6020c07383af0135020e0d3805b01e602fc05d809a809708cc11d804b26d500a618f801f0295006e00d9313003600a40b580df01e6016c0b181370106045408980af010a04bc098882300e6041c103412f888a012488d83d3038e04ba0b1c0df0036016c08981150106058402480d882c304c43d6820e81071404041401b803614140b181610142006c282805a82c70c74064416180361414064801b0a0a04e40b0850102d6058c6d08239061231dc26980cc82c7428c06692790479058600d85010a0a00a40b5831f003e05240a580c902c24644851819e82c30e3c38f832103b5052e06381c50c5d0526410818c803705ac00d8149032a0c74153935f019105260b580ed83a2037e050805a819303cc394401b82d6006c18f8644803705ac851801b06120c74385816100524c64394401b8dce42b400d82dd047d006e0b580ed26be44f40c7801b2899031e00f9064805318c4014805b03ae031c36792890e51031e0eb816b0a021ca418e80a1032900a618f80df018e016c0eb942d0d9e0a9406481370292028430d81e5020a0314014836d0481032606380df00b6075c36782a502d6032418481750142428c120813183fa052a064c2890df6177435240c781be0324851805b02d6140427486e50262075c89593250142031a064c50101be05ac18486e501e6058c09b8185264a1b34064905f025d0616098805a82c7037c0b583090dca1404079805b02624c9406486a481bf4b140b1831901be1b3a0b1c1630a0a46020b1c50502d609ea093ce751f6607f41098fc1010e446a06fc54b25f102d60e581d50309021602d825f010a04dc00a805a810b0e5c9cb80df016a021206fc26d00b5021607380850dfe07a418e81db206220dc3a3805b010a037c0738163014206340ca81270a2220cc18d41e9817e016a042c05b010a00320bdc1150226063c149807302f506be18780c0833b007c752411f8a92473a02fc01f0c5d00a67d28fc504863a5a00fc0290bb218ac00f90a3045200ee1578f1a807309f473e401f8bb600a477f80390bb217542eb86290c56168408f8f7b1f263f7c7b9803b24de1df433d805f07ca0b7475e905f003d017e01c80290baa047c7bd85d71fbe176c77f85d91f2600ec937877d0cf63dcc3148fab00ca32648af819c803f017c73e8f7d221e007c7f187fb1f99047e2df85d70baa176401480390bb63bfc12e811f0f021e743be867b0b4218ac11983e50c52417c13c829d0d0e3eb464c8f74823f047c0f494d51ef1067613891271fb9052e14f8f98823f00ec3bf811f24de09747ef40b3816602bc228405987220e848aa904a80af17ec3538286805b00b402c4039844e08c401485db0bb21754314862b1dfe06bc02b82b119ba1df433d82b50c5618a42ec80290462089c2ed8eff033a062402b85d7033e06bc2ea82b119ba1df433d814b0f0a1f2412180391da9)))) (q (q (ReplayFast.packedGroup 6 0x3ea00ec09d039a007401e8071223602740134071817a0074000805b033a4a440008229051a02c200ec001013a077c222804901ca446c05e805b033a00740658093020601c42f4822d0219024e07c8001004602740ef804901ca446c05e844500b6067400e809301960264058c98313ad02661128195032e01d40bf4093851a037404c822304cd007607c809d01ca016c0ce8063010200040ef8a090092446c05e8023294e4984070801d139227ec049828d270a08949ad4093852a518c4e5899b0126276204ec0f90002008c04e8001294e0f8a04ec0f923b61934916403b806602e2010c021007501ee033807a80db0234043807f21d61bb405981810316008c34e860100da040c226809d012203242f080b08187021404380af0c9a057a019c0330496084c7974095842e057a030c061012902e679581791e79025604a8e3480c3018477982131de102ae3c78ee881373b7477182471dbd01c603880fe812b38e41238e36800b50d488980ff263a0012006c00d1fb23a3c1258fbe80ab01241e985a502460254089808900de37dc21f80970092036402a409589aa52a42d0803e80c3092c12a8ef4806739141238e3e804300cc084400b801602340428021014208f493c8060807f020c1e9402181420214043810b011a008401f810880af018c06c400b811a0214005927900ad002e005808503160454222803f010e02540858108812b062c030c085010e0442005c18b022a03440c4811303060234043808500ae446c29083d300160c7c3778237254e31ec34f80f5001a3be476d8ff91d1e1b4c7b440578316021401f80870506042201fc085010e0a0c05080850067096c10e8e3e80171a4c0054031810a028401881fb02264a6c0668085006207ec340808304e500c604280a10d02455402f860300420462005c00b1c8e092c79f400b80163cc2017c0970042248c08a400b801600bc79f400b806600c4790800b015e3fa412b8fd480173c843268787001602ac88d40318066398474680310c061764326878705ba026c0058e2b07a6025473d803f196a030a019c0b91cc200cc74381d91cf500ce062809524f239442e384d51c76134c7ab84cf013612e46268d27087e389c85180331cae01843c590b103da0acc02b8e9322ca06d2062ce7b091638ac8ed80c388be3a4205cc2131e7d02a61f180a907c102be043808d01720f8c054c5a1050901961288fba801b003473982131f61014e00080870506014c050813080a700040438283023e020c1e9801f20be3ce40298f4680ab168402f905f023e049c0298e8304aa3f6a029c24708b63fda000c0a10001014634e80c48003044c02d8031025a0394000869b00a2014c796824b1e75014e73b8e8908b639a2028c051006204b472082531e550146018812d04ae091471f400180aa04540188051013604b407280a9088a02bc071915500be18140ee822d026e014c1388133018600040328257048a39bc7268e6d0d1a0a8a032ceff025e094c0328e548267015408a8031025a039402f860522aa111413b81331cee3f2c7b88eff0c6a09743c44133822a0154018812d088a0924346813504ba0a8c0008132826f015408a8031025a039402f860522aa014404d84451c66030c13b8f3b049204cc12e81359c9e092c7b2413385d2116c7b740c381863bfc09782531cfa395440e8e7a825f3eac7338fad10023db2061c257048a08347378e4d103a39b202ac0c300aa009a096c05101360a0a095c60300bd047e046805a8233096401c868703d5044614180cc802b0444345801482231a2c7ca410ba3e20aec089404da23607dc026819681cf0a5c4eb4037806e0c4a058c0e10162039a083c2651419009611d8025047903e601880b681ef02940578112804f009c78e8f2d043a3cea002c11f000903ce127800481df0fa400240db81b60012075c4210009039e90780048117022c002408f811e001206fc1650009035e10a800481a7264c00240cf8f26001201ac035000902f605e80048193064c00240c591da0012060cba5000902fe9a880048177322400240b9a7b6001205bd35f000902d689a800481674bb400240ada3f20012055d13d000902a688b8004813715c400240978b06001204ac4fd000902362858004810f141400240858a1e0012040c71d000901a62b9800480c71c8c002405d8e42001202dc58f000901462c48004807f161c00240318a920012015c0cf0009009e0138f2b043e3c6a013c24502a23c6200dc0a1031d005e250931c802b08ac7d6400d848e0954740400989a2001600680050012005402d80f3188648e4a13855701aa403c6e380a50266005c00d810b0fb219dc89383d303fe02cc41e401b80b6371c099900f01aa155c00480f305a6220433b91ce802f003402d92391886005c0028009026e016c079820103b61b3c7fd868b1ffd005e034800d81ce00540e780170272002409b805b015600340358297011900360068323004d003600a8095007e0e140048139015604dc079800d00560a84054808d07220c9c59040178062005c00d805b01ae046200dc05b017e006c09d805a802f0014004813700b60c140624005800a1814004805100be082c02880050422005402d80a528e6005c0f0405180c64b1c018400581be001200cc38f202900160028019027202340558009052e) (ReplayFast.packedGroup 5 0x412c9ab4013800e023400990fb0d9d004e07c86ed001e43ec009816d1fcd004e003808d0be2003e0038085011a03e4006800b00d6023c87d80410372022404b81a3001e206c0098031002e082402f90a5002a3cf2009c6cf0dda03d41108fe6801347d40e64007800e02840068a0d0012004c912836701ce2722009c00701f202842444009800e0c9c1d480a101f200341c883a10666004c05980bb018200d40b6849d013e010c00480268027001c193839107420ccc0509053258200340098291051650d482f80a700b20492009c00701420c9c82989c901f20ea402e800d01422834011820b13e6269450781691421002602f819d0c0a4d72003c0070eb203e4003908d01c9001e07c800d002600cc012838f063a1f04087819700464a2400c860500be0024003814c804b004c07c8327021e00cc02d800d004a017c8aa860500b204a40b68fc31d2a094c7f74025864e065c0ca812101f2043c0118009000e009487d814c806703e4376831d244a065c0ca836706024a2402540138c0603e4193801303290096042808b004a022c01180850176029c0cb812102ee01dc03a8063010a10b40cb80bb01160f24a2682b3020a1e340948e2d1d6e3b0c3d58eb4804b033c07e400d804a03e40068a08804b0094006c00d014a0214050947301f218b40198047027e2442012ca1101f2008c4d2800d01b6159c01e89fb06c600343168085014e011c01980f9004a0c3c18f816d02a900f6507800d0102034a019c00d010a029c165402784a201947c582691f7d00761928c76801b009c00e800d00b600cc01e805101c900f611881cc806703e463d801d0002122c1f183e123b6086c0584027804e00cc07c864d23ea0092019c01d039a00cc013c0f9003a05c400e80268067007406f805b001a013434e90bc803b00349be80f9091203e401189a5011a280c2a18a0908f20074277800d016626dc0198081141e28449fe89e5063200f44b08234807b0a941de92790482046c1978dbd0fb900ce07c8a09003a06a479c401d81f21934019400d801a028401e400d803a02340069497009100f600e808d001a525c01e8021003a062c046800d03ee08a40c080f9050201b402a830900f501560c0818b01f20674036828d04090126010803d801a03e4326400d801a0074019c0f9015e0252006c01d011a03e411a804920520f4c93c807f0006003479a8f2b1dfa00cc0c58181030e3c5404d8ec9006f0bac01b400d803a08d407c808d00920f4c03f80032052003450484c5013606040be803304fe3cf47a1826f1c81003600e808d01f2020c1e9805700fe03540508055001a01842628bc7055a)) (q (ReplayFast.packedGroup 4 0x26042800f000706040014005800a03e45044005800a00340048195031a021400b80c3104200ea004c4b9063e1222002c0a7000a03e48fa4005800603b4002800d018e0022002c0a1000603b40278a088007003404280a1010e47d40018235018e021c5048085001a041c1a44003810e02148fa80a10316061c046800b03ee43ac8a9809b012247d45049279000a1f1c00a807f000500562628ec91e2a00dc79a400b814201a466f8007001a27040068069015a019c0e48cdf000e002c08080cb01e21984393400b801600340518052802703e4244400b81f2016c05380ef014e002c046801300fe43ac0e14013941202ac001400b801a00a42444007864e0ea40058007010a023407c800d00ba00640548015030200ec88d811d21ee004c2f88f42802b03e4003808d010a0064054800b14120084875807f0029008607c8007011a021419380190152052401d4019800e021407c800d002e085c003800d010a005c0c080f90016282411a80c7002b00541a44017804204ac0af401380160052007c0c30075002e1938007010a0224005800f011a03e400683a9138e028403c8113005e0aec09e81290071003e1c880bf0026003c00ac00d000e02140834013802a001c009831d27624d5c105818110fd00561c88007010a003402f91550c0a) (q (ReplayFast.packedGroup 3 0x2400d800b04d6215c1638073085a111493b80b48017000c00080a5001e0284089800b00060024050800102f6003c008810f045a001c089800d10ce004c5e986ed00fa089c7ab8e330d263bfc0168e808027000c43c400f800603ac00040098006000407580088017111407940098006043c116801f00020c9418f80a1022601bc052804500b60c3c003800d01ae1c9c376806926c603cc0bb82ad088a045c13a807d1eae056c83086d10d26000c77f8ed91fa207d47f3400380120214006801f0016060c001808d001e49e40a0400f801a021400180168017003404680850006002400f800b0052004a005c03f002d) (ReplayFast.packedGroup 2 0x800300550006000800500d226da002c001142200040068a0d071a00143bc884526150016000838d0ab606fc0a780048003000c003800d016a000c00080a101ca011c087814702a602dc00e908d046d000600180a1000203dc08980e90006028400080f70226043c0528007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31778 : (runProg 6 (evenMask 217) (s31778,get4 s31778 0) p31778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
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
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h64 h76 h80 h84 h88 h102 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7851 u64 64),(R u1 Z3 1)⟩,⟨Z936,(R (R (R Z4865 u8 8) u60 60) u124 124),Z936,Z936⟩,⟨Z1829,(R Z5852 u127 127),Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z6644,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4046 u8 8) u127 127),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1186,(R (R Z5232 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6106,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R Z6861 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u103 103),Z4408,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1406,(R (R Z5496 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u76 Z2272 76),(R (R Z6298 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3180 u64 64),(R (R Z7406 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4711 u60 60) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1557 29),(R Z5646 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6442,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3491,(R Z7733 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R (R Z5070 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1854,(R (R (R Z5872 u60 60) u124 124) u127 127),Z1854,Z1854⟩,⟨(R (R Z2654 u20 20) u60 60),Z6704,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4176,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u29 Z1255 29),(R Z5276 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,Z6148,Z2164,Z2164⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6944 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4475,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1450 84),Z5528,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2316 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3306,(R (R Z7448 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4757 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5695 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z6532 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3555,(R Z7753 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1967 102),Z5996,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2752,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2752,Z2752⟩⟩,⟨⟨Z275,Z4216,Z275,Z275⟩,⟨Z1329,(R Z5430 u127 127),Z1329,Z1329⟩,⟨Z2199,Z6200,Z2199,Z2199⟩,⟨Z2982,(R (R Z7151 u64 64) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4543 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z5568,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6352,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z748 u16 16),(R Z4802 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u38 38),Z5736,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2523 49),(R Z6566 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R Z7786 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4007 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,Z5181,Z1139,Z1139⟩,⟨(R u39 Z1989 39),Z6046,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u102 Z2780 102),Z6843,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z294,Z4328,Z294,Z294⟩,⟨Z1362,Z5459,Z1362,Z1362⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨Z3018,(R (R Z7300 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4662 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1509 29),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6396,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z883,(R Z4828 u8 8),Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z5776 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6608 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3710,(R (R Z7811 u64 64) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),(R (R (R Z4891 u8 8) u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,Z5858,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4124,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1195 u88 88),Z5245,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z6114,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6865,Z2846,Z2846⟩⟩,⟨⟨Z380,(R (R Z4412 u60 60) u124 124),Z380,Z380⟩,⟨Z1410,(R Z5502 u127 127),Z1410,Z1410⟩,⟨Z2279,(R (R Z6310 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3195,(R (R Z7414 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4722 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1567 29),Z5656,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6494,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3498,Z7738,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z5090,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1864,Z5960,Z1864,Z1864⟩,⟨(R u84 Z2667 84),Z6735,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z194,(R (R Z4180 u60 60) u124 124),Z194,Z194⟩,⟨(R u93 Z1287 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z6158,Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z465,(R (R Z4502 u60 60) u124 124),Z465,Z465⟩,⟨(R u29 Z1468 29),Z5535,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4767 u8 8) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5701 u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z6540 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,(R Z7770 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3963 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5141,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6006,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2763 102),(R (R Z6791 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z282 102),Z4239,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1347,(R (R Z5440 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2211,Z6210,Z2211,Z2211⟩,⟨Z2992,(R (R Z7193 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z504,Z4568,Z504,Z504⟩,⟨(R u93 Z1497 93),Z5572,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6366,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3339,(R (R Z7468 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1749 102),Z5741,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2527 49),Z6576,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3639,(R Z7797 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4023 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z5188,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1999 39),Z6066,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2796,Z6849,Z2796,Z2796⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4358 u60 60) u124 124),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1369,(R Z5463 u127 127),Z1369,Z1369⟩,⟨Z2239,(R Z6262 u104 104),Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),Z4668,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1529 93),Z5593,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6414,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z7555,Z3451,Z3451⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4837 u8 8) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5783 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R Z6616 u104 104),Z2575,Z2575⟩,⟨Z3721,Z7818,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z970 84),(R (R (R (R Z4902 u8 8) u60 60) u124 124) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,(R (R Z5863 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4148,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1199 u88 88),Z5263,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R u24 Z2853 24),Z6874,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4420 u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1414,(R Z5508 u127 127),Z1414,Z1414⟩,⟨(R Z2289 u124 124),(R (R Z6314 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3209,(R (R Z7421 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R (R Z4727 u60 60) u124 124) u127 127),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1581 93),(R Z5662 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6504 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3505,(R Z7742 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),(R (R Z5099 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1869 u104 104),Z5974,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6756 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4187 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z5309 u127 127),Z1304,Z1304⟩,⟨Z2185,Z6178,Z2185,Z2185⟩,⟨Z2942,(R (R Z7080 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z483 u12 12),Z4508,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,(R (R Z7456 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u80 80),(R Z4774 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6548,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R Z7774 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,(R Z3984 u8 8),Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1975 102),Z6016,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2771,Z6801,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z286 102),Z4246,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1353,Z5447,Z1353,Z1353⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨(R Z2996 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z524,(R (R Z4579 u60 60) u124 124),Z524,Z524⟩,⟨(R u29 Z1501 29),(R Z5576 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z6378,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R (R Z7477 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4816 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1757 102),(R Z5746 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2531 49),Z6586,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R Z7801 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5192 u127 127),Z1148,Z1148⟩,⟨(R u39 Z2038 39),Z6076,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2817,Z6853,Z2817,Z2817⟩⟩,⟨⟨Z329,Z4374,Z329,Z329⟩,⟨Z1380,(R Z5472 u127 127),Z1380,Z1380⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7362 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z554,(R (R Z4684 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1533 93),Z5606,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6424,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R Z7605 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z920 84),(R Z4845 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1821,Z5839,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6622 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3733,(R Z7829 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5063,Z980,Z980⟩,⟨Z1847,(R Z5868 u127 127),Z1847,Z1847⟩,⟨(R (R Z2650 u20 20) u60 60),Z6692,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z179 84),Z4164,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1210 24),Z5270,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2158,(R Z6138 u104 104),Z2158,Z2158⟩,⟨Z2868,(R Z6883 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4459 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1442 76),Z5522,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2312 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R (R Z7444 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4753 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z6518,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3545,(R (R Z7747 u64 64) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),Z5105,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5988,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2731,Z6773,Z2731,Z2731⟩⟩,⟨⟨Z255,Z4207,Z255,Z255⟩,⟨Z1321,Z5421,Z1321,Z1321⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨Z2965,(R Z7129 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z491,Z4529,Z491,Z491⟩,⟨(R u93 Z1489 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3323,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z722,(R Z4782 u8 8),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5716 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,Z7778,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3996 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,Z5176,Z1105,Z1105⟩,⟨(R u39 Z1981 39),Z6030,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2775,Z6839,Z2775,Z2775⟩⟩,⟨⟨Z290,(R Z4251 u127 127),Z290,Z290⟩,⟨Z1357,(R Z5453 u127 127),Z1357,Z1357⟩,⟨Z2229,Z6240,Z2229,Z2229⟩,⟨Z3011,(R Z7270 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R Z536 u12 12),(R Z4586 u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),(R Z5580 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6386,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3375,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4824 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R (R Z5750 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6596,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3684,(R Z7806 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1155 24),Z5218,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2084 45),Z6088,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),(R Z6857 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z340,Z4382,Z340,Z340⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨(R Z2263 u60 60),Z6288,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4699 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,(R Z5616 u127 127),Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z6434,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,(R Z7689 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z924 84),(R Z4855 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1825,(R (R Z5847 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6632,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3741,Z7840,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z957 u20 20),(R (R (R Z4886 u8 8) u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,(R (R Z5854 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6648,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4047 u8 8) u127 127),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1191,(R Z5234 u127 127),Z1191,Z1191⟩,⟨(R u109 Z2116 109),Z6108,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R (R Z6862 u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4409 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1407,Z5497,Z1407,Z1407⟩,⟨Z2273,(R (R Z6300 u16 16) u80 80),Z2273,Z2273⟩,⟨(R Z3181 u64 64),(R (R Z7408 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4712 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1564 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,Z6444,Z2467,Z2467⟩,⟨Z3493,Z7734,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),Z5071,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨Z2660,(R Z6709 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4177 u60 60) u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1278,(R (R Z5295 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2165,Z6152,Z2165,Z2165⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6951 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4476,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1451 76),(R (R Z5529 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3310,(R (R Z7449 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4764 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),Z5696,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2507 113),Z6534,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3559,Z7757,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),Z5127,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1968 102),(R Z5998 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2757 u38 38),(R (R Z6786 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z276,Z4227,Z276,Z276⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨Z2205,(R Z6202 u104 104),Z2205,Z2205⟩,⟨Z2989,Z7168,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4544 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6358,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z750,(R Z4803 u8 8),Z750,Z750⟩,⟨(R Z1735 u38 38),(R Z5737 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2524 49),(R Z6570 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,Z7792,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4008 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R Z5182 u127 127),Z1140,Z1140⟩,⟨(R u39 Z1993 39),Z6050,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2782,Z6845,Z2782,Z2782⟩⟩,⟨⟨Z300,Z4330,Z300,Z300⟩,⟨Z1363,Z5460,Z1363,Z1363⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨(R Z3023 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4663 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1510 29),(R Z5586 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3424,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z900,(R Z4834 u8 8),Z900,Z900⟩,⟨(R Z1813 u103 103),Z5777,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6612 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3716,(R Z7813 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z967 84),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R Z5859 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4130,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1196 u88 88),(R Z5246 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2133,Z6116,Z2133,Z2133⟩,⟨(R u24 Z2847 24),(R Z6868 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4414,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1411,(R (R Z5503 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u76 Z2281 76),(R (R Z6311 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3205,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4723 u60 60) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1568 29),Z5659,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2484 u80 80),Z6496,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3500,Z7739,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1029 84),Z5092,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1865 u104 104),Z5962,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2670 84),Z6743,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z195 1),Z4183,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R Z5306 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z6162,Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z476,(R (R Z4503 u60 60) u124 124),Z476,Z476⟩,⟨(R u29 Z1475 29),Z5536,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3314 u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4769 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5702 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6542,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3581,(R Z7771 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3979 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6008,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2764,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4242 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1348,Z5441,Z1348,Z1348⟩,⟨Z2212,Z6216,Z2212,Z2212⟩,⟨(R Z2993 u124 124),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z505,Z4574,Z505,Z505⟩,⟨(R u93 Z1498 93),Z5573,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6368,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R (R Z7470 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4812 u8 8) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1751 102),(R Z5742 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,(R Z7798 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R Z5189 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2002 39),Z6068,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2797 39),Z6850,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4359 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1370,Z5466,Z1370,Z1370⟩,⟨Z2240,(R Z6264 u104 104),Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),Z7323,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z548 76),Z4680,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6416,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3452,(R Z7589 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z906 u20 20),(R Z4838 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1818,(R Z5785 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6618 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3722,Z7819,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z971 84),(R (R Z4903 u8 8) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,(R Z5865 u127 127),Z1838,Z1838⟩,⟨Z2626,Z6676,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z176 76),Z4151,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1200,Z5264,Z1200,Z1200⟩,⟨Z2152,Z6130,Z2152,Z2152⟩,⟨(R u24 Z2856 24),Z6875,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4431,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5516,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2297 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1582 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6506,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,(R Z7743 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5100,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1870 u104 104),Z5976,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2708 113),Z6766,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4188 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z5310 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2186,Z6180,Z2186,Z2186⟩,⟨Z2946,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z486 76),(R Z4511 u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1486 93),(R Z5541 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R (R Z7457 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),(R Z4777 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5713,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,(R (R Z7775 u64 64) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,(R Z3990 u8 8),Z88,Z88⟩,⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R (R u102 Z1976 102) u104 104),Z6018,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2772 102),Z6809,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z287,Z4247,Z287,Z287⟩,⟨Z1354,Z5448,Z1354,Z1354⟩,⟨Z2223,Z6228,Z2223,Z2223⟩,⟨Z2997,(R Z7249 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z529,(R (R Z4580 u60 60) u124 124),Z529,Z529⟩,⟨(R u29 Z1502 29),Z5577,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6380,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4819 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R (R Z5747 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6588,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,(R (R Z7802 u64 64) u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4035 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1149 24),Z5209,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨Z2820,Z6854,Z2820,Z2820⟩⟩,⟨⟨Z331,Z4375,Z331,Z331⟩,⟨Z1382,Z5488,Z1382,Z1382⟩,⟨Z2244,Z6276,Z2244,Z2244⟩,⟨(R Z3051 u127 127),Z7364,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z555,Z4687,Z555,Z555⟩,⟨(R u93 Z1534 93),(R Z5607 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R Z7607 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1822,(R (R Z5840 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R Z6624 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3735,Z7833,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z5066,Z981,Z981⟩,⟨Z1848,(R (R Z5869 u60 60) u124 124),Z1848,Z1848⟩,⟨(R Z2651 u20 20),Z6694,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z180,Z4167,Z180,Z180⟩,⟨(R u24 Z1216 24),Z5273,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2159,(R Z6140 u104 104),Z2159,Z2159⟩,⟨Z2871,(R (R Z6932 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4460 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1444 84),Z5525,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2313 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4754 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6520,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,Z7748,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5109,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1917 109),Z5990,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z6774,Z2734,Z2734⟩⟩,⟨⟨Z264,Z4210,Z264,Z264⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2191,Z6194,Z2191,Z2191⟩,⟨(R Z2970 u60 60),(R Z7145 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4531,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1490 93),(R Z5550 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4783 u8 8) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,Z7780,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3999 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1107 24),(R Z5177 u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z1983 39),Z6034,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u102 Z2776 102),(R Z6840 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z291 102),Z4314,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1358,Z5454,Z1358,Z1358⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨Z3012,Z7281,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z539 76),(R Z4588 u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1506 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6388,Z2382,Z2382⟩,⟨Z3382,(R (R Z7484 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4825 u8 8) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z6602 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3691,(R (R Z7807 u64 64) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4040 u8 8) u60 60) u124 124),Z139,Z139⟩,⟨(R u24 Z1158 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2089 45),Z6090,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6858 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z343,Z4384,Z343,Z343⟩,⟨Z1394,(R Z5493 u127 127),Z1394,Z1394⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6294 u16 16) u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7401 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4700 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1554 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6436,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R Z7707 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z926,(R (R (R Z4856 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨Z1826,(R Z5849 u127 127),Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6636,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3756,(R Z7841 u64 64),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z958 u20 20),(R Z4887 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,(R Z5856 u127 127),Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4048 u8 8) u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1193,Z5237,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z6863,Z2843,Z2843⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4410 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1408,(R Z5498 u127 127),Z1408,Z1408⟩,⟨(R u76 Z2275 76),(R (R Z6308 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3182 u64 64),(R (R Z7409 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4714,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1565 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2473,(R Z6446 u64 64),Z2473,Z2473⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),(R Z5072 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨(R u84 Z2661 84),(R Z6712 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4178 u60 60) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1281 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z6154,Z2174,Z2174⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7068 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5530,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2318 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7450 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),(R Z5697 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3563,(R Z7765 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1969 102),(R Z6000 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2758 u38 38),(R (R Z6787 u16 16) u80 80),(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z4231,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2209,(R Z6204 u104 104),Z2209,Z2209⟩,⟨Z2990,Z7170,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z501 76),(R Z4550 u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),Z5570,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6360,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z771 u80 80),(R Z4806 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,Z5739,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z6572 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3633,(R Z7793 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4011 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R (R Z5184 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1996 39),Z6062,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,(R Z6847 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z314,Z4354,Z314,Z314⟩,⟨Z1365,(R (R Z5461 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨Z3041,(R (R Z7304 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4664 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6410,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩,⟨⟨Z901,(R (R (R Z4835 u8 8) u60 60) u124 124),Z901,Z901⟩,⟨(R Z1814 u103 103),(R Z5778 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6614 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3718,(R (R Z7814 u64 64) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z968 84),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1835,(R (R Z5860 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4132,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1197 u88 88),Z5253,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u24 Z2850 24),Z6869,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4416,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1412,(R (R Z5506 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u76 Z2283 76),(R (R Z6312 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3207,(R (R Z7419 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4724 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6500,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3501,(R Z7740 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),Z5095,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1866 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2673 84),Z6744,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z200 1),Z4184,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1293 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,Z6172,Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z477,(R (R Z4504 u60 60) u124 124),Z477,Z477⟩,⟨(R u29 Z1483 29),Z5537,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7454 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4770 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5703,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6544,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3582,(R Z7772 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3980 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z5146,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6012,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2768 102),Z6797,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z284,(R (R Z4243 u60 60) u124 124),Z284,Z284⟩,⟨Z1349,(R Z5442 u127 127),Z1349,Z1349⟩,⟨Z2215,Z6218,Z2215,Z2215⟩,⟨(R Z2994 u124 124),(R (R Z7196 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z510,Z4576,Z510,Z510⟩,⟨(R u93 Z1499 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6374,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,(R (R Z7472 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z776,(R Z4814 u8 8),Z776,Z776⟩,⟨(R u102 Z1755 102),(R (R Z5744 u60 60) u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2529 49),Z6580,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R Z7799 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R Z5190 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u39 Z2035 39),(R Z6070 u104 104),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2802,Z6851,Z2802,Z2802⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4360 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1374,Z5469,Z1374,Z1374⟩,⟨Z2241,Z6268,Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7324 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R (R Z4682 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1531 93),Z5604,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6418 u104 104),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3454,(R Z7597 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z907 u20 20),(R Z4839 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1819,(R (R Z5786 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z6620 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3725,Z7821,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z972 84),Z5061,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1840,(R (R Z5866 u60 60) u124 124),Z1840,Z1840⟩,⟨Z2628,Z6680,Z2628,Z2628⟩⟩,⟨⟨(R u84 Z177 84),Z4152,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u24 Z1203 24),(R (R Z5265 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨(R u24 Z2859 24),Z6879,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4451,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1440,(R (R Z5518 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3233 u64 64),(R (R Z7435 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4731 u127 127),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1590 93),Z5687,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6508,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3517,(R Z7744 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5101 u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6770,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z4203,Z244,Z244⟩,⟨Z1310,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1310,Z1310⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨Z2952,Z7103,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z488 76),Z4515,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),Z5545,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R (R Z7458 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u80 80),(R Z4780 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5714 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6554,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7776,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1098 24),Z5174,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u39 Z1978 39),Z6020,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2773,(R Z6810 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u102 Z288 102),Z4248,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1355,Z5449,Z1355,Z1355⟩,⟨Z2224,(R (R Z6234 u16 16) u80 80),Z2224,Z2224⟩,⟨(R Z2998 u124 124),(R Z7257 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z530,Z4583,Z530,Z530⟩,⟨(R u29 Z1503 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6383,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3372,(R (R Z7480 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4822 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3680,(R Z7803 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1152 24),Z5212,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z2056 u8 8) u38 38),Z6080,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6855 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z332,Z4378,Z332,Z332⟩,⟨Z1383,Z5490,Z1383,Z1383⟩,⟨Z2247,Z6280,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7371 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z557,(R Z4692 u127 127),Z557,Z557⟩,⟨(R u93 Z1535 93),Z5611,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6428,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R Z7608 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z922 84),(R Z4847 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1823,Z5841,Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3737,(R Z7836 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z5067,Z988,Z988⟩,⟨Z1852,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1852,Z1852⟩,⟨(R (R Z2652 u20 20) u60 60),Z6696,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4174,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z5274 u60 60) u124 124),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2160,Z6142,Z2160,Z2160⟩,⟨Z2877,(R (R Z6941 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z420 1),Z4464,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1445 76),Z5526,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2314 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3304,(R (R Z7446 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4755 u8 8),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5692 u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),Z6524,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3547,Z7750,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5110,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u102 Z1956 102),Z5992,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2736,(R (R Z6783 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4211,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1323,Z5427,Z1323,Z1323⟩,⟨Z2197,Z6196,Z2197,Z2197⟩,⟨Z2978,(R Z7147 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z497 76),Z4538,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1491 93),Z5566,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z746 u16 16),(R Z4799 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R Z7781 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4003 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1108 24),Z5179,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z1984 39),Z6038,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u102 Z2777 102),Z6841,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z292 102),Z4318,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1359,Z5457,Z1359,Z1359⟩,⟨Z2232,Z6244,Z2232,Z2232⟩,⟨Z3016,(R (R Z7298 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z541 76),Z4651,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),(R Z5583 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3408,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3408,Z3408⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4826 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z5752 u127 127),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z6604 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3707,(R Z7808 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R Z4043 u8 8),Z141,Z141⟩,⟨Z1167,(R Z5221 u127 127),Z1167,Z1167⟩,⟨(R u45 Z2090 45),Z6092,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6859 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z347,Z4399,Z347,Z347⟩,⟨Z1395,Z5494,Z1395,Z1395⟩,⟨Z2269,(R (R Z6295 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7402 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z595 76),Z4702,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1555 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6438,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R Z7708 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z927,(R (R Z4858 u8 8) u127 127),Z927,Z927⟩,⟨Z1827,(R (R Z5850 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6638,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3758,(R Z7845 u64 64),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3771,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z959 u20 20),(R (R Z4888 u8 8) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1832,(R (R Z5857 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4122,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1194,(R (R Z5244 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u109 Z2122 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2844 24),Z6864,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4411 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1409,(R (R Z5500 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u76 Z2277 76),(R (R Z6309 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3183,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z606 76),Z4716,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1566 29),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u104 104),(R Z6448 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3496,Z7736,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨(R u84 Z1024 84),Z5088,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R u84 Z2664 84),Z6726,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4179 u60 60) u124 124),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1286 93),(R Z5302 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z6156,Z2176,Z2176⟩,⟨(R u49 Z2895 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨(R u84 (R u76 Z1456 76) 84),(R Z5531 u127 127),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2319 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z671,(R Z4766 u8 8),Z671,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5699 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6538 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,(R Z7769 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,Z5136,Z1065,Z1065⟩,⟨(R u102 Z1970 102),Z6004,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2760 u38 38),(R (R Z6788 u16 16) u80 80),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z281,Z4235,Z281,Z281⟩,⟨Z1345,Z5439,Z1345,Z1345⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,⟨Z2991,(R (R Z7192 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z502,Z4567,Z502,Z502⟩,⟨(R u93 Z1496 93),(R Z5571 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z772 u80 80),(R Z4809 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u38 38),(R (R Z5740 u60 60) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3635,(R Z7796 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R (R Z5187 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1998 39),Z6064,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2795 39),(R Z6848 u104 104),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4357 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1368,Z5462,Z1368,Z1368⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨Z3045,(R (R Z7305 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z546 76),Z4667,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),Z5592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,Z7552,Z3430,Z3430⟩⟩,⟨⟨(R Z904 u20 20),(R Z4836 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1815,(R (R Z5780 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z6615 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3719,(R Z7815 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z969 84),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1836,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z174,Z4136,Z174,Z174⟩,⟨(R Z1198 u88 88),(R (R Z5255 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,Z6120,Z2150,Z2150⟩,⟨Z2852,Z6872,Z2852,Z2852⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4418 u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1413,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1413,Z1413⟩,⟨(R u76 Z2286 76),(R (R Z6313 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3208,(R (R Z7420 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R (R Z4726 u60 60) u124 124) u127 127),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1580 93),Z5661,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6502 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3503,(R Z7741 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z5096,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1867 u104 104),(R (R Z5972 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2675 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4186 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z5308,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,(R (R Z6174 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u113 Z2934 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4507,Z478,Z478⟩,⟨(R u93 Z1484 93),Z5538,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3316 u124 124),(R (R Z7455 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z696,(R Z4773 u8 8),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5705 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6546,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z7773 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3983 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5147 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6014,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2770 102),Z6799,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z285,(R (R Z4244 u60 60) u124 124),Z285,Z285⟩,⟨Z1350,Z5443,Z1350,Z1350⟩,⟨Z2217,Z6220,Z2217,Z2217⟩,⟨(R Z2995 u124 124),(R (R Z7199 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4577 u60 60) u124 124),Z512,Z512⟩,⟨Z1500,Z5575,Z1500,Z1500⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6376,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3353,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z830,(R Z4815 u8 8),Z830,Z830⟩,⟨(R u102 Z1756 102),Z5745,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2530 49),Z6584,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,(R Z7800 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4033 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2036 39),Z6074,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2807 39),Z6852,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z328,Z4364,Z328,Z328⟩,⟨Z1376,(R (R Z5470 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R Z7354 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4683 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1532 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R Z6420 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,Z7598,Z3456,Z3456⟩⟩,⟨⟨Z908,(R Z4842 u8 8),Z908,Z908⟩,⟨Z1820,(R (R (R Z5787 u60 60) u124 124) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6621 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3729,Z7828,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5062,Z979,Z979⟩,⟨Z1846,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1846,Z1846⟩,⟨(R Z2649 u60 60),Z6690,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u76 Z178 76),Z4163,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1205 24),(R Z5267 u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨Z2867,(R Z6880 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z406,(R (R Z4458 u60 60) u124 124),Z406,Z406⟩,⟨(R u84 Z1441 84),Z5521,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2301 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),(R (R Z7442 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4732 u127 127),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1591 93),Z5689,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),Z6512,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3540,(R Z7745 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5103,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5980,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2714 113),(R Z6771 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1317,Z5420,Z1317,Z1317⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,⟨Z2953,Z7124,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z489 76),Z4527,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),Z5547,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,(R (R Z7459 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5715,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1099 24),(R (R Z5175 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u39 Z1980 39),Z6024,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u102 Z2774 102),Z6813,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4250 u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1356,(R (R Z5451 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2225,(R (R Z6236 u16 16) u80 80),Z2225,Z2225⟩,⟨Z2999,(R Z7267 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R u29 Z1504 29),Z5579,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6384,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3373,(R (R Z7481 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1770 39),(R Z5749 u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2550 113),Z6594,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3682,(R Z7804 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1154 24),Z5217,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R Z2835 u127 127),(R Z6856 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z334,Z4379,Z334,Z334⟩,⟨Z1386,(R (R Z5491 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2253,Z6284,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7372 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z564,(R (R Z4698 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1536 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3463,(R (R Z7611 u64 64) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4848 u8 8) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1824,(R (R Z5844 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6630,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3739,(R Z7839 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),Z5068,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,(R Z5871 u127 127),Z1853,Z1853⟩,⟨(R (R Z2653 u20 20) u60 60),Z6701,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z182 76),Z4175,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,Z5275,Z1254,Z1254⟩,⟨Z2162,Z6146,Z2162,Z2162⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6943 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z429,Z4469,Z429,Z429⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5527,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2315 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3305,(R (R Z7447 u16 16) u80 80),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4756 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1645,Z5694,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3550,Z7752,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z5112 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u102 Z1957 102),Z5994,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2749,(R (R Z6784 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4215,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1327,(R (R Z5428 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2198,Z6198,Z2198,Z2198⟩,⟨Z2979,(R Z7149 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4542 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1492 93),Z5567,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6350,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(R Z4800 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u38 38),(R (R Z5735 u60 60) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2522,Z6564,Z2522,Z2522⟩,⟨Z3619,Z7785,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4006 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1111 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1987 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u102 Z2779 102),Z6842,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z293 102),Z4326,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,⟨Z2233,Z6252,Z2233,Z2233⟩,⟨Z3017,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z542 76),Z4655,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1508 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6394,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3412,(R (R Z7486 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4827 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z5771 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2554 113),(R Z6606 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3708,(R Z7809 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4044 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1174,Z5230,Z1174,Z1174⟩,⟨(R u109 Z2110 109),Z6094,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6860 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),Z4406,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1396,Z5495,Z1396,Z1396⟩,⟨Z2270,(R (R Z6296 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3158,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z599 76),Z4703,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1556 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6440,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3489,(R Z7729 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z934,(R Z4864 u8 8),Z934,Z934⟩,⟨Z1828,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6640,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3759,(R Z7850 u64 64),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31778 ok31778)
