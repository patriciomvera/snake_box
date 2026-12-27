import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s30239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 900819985864507416) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 9298167937122211463254) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584161893) (lf 1153030365385375752) (lf 7584161893) (lf 7584161893))) (node (node (lf 1122313) (lf 117660831105048) (lf 1122313) (lf 1122313)) (node (lf 131954281660588) (lf 105563585773596) (lf 131954281660588) (lf 131954281660588)) (node (lf 130306960629901) (lf 1071941932995690510) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946257) (lf 9076536752677232869390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 900814488306475052) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9298239963929923944478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255893) (lf 1130534360702631992) (lf 15101255893) (lf 15101255893)) (node (lf 135805122822326) (lf 8707800033984021921814) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1946329101) (lf 1135023662652096579) (lf 1946329101) (lf 1946329101)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 7674476113383164837896) (lf 17248821469) (lf 17248821469)) (node (lf 3309861) (lf 8707800052675719594040) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 14227767320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101424440460528091144) (lf 1130504670667014152) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449960491) (lf 1153055654153191432) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 918841536836894748) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 9298113862040845713436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 140754333892628) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1153049057485979662) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108525670533) (lf 1080962877555081268) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 918834384642424872) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 140754334285892) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 8560036937906308562980) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 2080612377) (lf 963856087935844376) (lf 2080612377) (lf 2080612377)) (node (lf 12953575583) (lf 8265060178308352278580) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 8559955857719852957704) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 8707755023276515573828) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 7526983236581629083676) (lf 12684992653) (lf 12684992653)) (node (lf 13490495625) (lf 1130538755527983112) (lf 13490495625) (lf 13490495625)) (node (lf 110016382146554406048989228) (lf 9076626823570268815372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479093893) (lf 864780749256523806) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 8264916051025648255006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 936838892849070116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 7674728321559367811092) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546408279848181766) (lf 1135012667535679552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455200006170) (lf 954875276826345512) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389402717) (lf 1130534362313244752) (lf 8389402717) (lf 8389402717)) (node (lf 1720439936224313406) (lf 1153035864822644772) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 6510092313) (lf 1134993975837704216) (lf 6510092313) (lf 6510092313)) (node (lf 614467) (lf 117659958689846) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 7674584199774221926408) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 8781587036667273412678) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 98966985670680) (lf 2617368583) (lf 2617368583)) (node (lf 11745452175) (lf 7527046286976412385308) (lf 11745452175) (lf 11745452175)) (node (lf 100344827885064449117683724) (lf 1130533258238197772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 1153056753933271052) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95668115988618) (lf 94568939094056) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 9297978755151535980574) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1044926383417786406) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 9076545764274534137878) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13745439023113) (lf 954875276826345539) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 9297969755648862617644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1108015261108060268) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 11543085080) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 9298077857433082495048) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 8781478916191355863048) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 1153051260938453072) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 900825483422728216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 9002947931467330224136) (lf 7047028777) (lf 7047028777))) (node (node (lf 4899151881) (lf 138549404860440) (lf 4899151881) (lf 4899151881)) (node (lf 12282405043) (lf 9298023790048298139676) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 698140415546802196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138960) (lf 1153012773601722382) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7748434236364146507923) (lf 1080958476085649452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 819750793317302312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034138836) (lf 891820488761327684) (lf 15034138836) (lf 15034138836)) (node (lf 7986815033) (lf 8707908120375079010326) (lf 7986815033) (lf 7986815033))) (node (node (lf 990895282651873428) (lf 1135030264486920288) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 112161863598126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 9076428662987640897544) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 1153035866164822072) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 16912449560) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512069) (lf 1130512367248523272) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 8707502790911056789516) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 954848888547205148) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 783713199668396062) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430988) (lf 1130531059885998102) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177937) (lf 1153055654555844622) (lf 16175177937) (lf 16175177937))) (node (node (lf 954848892909928580) (lf 900827140743299136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 900825483422728232) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130531063107223622) (lf 1827019) (lf 1827019)) (node (lf 141304224719069) (lf 7305739405685070168100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 253977) (lf 86864103194648) (lf 253977) (lf 253977)) (node (lf 1581121) (lf 131953475846196) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 6789077433839769534472) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8707800059272789360708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 9297870667660967264284) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 1130481581190922252) (lf 15638012041) (lf 15638012041)) (node (lf 130307900154029) (lf 8560226075896518934540) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918820095354028164) (lf 10940039198) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 95668115193886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 1062939682415673380) (lf 14295916693) (lf 14295916693)) (node (lf 7852679253) (lf 8707754996888236507156) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 1135019264605519912) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 1062977065811017832) (lf 6241820701) (lf 6241820701)) (node (lf 141303419248833) (lf 9076861023945032040484) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351843) (lf 105557411561496) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1153011673687425032) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 9003056051943247773766) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 107215269134360) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 7084360458003596869660) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 738675560569667598) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 6789077437138304417806) (lf 7449960495) (lf 7449960495))) (node (node (lf 122893) (lf 109964249595944) (lf 122893) (lf 122893)) (node (lf 105015777091735) (lf 112160789856286) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 1071947981182058534) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896983) (lf 9076626829067826954262) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301641) (lf 14362001475) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1130537662861443182) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 1153051258119880742) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952419553314) (lf 864786790262095896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7305793433487435923464) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 1153051262549065832) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 1135012667535654936) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 1130484879457419272) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 9003056017858387312648) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9195012228) (lf 711654507528044572) (lf 9195012228) (lf 9195012228)) (node (lf 16308953267) (lf 8265060165114212745244) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1130512368053829652) (lf 5436448841) (lf 5436448841)) (node (lf 16175194349) (lf 8560117990604973473806) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190542357) (lf 13087653934) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 819754091852234792) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 206716105719864) (lf 1153051257046138902) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 2080563215) (lf 774704900767711256) (lf 2080563215) (lf 2080563215)) (node (lf 532543) (lf 138550143057966) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 6789041405042750504968) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 9076861034940148318264) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 1080987063388209176) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614601) (lf 1130531058946473992) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930667) (lf 9076473701182937939980) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3020136461) (lf 1008913529384468508) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447589) (lf 900806791724859422) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718232147) (lf 140747891458070) (lf 7718232147) (lf 7718232147)) (node (lf 17248952529) (lf 1153003977911222292) (lf 17248952529) (lf 17248952529))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 1008911876090232872) (lf 12886417590) (lf 12886417590)) (node (lf 2056403) (lf 1130537660177088582) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 7674728330355460833316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 794655) (lf 819741997224149016) (lf 794655) (lf 794655)) (node (lf 17248559295) (lf 9298239976024551850036) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 8559964864919107715080) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 8707908145663846449220) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 85766403489816) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 864776894657396764) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 1130504670935449612) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 8707908114877520871436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707908) (lf 954870333990141982) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 7822230222052832739358) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416773) (lf 1130537657895387172) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 8707908119275567382548) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145159) (lf 963880284506996808) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 1080980466318344232) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (node (lf 141303352131776) (lf 7674674288259443916838) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 29140078370853) (lf 116553870016536) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 116561118134336) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 8707610875103090622472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 1153051260267364422) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 112155286855704) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 8855247889082935050268) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1130511268139532302) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 6125057700878335901710) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 663567) (lf 1597480) (lf 663567) (lf 663567)) (node (lf 135802102669463) (lf 116558836432926) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577716439) (lf 140754334040102) (lf 16577716439) (lf 16577716439)) (node (lf 7986667575) (lf 8707745990788493377558) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410057) (lf 16107462768) (lf 3825410057) (lf 3825410057)) (node (lf 8389107757) (lf 7822338316140471222316) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 140753864188020) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 8560172056890246201400) (lf 3162391) (lf 3162391))) (node (node (lf 100617059360903) (lf 819754091852234776) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 8855446073854818779212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 8781532959386884407304) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 9076870070726705397868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 954875276826345496) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033582792) (lf 9076861008551869251592) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13422895238) (lf 864776894858919964) (lf 13422895238) (lf 13422895238)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965257) (lf 1130533258775068692) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363537) (lf 1153029266276384782) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83418980840614172431630340) (lf 954862087988478004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 12080021544) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 1130534361507938372) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 1153055655092715542) (lf 2056427) (lf 2056427))) (node (node (lf 999886538786652302) (lf 900805692213133336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 7822239241346715402292) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 9076437670186895654920) (lf 1892515) (lf 1892515)) (node (lf 3440943) (lf 1153055657374416952) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 6346391615862070296604) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399365) (lf 1130534357481406472) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930605) (lf 1153011673955860492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049483) (lf 89620801191966) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 1134993975837786142) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 828752501791981604) (lf 1744981) (lf 1744981)) (node (lf 7986896947) (lf 8707691946493453205524) (lf 7986896947) (lf 7986896947))) (node (node (lf 47832447049751) (lf 963875879145463872) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 963880277192015912) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 1044949473161969744) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640652382) (lf 8707800041680603316260) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 532509) (lf 10603446296) (lf 532509) (lf 532509)) (node (lf 17248559289) (lf 7822284278442500816950) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 9076473698983914684424) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 9076861041537218084932) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 107212987154456) (lf 1543577607) (lf 1543577607)) (node (lf 11142328842320922066958) (lf 954848888546983964) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 936833944040112140) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 9003074034455920082956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911367) (lf 1008913529518686238) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 7822239229252087496734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1130504672680280102) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 7674584207470803320854) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870385950048390) (lf 13690830883) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 8264925065921484406828) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1071986464089030764) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1153022670817132582) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 138546786926616) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 138551351017536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 7305739390291907379208) (lf 7047274567) (lf 7047274567)) (node (lf 3211601) (lf 9076843033735778336848) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 116553870237720) (lf 11208417415) (lf 11208417415)) (node (lf 16174817455) (lf 7896026204447548293148) (lf 16174817455) (lf 16174817455)) (node (lf 130306155323533) (lf 1044920335231418382) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436235950) (lf 7674584203072756809742) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 663561) (lf 131952334995496) (lf 663561) (lf 663561)) (node (lf 105015642742935) (lf 138549069316126) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650839) (lf 1044936279022436408) (lf 16577650839) (lf 16577650839)) (node (lf 135805928259798) (lf 8560181045397803286550) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 16913031292) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 8855446056262632734764) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 6124949611188743929864) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 8707755016679445807160) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981531652258) (lf 954862082686615576) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 131956428636256) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 8560181037701221892104) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 1153056760509939822) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 12214255640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 9298240000213807661152) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161865) (lf 8560226073697495678984) (lf 7584161865) (lf 7584161865))) (node (node (lf 2751537159) (lf 123158389325848) (lf 2751537159) (lf 2751537159)) (node (lf 16107700398) (lf 7822284264148849655836) (lf 16107700398) (lf 16107700398)) (node (lf 8707854109071898132676) (lf 1130534357884059662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 1153011674090078222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 918841537910636588) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 900814488306286632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150857) (lf 1130537659237564472) (lf 14430150857) (lf 14430150857)) (node (lf 1112522164304265398) (lf 8781587010278994346006) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 1135023667417153620) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 8855256906177794457646) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 8559919828922833928200) (lf 17248821457) (lf 17248821457)) (node (lf 3326245) (lf 8781587028970692018232) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 14362001432) (lf 1417261) (lf 1417261)) (node (lf 12101532526851584983048) (lf 882790748243132424) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040960235) (lf 1153056753664835592) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 1130494776001740822) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 9076861011850404134926) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136348821) (lf 1135006073083625524) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 12214255656) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 936857584546742342) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 8707610890496253411364) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 253981) (lf 1008892084880637976) (lf 253981) (lf 253981)) (node (lf 12819292335) (lf 8855355988668131672116) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 8707529810309797806088) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 9076689904751377694788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 86871887822876) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 140747891343368) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 1153029266142167052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835717) (lf 864777994370547742) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 8855211861385427648542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 1130517866685792292) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056519836713138) (lf 8560172037099036901396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 1135014321366990912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564861) (lf 963882476215304232) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130537660848177232) (lf 6510321693) (lf 6510321693)) (node (lf 141304224686305) (lf 8707908128071660404772) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 794689) (lf 94560953106456) (lf 794689) (lf 794689)) (node (lf 680003) (lf 123157516910646) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 9076734941847163109446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 100066497314840) (lf 4764852231) (lf 4764852231)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947084) (lf 1130534357749841932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 8559955861018387841038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95668115988614) (lf 95668450738216) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107957911) (lf 105563719991326) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 1130531060959739942) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041811574325428) (lf 1153012774138593302) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301653) (lf 1080976073842098252) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 1130538762238869612) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 9003056034351061729318) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 954857684640038936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 116561655005256) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 9002839845076273135624) (lf 7986798663) (lf 7986798663)) (node (lf 3473749) (lf 1153056758496673872) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 12885426200) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 698136016694919176) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 9076734907762302648328) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 4899282953) (lf 138546787147800) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 109961632350236) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1130494775867523092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 7231952417295469838350) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 900815587817930792) (lf 1515577) (lf 1515577)) (node (lf 14363033800) (lf 1130512371275055172) (lf 14363033800) (lf 14363033800)) (node (lf 7852597305) (lf 9076843001849941131286) (lf 7852597305) (lf 7852597305))) (node (node (lf 990895282651873420) (lf 1135039055815114819) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 8265060175009817395246) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1152998479547695112) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 8707908139066776682552) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059404) (lf 1080980466318344216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 936833943771676680) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 6789077436038792790028) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 954870333855924252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 810734797835272222) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430984) (lf 1130534358420930582) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419314385) (lf 1153056754067488782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 954862087519248530) (lf 918839888039215168) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 918839882200645672) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 1062958374113345606) (lf 2056415) (lf 2056415)) (node (lf 139104664527037) (lf 7674674287159932289060) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362330137) (lf 774706000279355416) (lf 4362330137) (lf 4362330137)) (node (lf 1441187619047702584) (lf 8265096207105371308084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 7231799291609604079624) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8781587035567761784900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 774704900767809564) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 1130484879725854732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823949) (lf 8707800028486463782924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891447050372) (lf 10603749406) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 8264925058224903012382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1130533259848810532) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 8560226080294565445652) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488007) (lf 13422362691) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 14362001448) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1130533264412213352) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 1153051257985663012) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1368227) (lf 109955994943512) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 6789149491433807593480) (lf 16443547845) (lf 16443547845)) (node (lf 3408201) (lf 9076843028238220197958) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 109955995164696) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 7527082315773431414812) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082829) (lf 1130494775464869902) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995246) (lf 8559964868217642598414) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5435940877) (lf 112155286634531) (lf 5435940877) (lf 5435940877)) (node (lf 135802505339063) (lf 8265060166213724373022) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134471) (lf 1130534359494672422) (lf 14430134471) (lf 14430134471)) (node (lf 7986896951) (lf 1153022669743390742) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 4094074909) (lf 109962706092076) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 1130538762373087342) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 1153056755678101542) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 11677319192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 131955086458956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375)) (node (lf 3473751) (lf 1153052362060709992) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 13422362648) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 698140414741495816) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 9076842994153359736840) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 109960357789828) (lf 878288799225069596) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308920467) (lf 8855355975473992138780) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 1130517865612050452) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 9076626824669780443150) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 864790088797028392) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 1130531062973005892) (lf 761939) (lf 761939)) (node (lf 206715971502136) (lf 9076870023447705403414) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 86441664369572064459407374) (lf 783712100156669976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 8265096203806836424750) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 8559928836122088685576) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 1153051259327840312) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 1135030259721961496) (lf 15906218155) (lf 15906218155)) (node (lf 15638012103) (lf 1062934733338279944) (lf 15638012103) (lf 15638012103)) (node (lf 62129722712141) (lf 1153003977374351372) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167620109) (lf 1080953531236483100) (lf 5167620109) (lf 5167620109)) (node (lf 103916265447573) (lf 10603528222) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 140754333909014) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 7674584206371291693076) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 30238650343447) (lf 954868685058244672) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417588) (lf 918844280247222312) (lf 12886417588) (lf 12886417588)) (node (lf 1728667) (lf 1130538759688732742) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 7674737337554715590692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 237593) (lf 864777994168942616) (lf 237593) (lf 237593)) (node (lf 12953559225) (lf 7379562420672666271798) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 8707538817509052563464) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 107212852920344) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 900805692213231644) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 882790748511567884) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 9003056020057410568204) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 963857187447791646) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 8264952079822667284510) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295802005) (lf 1130538757407031332) (lf 14295802005) (lf 14295802005)) (node (lf 68727329169461) (lf 9076843000750429503508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819742003734659206) (lf 1008916280780783688) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 1135023662652096552) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 117653515862040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 117660629778496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 9002758780282980319240) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 1153056757825585222) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10134610055) (lf 548888) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 9297969746852769595420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1130512367651176462) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080995317913796782) (lf 6789140487533087719438) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 106505) (lf 116553870016547) (lf 106505) (lf 106505)) (node (lf 100617327796375) (lf 117658348077086) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038103) (lf 1130511270958104632) (lf 14967038103) (lf 14967038103)) (node (lf 7986896983) (lf 9076680872263355498518) (lf 7986896983) (lf 7986896983))) (node (node (lf 237595) (lf 16107724912) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 8265060173910305767468) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 140754334679156) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 1153029269094957112) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 864790088797028376) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 9298167931624653324364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 9076680864566774104072) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 9076897092324469669996) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 1008918473160097816) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 747682759421771784) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566408) (lf 1153051256106614792) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13422895236) (lf 900805692213452828) (lf 13422895236) (lf 13422895236)) (node (lf 64325255864357) (lf 131951865233436) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 1130537656821645332) (lf 7584096337) (lf 7584096337)) (node (lf 17248952559) (lf 8560226076996030562318) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339626131) (lf 954870335466537012) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 954862082686615592) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 1153056754604359702) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 918820090991050776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516127) (lf 105565196386356) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 7231790284410349322248) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 1153056756886061112) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 6641539521041959993372) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 1098963530357309448) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 7305739392490930634764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093899) (lf 774708756708950046) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 6420241643651337650206) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1130504672546062372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 9002839851673342902292) (lf 16577896691) (lf 16577896691))) (node (node (lf 84022336846697872777953286) (lf 963877535526600768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516147) (lf 1080973869248479272) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130531063778312272) (lf 1810525) (lf 1810525)) (node (lf 210014640652350) (lf 8781587017975575740452) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794653) (lf 954849988058529816) (lf 794653) (lf 794653)) (node (lf 1153027620231151800) (lf 7896071254737473241142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1153003977105915912) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 1153051260133146692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 13086556184) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 1008892084880736284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 1130517865075179532) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 9076861010750892507148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 1080971123556745246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 7896026205547059920926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130511269750145062) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 9076536757075279380502) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851398) (lf 13690830915) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 1130534364192292972) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 810742494416699416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 9298113881832055013440) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 7674674271766769500168) (lf 7047274535) (lf 7047274535)) (node (lf 3244369) (lf 1153049061915164752) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 116561319460888) (lf 13355901063) (lf 13355901063)) (node (lf 16174817453) (lf 8264961085922410414108) (lf 16174817453) (lf 16174817453)) (node (lf 130306960629957) (lf 1130531059349127182) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 8560027918612425900046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 131954482479144) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 9298113863140357341214) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1130531062167699512) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 9076689879462610255894) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 963886874261880899) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9298167914032467279916) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 6789032397843495747592) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 8781541992974418231352) (lf 3195173) (lf 3195173))) (node (node (lf 1035923583015338118) (lf 1008905279020367896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 138553498501216) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 1153056760912593012) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 954863182198259736) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 137997836312584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161833) (lf 8707800026287440527368) (lf 7584161833) (lf 7584161833))) (node (node (lf 40134925950981) (lf 131952334995480) (lf 40134925950981) (lf 40134925950981)) (node (lf 16107700396) (lf 8265006121918684200988) (lf 16107700396) (lf 16107700396)) (node (lf 8117504253868195217548) (lf 140747891392526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 6789149494732342476814) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 918828887084204072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255881) (lf 1130538758749208632) (lf 15101255881) (lf 15101255881)) (node (lf 7986913385) (lf 9076734915458884042774) (lf 7986913385) (lf 7986913385))) (node (node (lf 846763051944411276) (lf 1135024762163740739) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 105564793733166) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 8707493781512778776584) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 9002947957855609290808) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 15033171992) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532530700077006856) (lf 1130511267736879112) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726091) (lf 6051171644292049518604) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 9298239962830412316700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353737) (lf 1130504671606538262) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 1153051256509267982) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117110136283269) (lf 963877534855512118) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 963870381587218472) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1130517868967493702) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 9002758795676143108132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4362330141) (lf 1080949679992307736) (lf 4362330141) (lf 4362330141)) (node (lf 12819292319) (lf 9298077846437966217268) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 9002677715489687502856) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 1153030369411907652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 8264852999531353325596) (lf 15906218125) (lf 15906218125)) (node (lf 15638077641) (lf 140754333794312) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639757) (lf 8560181039900245147660) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552966797) (lf 878307491057238046) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 9297933719155262193694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 1044925283906158628) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 7674737328758622568468) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 918844280247222307) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 1008918473160097832) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1130538760359821392) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686273) (lf 9003056033251550101540) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 303139) (lf 98959536488472) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 131953610063926) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 1153035867104346182) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 105564055535640) (lf 2617434119) (lf 2617434119)) (node (lf 12819226791) (lf 8855211860285916020764) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 1130537656284774412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 6051207674188580175886) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 100066497314856) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 8265006123018195828766) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617996332616565440534) (lf 1062940781927301158) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 1135019264605519939) (lf 1677910025) (lf 1677910025)) (node (lf 4362575917) (lf 8855301941074556616748) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 140753327317100) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1153049059096592422) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1008900880973791256) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 131954818023496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 9076626821371245559816) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 8781713156148537688168) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 954868679756480536) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 1130481580922486792) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 1153035862943596552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 40134926082057) (lf 138551552344088) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308936883) (lf 112160655638556) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1130504671472320532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 7305739393590442262542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46730922074131) (lf 819750800632234030) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772813353) (lf 11677319208) (lf 31339772813353) (lf 31339772813353)) (node (lf 15034138824) (lf 936856485035114564) (lf 15034138824) (lf 15034138824)) (node (lf 206716105818216) (lf 1153049058022850582) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 8117414155484147122316) (lf 711654505045000216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 6051171642093026263048) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9003056044246666379320) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856010252) (lf 1135023662652096536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 1130517864806744072) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 8559964867118130970636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 963856087936163868) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 819741997224230942) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080987069898653896) (lf 1130537656955863062) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952553) (lf 8707538824106122330132) (lf 17248952553) (lf 17248952553))) (node (node (lf 954862087049461892) (lf 12886237248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 12885426216) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 1130533262130511942) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131228) (lf 8560118002699601379364) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509813785) (lf 783713199668314136) (lf 6509813785) (lf 6509813785)) (node (lf 12953575609) (lf 9298113875234985246772) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 7305586267904576503816) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 9076734940747651481668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 783712100156768284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1130494775330652172) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 9002947933666353479692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828892453707914) (lf 13087522846) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1071946881670430756) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 8707800032884510294036) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 15033172008) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1130534363923857512) (lf 6241755165) (lf 6241755165)) (node (lf 141304157569216) (lf 1153056755543883812) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1400995) (lf 112155286634520) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7674593206973476683784) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 1153049061244076102) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 109964249595928) (lf 10134560903) (lf 10134560903)) (node (lf 16040452239) (lf 7822230220953321111580) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 828747553117241358) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 9076473702282449567758) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122889) (lf 112163272884264) (lf 122889) (lf 122889)) (node (lf 101717107859607) (lf 8855355976573503766558) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 1130537658029604902) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 7305793441184017317910) (lf 974935) (lf 974935))) (node (node (lf 3825410069) (lf 15033172035) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 9298059827641410191404) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 140754334629998) (lf 6376054815) (lf 6376054815)) (node (lf 3195157) (lf 7305793459875714990136) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 954858784151683096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 9298113888429124780108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863)) (node (lf 3490135) (lf 1153055660595642472) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1135017065582231576) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1130485978969063432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1153049057083326472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109960357789828) (lf 89620666974236) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 9298077833243826683932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1044920335634071572) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 1153022669206519822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 864790088998453300) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772715033) (lf 900818886352863272) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 1062957274601717828) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 1153052356557783062) (lf 2072827) (lf 2072827))) (node (node (lf 105014031999119) (lf 819740897712504856) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 9298167915131978907694) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 8707502788712033533960) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 9076870042139403075640) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1135039055815114776) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512009) (lf 1130533257969762312) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478765) (lf 6125057699778824273932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5167751181) (lf 1080971123422527516) (lf 5167751181) (lf 5167751181)) (node (lf 134702859493557) (lf 1008893184392364062) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 747687708499165220) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 7231952420594004721684) (lf 1990771) (lf 1990771))) (node (node (lf 47830836387863) (lf 954868679756505152) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 13422362664) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 140750777180230) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 8560181053094384680996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362313753) (lf 900806791724777496) (lf 4362313753) (lf 4362313753)) (node (lf 141300197728441) (lf 7527136373262611120182) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 8781325793804024987656) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 9076843027138708570180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 89620801110040) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 918820090991149084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 1130511268005314572) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 9076842996352382992396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3154370575) (lf 963877533244899358) (lf 3154370575) (lf 3154370575)) (node (lf 65425170161703) (lf 9297969747952281223198) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443416725) (lf 140754334023716) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 9076861015148939018260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191810515078) (lf 1135017065582231619) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 1135030259721961512) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 140753058881640) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 8707691956389057855526) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414891845003001860) (lf 123151745089560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 123158187999296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1153012773199069192) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 8707908152260916215888) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 1597464) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 7084369465202851627036) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 936833944174329870) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 7231862345302922264590) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435924489) (lf 116561319460904) (lf 5435924489) (lf 5435924489)) (node (lf 135801968418983) (lf 123155906297886) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650887) (lf 1130512370469748792) (lf 16577650887) (lf 16577650887)) (node (lf 7986896951) (lf 1153029266813255702) (lf 7986896951) (lf 7986896951))) (node (node (lf 253979) (lf 16912769148) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 140754334695542) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 7674737348549831868472) (lf 3440927) (lf 3440927))) (node (node (lf 127005875298439) (lf 900818886352863256) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 123159530176596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 1153055660864077932) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1080976068271767576) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 9076870015751124008968) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 900827138327379996) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 1130538756333289492) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194321) (lf 9076734911060837531662) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525670547) (lf 963869282075697204) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638497305) (lf 1135006070465789992) (lf 31339638497305) (lf 31339638497305)) (node (lf 12765570287955020955674) (lf 1130538759554515012) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037532) (lf 6789149506826970382372) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 999903581552459918) (lf 10469212184) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 7822284277342989189172) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 7305577260705321746440) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 7674737355146901635140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 6715326497336932417564) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 1130537656016338952) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 7674674273965792755724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 783715955963707422) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 7527046288075924013086) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879364) (lf 882795697320525860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 1153022669609173012) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517438318590189256710) (lf 1008911880586788928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516139) (lf 1135017065582231592) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1062963871671484496) (lf 6510321749) (lf 6510321749)) (node (lf 210014640521278) (lf 9002947946860493013028) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 532505) (lf 1008893184392282136) (lf 532505) (lf 532505)) (node (lf 565315) (lf 9298059833138968330294) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 8560226107782356140102) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 94568939094040) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 1080949679992406044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 1130531059214909452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 1153051256375050252) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86871016292486) (lf 1134993975838007326) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 8264961087021922041886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 1153011674626949142) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551422750854) (lf 13691805772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1099008061853302892) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 8560226090190170095654) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682631049378) (lf 819749693805658136) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 9298239982621621616704) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 8560117987306438590472) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 9003074071839315427408) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 117658683621400) (lf 13356032135) (lf 13356032135)) (node (lf 12886327468) (lf 7379562406379015110684) (lf 12886327468) (lf 12886327468)) (node (lf 121509793800333) (lf 1062934733740933134) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 8707601871202370748430) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 138551552344104) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 8855446048566051340318) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130533261190987832) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928128694) (lf 1153030366324899862) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 963886881576763476) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 7231754255613330292744) (lf 17248821471) (lf 17248821471)) (node (lf 3227941) (lf 1153030368606601272) (lf 3227941) (lf 3227941))) (node (node (lf 1035927981061849222) (lf 1135006070465789976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 9298167936022699835476) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 8781541966586139164680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467))))) (node (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 1008906378532012056) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 698134917183275016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129453998121) (lf 8781587002582412951560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2751668233) (lf 131948912074776) (lf 2751668233) (lf 2751668233)) (node (lf 3691421747) (lf 8855301932278463594524) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 140754333843470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171728) (lf 8560036925811680657422) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 954857684640038952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 140754334187576) (lf 15101239497) (lf 15101239497)) (node (lf 7986913337) (lf 1153035863883120662) (lf 7986913337) (lf 7986913337))) (node (node (lf 990878240020267148) (lf 1135024766928781398) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 109962840309806) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 9002641686692668473352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 9076734934150581715000) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 16107044888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 891797947497889800) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 6789041407241773760524) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 774706000279437342) (lf 101716973740197) (lf 101716973740197)) (node (lf 131955422757064) (lf 1130517865746268182) (lf 131955422757064) (lf 131955422757064)) (node (lf 17248952557) (lf 1153052356020912142) (lf 17248952557) (lf 17248952557))) (node (node (lf 810733704834072708) (lf 1135014320695902262) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825541145) (lf 1080963973643681832) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1044943975603830854) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1153012775078117412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509813789) (lf 1134992876326060056) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 123157382692916) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1153002877594271752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473719) (lf 8560226106682844512324) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8855148809891132719132) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 698136016963354636) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639725) (lf 8707754992490189996044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 918841536971112478) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 6715398556030482104350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 1130531060825522212) (lf 14295916741) (lf 14295916741)) (node (lf 8389566579) (lf 8560181044298291658772) (lf 8389566579) (lf 8389566579))) (node (node (lf 118208171532435) (lf 918844280247222339) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 1080976068271767592) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 140754334384208) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 1153049058962374692) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 100059182333976) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 9002749773083725561864) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 8707908146763358076998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 105557613084696) (lf 4764917767) (lf 4764917767)) (node (lf 11745419407) (lf 8264925057125391384604) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 140754333827084) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739465) (lf 109962102112296) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 109961766567966) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672278) (lf 1130533259983028262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974963) (lf 8781478923887937257494) (lf 974963) (lf 974963))) (node (node (lf 3825410071) (lf 14227767363) (lf 3825410071) (lf 3825410071)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 140754334613612) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 9076861025044543668262) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 819750793317302296) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 138551887888456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1153022668803866632) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 9076861061328427384936) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 1008911876090232856) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 698139315229851656) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 8707908112678497615880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79791760605869319544422404) (lf 734173611149213724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1130511268542185492) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 7674674275065304383502) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004497941) (lf 11678277678) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 1008901980485435432) (lf 31339772813337) (lf 31339772813337)) (node (lf 15034122440) (lf 1130517868833275972) (lf 15034122440) (lf 15034122440)) (node (lf 206716105818168) (lf 9076861016248450646038) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1302559) (lf 85764591550488) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 6124958618387998687240) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 1153049060304551992) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 11611234469) (lf 1008923970718318616) (lf 11611234469) (lf 11611234469)) (node (lf 14027399367) (lf 1044920334828765192) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 8707538819708075819020) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 1008895937198424092) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573461) (lf 864777994169024542) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1130538756467507222) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 9076473705580984451092) (lf 16175145169) (lf 16175145169))) (node (node (lf 954862087519248516) (lf 12885450816) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416630964) (lf 954868679756480552) (lf 12416630964) (lf 12416630964)) (node (lf 1728715) (lf 1130534361642156102) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131196) (lf 9002839860469435924516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 532511) (lf 810734797835190296) (lf 532511) (lf 532511)) (node (lf 141300197744825) (lf 9298167918430513791028) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 7674521149379438624776) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 1153035866970128452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 810733698323644444) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 828747552983023628) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 9076734909961325903884) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 954849988058832926) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 1130534359360454692) (lf 14832803989) (lf 14832803989)) (node (lf 8389566517) (lf 9002947938064399990804) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782210711) (lf 963880277192015939) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 16107044904) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 1099005862830047336) (lf 8389369885) (lf 8389369885)) (node (lf 141304157438144) (lf 7305739406784581795878) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1466531) (lf 327704) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 9298077853035035983936) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 9076861042636729712710) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208302727) (lf 112161125400600) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 8264952078723155656732) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1130504671069667342) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1153003977508569102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435940873) (lf 1335336) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 9298077834343338311710) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 1130538757541249062) (lf 14967038151) (lf 14967038151)) (node (lf 974903) (lf 7674728322658879438870) (lf 974903) (lf 974903))) (node (node (lf 31337759285257) (lf 15033983072) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 778271) (lf 1130538762775740532) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 7674728341350577111096) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 1008901980485435416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8265105227498765598796) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8707745983091911983112) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 1153056760107286632) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 13690830872) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 738675560167014408) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 9003074032256896827400) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 109960357789828) (lf 783715955829489692) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1130531059751780372) (lf 7583965261) (lf 7583965261)) (node (lf 16175194345) (lf 8707745986390446866446) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 900827139937992756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655849) (lf 918833285130780712) (lf 3825655849) (lf 3825655849)) (node (lf 778323) (lf 1130533261996294212) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 9076897045045469675542) (lf 2056435) (lf 2056435))) (node (node (lf 855771350710796430) (lf 864776894657298456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 7084369478396991160372) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 9002650693891923230728) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1153052358839484472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 711654505716105244) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1071941932593037320) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 7674584201973245181964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 1080950779504033822) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 1130494776941264932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 7674674278363839266836) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 954870336271843392) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 954873077803057192) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 140754334302278) (lf 1663131) (lf 1663131)) (node (lf 7986864191) (lf 8560226089090658467876) (lf 7986864191) (lf 7986864191))) (node (node (lf 6509797401) (lf 918821190502694936) (lf 6509797401) (lf 6509797401)) (node (lf 17248559293) (lf 105565330604086) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 9002686722688942260232) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 1153049061109858372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 86865915133976) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 10469310492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1153049057351761932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 1008895937332641822) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 828753601303609382) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1153055654958497812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851410) (lf 1135017070347386952) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 95669054717996) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 140754334580840) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 9002839861568947552294) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 131948911853592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 131954281152576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 7231952413996934955016) (lf 7986815079) (lf 7986815079)) (node (lf 3178833) (lf 9003056057440805912656) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 116559171977240) (lf 13355835527) (lf 13355835527)) (node (lf 16174669997) (lf 7527091322972686172188) (lf 16174669997) (lf 16174669997)) (node (lf 114912724033677) (lf 1130517865209397262) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268718) (lf 7305649321597894688782) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 663565) (lf 117653516083240) (lf 663565) (lf 663565)) (node (lf 135801968418967) (lf 131951999451166) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430036119) (lf 1130517868027969592) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286299) (lf 16912449603) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 8560181064089500958776) (lf 3490079) (lf 3490079))) (node (node (lf 819750800901554310) (lf 12080021528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 1153056760375722092) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 1135019264605519896) (lf 15772016811) (lf 15772016811)) (node (lf 12101532530700077023300) (lf 828747552714588168) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449976939) (lf 1153052355618258952) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 918820090991370268) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 8855392004271011168284) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 140747891441684) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 8707908115977032499214) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626117) (lf 963877534721294388) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 900819985864507432) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 140750642962500) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 7674593222366639472676) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8191210140077751713934) (lf 954848888546885656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 7674512142180183867400) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 8560181070686570725444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 7084261378811794538524) (lf 15906218149) (lf 15906218149)) (node (lf 15638012101) (lf 1107970729612066824) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630630988) (lf 8707691942095406694412) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95118293049477) (lf 810734798842003486) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 1130512369127571492) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 7305793440084505690132) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 1008913531800387648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 13690830888) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130533262801600592) (lf 6510321741) (lf 6510321741)) (node (lf 210014103650366) (lf 9076734923155465437220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 794649) (lf 1080950779503951896) (lf 794649) (lf 794649)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 6789140484234552836104) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 8707800060372300988486) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 95668450738200) (lf 1543626759) (lf 1543626759)) (node (lf 11745452199) (lf 1134992876326158364) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 1062934733606715404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368015970476) (lf 1153052355886694412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95667109314694) (lf 1135014319085289502) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 8855256897381701435422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 7674593214670058078230) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910037) (lf 954875276826345507) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 8855247897879028072492) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 8707800042780114944038) (lf 3482023) (lf 3482023))) (node (node (lf 1026915284114751620) (lf 864785690750451736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 112163608428616) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 8707691939896383438856) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 9076861048134287851600) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7305658333200028598407) (lf 117653516083224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107552940) (lf 7527136358968959959068) (lf 16107552940) (lf 16107552940)) (node (lf 130305886822541) (lf 1130533258372415502) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 8781388847497343172622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9298167906335885885470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1071957876786708536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 8560226081394077073430) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 1135023665269669972) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 7305541231908302716936) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 8560226100085774745656) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707295297670) (lf 864791188308672536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 9298239993616737894484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 9076689871766028861448) (lf 1908841) (lf 1908841)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p30239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45765138497142d456e402915990621efc8845157899a14e28a8d15122ab06cc0df8a98a2a7188c3395151933a06ec512514f813e031a8a6c6bb0db5452e2e586da833b0d241a185730339230617582e506c107fe1d283a703fd21964608865035e2152460c1a9037a23028a4c3a305fd451e07f81549f033dfc7c1867f1f0145161df860b2287201441887bf07e54506899913f838644f60df8a0aa27706fc89cc1b11371446e88d8a24a26f126c24b8be8a23706a457a4791a2361e427adc5d90bb63d6a0e9c1c5006a08940e9513581fe04b2899cbd5226306f4512512f813e037a896c09f01b544ae04f80ca8e031c543a746fd8dfa1654380511d93ca06a4560511b9072211a819c179206614e257ec1790a3e446a08ec11d223928c657e8a31036226fa57ec1a9037e2bf2894c5f903fd431686281b3134a068c4df512783522b8a892c6672247125c80549a3a186268a890c2db10921e9641587a49347447c4d181a31379447e0d481b3148944762ae818895cb2b9488e81c3036226ca88ecae5137a06bc5074ae5835206fc0de8ae4a237037c0ce418b82ee062a88cc39f0ce52a165428a3f838606fc0dd8996931b28fc0de81af0372263251fca3f132e068c4d94a3f835206cc51f511782fa05dc0645115813e0372889c1cd0432009a888c5e90ce1443e16881eca21b093c33a510b8032169a884c5e72209441e13485f50ce944161df83f29c9f03e472751038be619c2880c3bf00d20fd287fc26d01c543f614483609c9303e40798e48a1f703c46c950f9809e04a287bc1cb0bea169a87ac6770ec943ce08384ed096d43c61a48538908719dc40247d7a1ae1f5a3eec843108a1f72877c6cd0dda35ba876c017003a0372875cd430e0a3512874c41d082230a2873c6cd1935439625e90e390761f8641587e0a1c30f14220804507d51afe2d387170d7e14e286fc3bf038e1e143df81ed0de20fd286ec5e90c2520a61c783aa8ebb1d7441450db877a0f521f8c3bf07e143663bc90d790621efa86ac5270a6e1212869c2d1163d43460e281d2a19f01b40494c899912304c0af8c0e991305ac0b28c88a1932664504468f8d1e171439390c90cb543361de85af082e0f52865c23306c143263a6827501c5431e14c85b10072075228ac0ff025103460cd83a701c50336066800d01a111961b8863d0e45066e0bc819a88c3118428a8464a017152c31b900aa18b26940d48a46a18706fc0dd81b113192a1654289a30372283a542c1b3037a2a12399c55f0e6504be38a87310e661aec2e285a6825704ac007812e8137072402185cd0572078204cc09b00160262860c06d013142fe02783e68eb300243ac8756a17b18a4228446b814611ac065440780f6101a85dd0050fe5101e1e384fd0bee101a85cc5c107c942de2d881d2a16b072c85a508d878e423285ac2ed03f942ce26a850889af13d420244cb8996135c29c50b1839617bc0fd50af85fa4252856c5bf0c250a461488360a157156424450a985120c02853c04f0259429600e8154a14703fc0ac5091878e4242850c3c503920144013509f855a0af41b0509d90661db240ac8311029426e6418c810a7142662e7805107d11eee3f887baa12f1abc141477b90661dea84ac6bb0dfd424e14b832ca12313dc2178400a11f17b4842508d89ee10bc202508b82020d823c1c4f50dfd1d6e3ad8782815705f4055426584ca097c1b05089814e0372843c3c7080142161e38402a1030f1c84050838c4619c2840c5fb080541fe2fc81fca0fb072c0ff4fff8aae3ffa83dc121023a009a83cc59b0db541de1e38406a0eb0f1c2fd8406a0bb05dc82e5073839617ec0ff50718aa6127c242476f8ede046282dc17720b541be3dc906d902e1dba408c823102141ae2aa8557152941a635d86d88f43154c24247618ec21e82833c7150e65419641987b4a0c717ec0fe50619022208c3db47e5908a1f923fac8370fe9417e3f2884510691fb63fd87ec8fd31d743f4505982ee416282ec56120b70de40c550018ac24002801d0030f6541662b19052a0af1ed44198806a0ab05e40be80dca0a70e1c0c550518d9e0db4390504f8c0a2cd2826c81f0d0d186e2c486fa8c3318642c4861aa09716542cd8670a09316242c58670a05317c437d481f9086211440c475f8ebe207a1b7c36f2051411e39e9037a00a20d21b5c36b206d4116184904386aa09ca820c0c1031540fe0e681cf06c140f63c288310f6540ee2278538a0731c541c286570e691e8e03980dc8ec71d8c3d182daa06f153c3678720a047408c1d54b6d86ce0d945b6503581b20672819c10703351e7641c879ca0630f241e58538a05f12bc260502d895e139a804d0090d1540ae31c822aa053153c31c8722a04f0a24812c21706fa0d82811c8370f5d40863b187e509cd26660de81b91331407e0c5818706fe04b280ec54f0e41406e2df8610a033172c1f546798ef219de418878481c719dc2c9867881c3038400a80e28ffb213c1d587b18ec21ec239dc6670dde1cea3aac7550ffa161a80bc73f04b64056425879b90421e6a809c56f0e7d404612d88190f2f21143cb500f81fe009a806c1790339402e34387232013206c41bc839106d401e03580dc8eef1fec3bb5005908a210a801c8310ff940060bb80c51fff0e0c0c5418982ee06227fec44d0905) (ReplayFast.packedGroup 6 0x17ac90382eb1e7246cc8ecc27d049e07bc3c3878d10661eac3ff87c9238247641fa51dd852e0acc15a8eb31e7a12ec07e81188bc7178c02d8057243e3c7a8e1c0f31c6d466621991fc8bc7178c79991dd23863cfc90d8f1f2332488476c51998bca071c16b81ed0f0a20c43b29198a44317b41e39220a3bb17b41e3803123b948862199180a43f39e4858c267216142962cb8599004d178e02e91c31e7e486c78f921d1db2469c8e18f3f00ba486c78f921d1db2071c2f18cc3198203b40798e791c6e027c910808f02e205ac7958eb3008e469407f90a5243e1f1a852c3bf07ea429426f819501be0564130922385c60d82910c1c70ed2487e3f8878b03d6093c06f50a5877e0fd426f90a501b948761df82d7231e474c8dbd1b70f8d486e858921984ce485e0768e78a38717ac8e192158b7a48128fbc47f07d1470e8e1921688fb11f42378538a3db17048f651c3a42a3c7c02d8f392392470c047817102d605947958eb31db247dc8f251e782e2023a8e1c76923861fc416691e6a42b485490bcf3309af0f1c2f5843309ad48560e585eb00ba07f417782fd1e563b640b492152392023a90ac05d0ed63d6e3d587c91eb6484e79d92118bbe44128f0d20323c2184a907c26104660294110520d8b5217ac90386171e7216cc21f8f30a3c33cc42d991e11e71482e2db8f3ca4130bd417d8360a19720cc3ff85868e57196432e872b2195481e2de85eb240b1a8c30952038bda10ac2e08616a3fb47f430c520189b60aec36f51ff8c2647f63568f40a37346e419851fb857647e60b58eb2a3ef0bc40b28ed8a3eb1dac3d587c9221147062c686b50c26161c34b91c0a3e73cfc34b8f3b0c3e1ba42c351f18d4617b42de8612a3df071c02d910f8bca443a8f6c42b0c2147ae17781fca3d30ef401883d6a3cf1e2c8e9468d8d1a420a8e3c3c5238d473635d91cca3cb13e485151e38d761c9c36c51e18d3e3d028efc21f06c14776798842b0805476e0e385e505ae07b28ecc4df0df1475e79e91d58d761be28e3c04f238d473636f84b909a247328e9c1c70bce07b28e8c5ef2169473e25c84d3239b0f5c79851cb89f21bf28e4c029006200b47598f3109a60f142e091c7887e0faa8e1c5eb0bce071c1df87670ed61da48e188330f561fc434b87ff0f921e2c79d91c70c3e1ad42c351c7877e071c2f381ed07ea0b3426f86fea387179c0e383bf0ece1dac3b488330f561fc43ff87c90f160fd40f584df049e470a8e2c7c7236e07aa8e1c6ff0b361ad433a85872383187c79d4f5b84d242c20a1c14308123d6c04c8dc09eb703b420a8e7900ee3cca0a1c1431eb6370487fc44101313d6e79c805501da39e403a807700e63c7c7ad8f33041645e441888050c1619f433f90ff1e7545e61df81c71db21e143df9179232e0fd41668f3f237f137c37e51bd8016006c8ddc5cb09a20faa8c6c4d30251050e79c80551e62050c6e08031083603b473c807500ee01cc78f8f5b1e663b64105902902ca46328d9c24104620d8281ed0650f81050e798805519863304038806d00de01ac7998f5b1db23c7c73c840d038e050c001803b006e3acc71b8191207a3cac8b98f3d0e0a3cfc7a083b906660cc415982a9059a0bac1b0823104fa093c0f791aba3561e328b9c00b002e456e26a82bb025940f60e38167059e082409d917303d9050e79880711e6610340358e7900de3c7c0368ed91eb60ef479c805522b6082479591b31c6e064481e8f3f05ae1c148c784e11e7a3d043e283b9102e0ccc3b982bb028603f4759503d80e23ccc0378f5b00da10340358f1f1986330481e91b987723d0281ec1c7077a0154005801506660cc4166828905d6065c4c6837f06c208c4065827d08a6093c1ea903d03dd46de3f8878aa36b14a424151b3877a116c1ea87b310621efc882515b881a456c814c1c7081a0ef4305867d0cfe3cec81487870f1a20cc3d587ff0f6a1f241ea83f5231e18cc26f8f3f0b0e17c435a86f8a053071c0f6919703d60b3479f824f0be240a42cd8672a3630914065845308fe3cc401883d4a35f002c00a85ab1e7216bc1228f3108fe032a8d6c76b23571eac3e4910489e713cc2768538a353435c40251a7805a3acc07f80311e620f148ca8029198633040768e79013e009c0e781cd234a0d840ca826b225946961208183229d468e0e385db0b0d4686393865b0b361b62840c07d2101467e1de8067081a13848c8d18f232204fa8cec5cb09a2438280cc3c52031466e02c813f0006023a8ccc165011d465e16b9182a32b00bc0158e36a3270efc1fa813d232345c43e2518f8bc613841fa518d9012462e04791898fe21da2183c5f700e21012182c305069a0c1a8c3c03f225546162df8616a18f07148635183838e45e28c0c4f7080945fe007800b02a545f60058154a2f7071c10381eb21ea023a8bcc5db00ca07b28bbc3c707fd45d60e380fd02c60b3c0f6813f22e71e248b8c8170ee545be2248098859701dc20142c785960d14163506380fa418a8b6c4f507fd056e01f8091002a032a0abc15b002e055a8b5c1c90092076a371c327064627ca36ec6e30b1a1b72331c01d0176407a32fc6630b16197a8b4c4470b09459e2aa84a50e8616128b2c49f0aa612328b1c54b016a119431e822b22c320f43cac8210f292f6e36786d117b5457e0c380ff203d)) (q (ReplayFast.packedGroup 6 0x17641df89d309be0fd43df88310eca1f1c3f8878b0f8220cc3da91c309f2469c79f87051e7a3d041dc91c51e3e071c0f682cd23f60cb28e1cdc11e6601741f9807f0bb20efc4e984df07ea1efc41887650f8a205c3b98ed923863cfc3828f3d1e820ee4199833105760b3475981612335470e76c8dc11e6601741f9807f0bb20efc4e984df07ea1f1c3f8878b0f8220cc3da91c31e3e071c0f58165239d4786313920ea39f093c03f85d9077e370402e83f50f7e20c43b287c110661ed40478029000646548c99245031e03548f051c39b823ccc1df81cb05de17e40fe90f5801601d473c92452385437e1c0836093a73ccc1f989d31db243d479f8dc100ba01fc2ec85ff0e0a3d0479e83b9238a3c7c86f88310eca1ecc8d3816b1d660aec07f84d50a16429c22551c585da0cc24e9d0f51e7e3ccc6e084e102ca274a87acf3307e643d48d8c2f10df946b685191f8a2f3071c908825323894566127912ea1eb3ccc1f990f51e3e3b646e081651db245641f98dc100ba01fc2ec83bf1986023c0148031005a46547988eb309a647ac2848f3d0b5a3d041dc858101da39e48bc91a5013e20c43d988052362182c39a867d0e99456603f87690fe21e2c8e7918287e7370402e91ad1e5637040b88f2b24823c7c1f98ed91b8201748d391590f65469e6e0805d077e469c047800b248a46528d6c07f0bb246b21f9cdc100ba01fc2ec83bf246a1e343d587c907e54906795807f238e01fc2ec83bf1b82017492084df07ea1f1440b87730f7e20c43b287c110661ed40e58f2b09f217e476c81692336023c1668029232a49140fe52419e5601fc8e392411e55469e02e91a6a4870bf4921512980f2072c17e9128a42709a490952459b8201fc00a91af2362050a921c07f0e161bfc35d8f3ca48317e48ebc07f0e16475a8f1c5c523c5469e8d3808ea47f01ec200523d89a6142a91dc70b1e79488602d922103963c7a910c05b00b23c7c76c82ed20c5481e3828f3ea4030bc48e551fda39e3cfa8f5c6bb0b9648028e7c2cd0df947262fc91eaa33301fc2ec83bf07ea137c8cc51c78e123cfa8ccc07f0e161c2479e8f3f0d7645d62fc86f8a1c33acc016900382d6023a79bc7270cb1211603d92208993132429c44fd878e01ec27e8404901f01948ba4403878e01c420147a99066203a33ac4d10a15178e2e085e280ff3cdc03f840923f9178e26991c6868321143d4834080ff3cdc8cc8f3722de01fa041d20721c23cc203fcf3700fe020a278c5930c2501fe91d8dc11db2059490d807f1db23ccc78f85e7038e0efc02a84f11e7e13848c782d70f8e1f143f888170f161dcc0f7923d028113c66e080f31c6e472490d807f1db23ccc78f85e70cea0efc02a800b002e330c660900309be13c41fa87c10f8e20cc3f887b50f16470475991a5239e04b415485e306620eb41b0819b04c203822f1c1c7059a178c19481ef049e09f28e0c3bf07ea1f1440b87730f8220cc3b680fd232604fc0d182cd022e0a5c19750038bd637048e48f3324363c7c2f381c70cea0efc0058cc31982400c8d291c10032005419783310dfe0aa41d6859b23660d841308220a383006400a82eb05ca178c1b082610442166c37c50039986330475990030bc6453c895856103120ecc1bf8332a00717ac84a86ff1e7a163430b8613087e1a8c7988f39097616dc8e0900307ad48f61279237831e038290dd2371b8143d617786fc8ceb486c7998dc11e56015487a807900e63c7c73c91c902e2179c10383bf22f6023c12782530ed61da479d87ab0fe21a5c2f487c90f160fd488791d309be3cfc16686750b361bfa87ad1c91e56015476c90f5246e3c7a87ac16921e9473e90391cea47701cc91cd2171b81464627082d3232143d6103808f21ea48d291bc075242d48d616791d2a46701040494437878e17b421b8402a463072c831522f80820242916c1911cf148ae17886ed1e7d48a60af8eb281073cdc041921b1b81489e1e283eaa43f15740c3521b889247f2906c5eb0c2547868968e789eb7185c2c686f88ee320c43b840839e6e020c7ad85ed0b524782905c2cf03d947de1e2804b23ed3d6e7ad80830b5205c479580f302ca05ac71b8ed91d6603fc9038047238e04b479882bb2415481e26984d524163cc28fac4f905e2055a864c2bb09aa1b7a7adc0831eb6486c78f80ed01e639e471b82071e563ccc02e8cc31982483479f92071db247d486491b8a3ff09841b050c9a25e0e8c171826123660d841d98333050a0dfc30690c8a3eb16a48ff4f5b9e6647247ad42b385660aa41b04f5b80ba023c8fa876b1eb63c7a8fac05d23e747d4047510f838e443a8e1c0e71c6d020e04191c2a3b3187c3204083a332020a837d06f07ad178e17282eb2365020e2f1921b1e3e081c7958087010603b473c91d923723ccc79f92071db2179c1df81c71986330416682e305d246cc897824f04c207bc1b087870f1a0ecc41987ab050a1ffc3e486a307ea47cc79c52078bce0efc0e382d709c2463c3e387c50fe2205c3c5877303de0504127818f2259476679992071e7217ac1038f2b198633048ec921f07660eb4897826106c21b0437d51d9813e330c66082cd05ca0bac8d991d907660d8413080dea3b317ac2f383bf038e4762912c0fd027d487e1038f2b06620b3419982890bce0efc0e38cc31982) (ReplayFast.packedGroup 6 0x3cfc7a0919d09aa17e479891990f8220cc3da91e31e7204ec0fe800305f60bd43ff83d48f7301fc8ab8f2b0f0b1c2479f85f909f2490a395c209234d07b60e383bf0f0a1efc0f683f5059a137c0ac46b5889e122230ec2e106c1020e0a0807f0b5216bc04143eb8d4e0932172c3b9066102be0a080af04df102404c40af87d609bc78f8eb300fe3ccc1df861d1db202bc79e87051e7e3d0479e81411d660ee4198833305ca0b2435a90ff1e611ad603f85ad007612ec83791dc815f050403f85d9233a3cc401d80af05ae3cfc35a91c0815f05048ce8f31007603f403f919f1e7e1cac17282eb038e02ba3b6c06b205102be03f8141233a3cc407e919f1e7e00ec2d785d9077e02bc88287c110661ed41ea91cd0ffe171479c40af80fe03f401d85af0bb20efc0a08cc319820a5c88287c110661ed43ab876d07aa002408b8453015e1ee23ffc14119863304229845b0f73370471b476f8be21be2395c07f0bb246fc8e046b5859a46fa30ec1411d660efc03f806d22da3cc42d7803b0c3a3cf438284bb1e7e0f5c17884f90f720cbc0ac8817052e03ec3b7461d9d6605048b68f31007601fc2ec83bf0e560fd43e08833028245b4798807f0b5e0efc3da83d709720f542298cc3198246e417482e31b8238dc7a0845b0c3a1ad479c472b89be48ac8c8461d80fe16bc0a08cc319821ffc3da91a307aa18742298dc11c6e116c79c85c50d4e1caa8c9c0a501bd46460a090f580da43d28c0d2011e7d210e421860a8d6b171439386b50db142562ec9094a2db011422090ce84df05040378f3300fe09bc204840d012e0114798426f82820fac03783f31e7e072c759807f1e6617646618cc10e0a3cf48ce8f3122ae3b6407e84e12326467c16681f7065e0cc41ba82ab073e0d84137922ca2af050403783f31e7e0bb43778a02a287050487ac159001e024283fc0a701bd0fae795807f1e6605041f5840d1e62467491d43eb9e5601fc79985d907d63b6483f8f1f038e08243848f3f235607b416691caa12b0efc8a1507f82820fac76c807f00da3cac3b991c6a053024400680de9b8346cc0ad477383960bf483f43eb9e563acc799814101fa1dcc79f83eb1e3e01bc09d43eb80fe08241f5413b9e6617e409d4773877e464209dc1cb03fa07ec1668267242639e43e28191102e1dcc09d4633a352182a1f5c07f0bb20efc0a0921d234e1c2c79f87870f1a3cf441987ab233a1ed44058f310b5e00ec81483d71e7212e48f18f40828301fc6e083eb04263cac0a0805d24423cca0a0cdc100fe0fac1058f1f0282072c03e85fb243207ea0a0c07f1b820fac1058f1f0396084c79590951b82059403f8f330bb20efc6e084150c66137c1fa87c110661ed487a8dc100fe0fac79985d9077e105431984df07ea1f1440b877304163c7c90b84df0396099c0fb82cd246e050287ac07f1b820fac10590f51e3d425676c82ed00f207dc13392388c6718cc03f8dc107d6082c78f80790396084c79582ed243207da319cdc100fe0fac1058f1f24363b646e081650c65198e0e581fd03f60b8413246339b8201fc1f582131e563ccc1058f1f07e63cfc2708a2287ff158433143f3839647221f5cdc100fe0fcc204841b082a3cc479983c507d6015402d80591e3e3b642fd918087d7370403f83f308363cc41e284151e66102431984d3009e0fac2c485cb1e7a0ffc27a92068c67370403f83f308363cc420a8f33081218cc27b83c5247d18ce6e08eb300fe0fcc20a8f3308123b6407e8161212a137c27a8f3f0c6604fc3b988170f12460c8408f1ea12b01fc6e083f3082a3ccc20d8f310812455c03b91bd1cf23cf42d69094a2af01fc6e083f3082a3ccc204841b1e620f1420050e18bee45b284ac14301ce171c8fb8e368fbf20e43ef50638cfe182a829c267225d3cde03e907493a7040c29c44d989b2455a319c2cd05ae48c478f43f380fe370431984df07e613d479f84f71db21c247958cc319821c147a08f3d13a63c7c8cb82d70f0a1e2441888170eca1dcc0b2919a93a70ee40e5807d0bf6418c0fd82e104ca0ad4199463387e637044e992210c651da60e3825303d518ce31991af1db2274c6e0807f19821da479f87051e823cf487080ff09aa0aec284812d02561b742c0804720a51da631983f3235e3b6403d89d31b8217dc17891ad232918ce1f991af1db201ec6e0807f0ece1dac3b491a110661eac3f88f1f0ffe1ed4405878b038e176c0f682cd21460564759800f005a425479f83c700fe1bac3828f411e7a18cc7988429237518ce03f83bd0b5e0f542c3860b08a6187433e86331e72171479b509580f6428c759807f0bee13f484a84291e7a3cc42d691cf897647161de83d6a35f471479f8dc113a646bc03f87051e7a05940479195005a16542c490c91d6547166e091af07e617dc0b29194a35f01fc3b487f10f16468478f919723fa460a8d0c76b0f56202c3b388330f6a274c1f983c71b8201fc6618cc1039601f42fd840520c607ec21482ef05c209a41328f311e7e3cec1de85af00620f5c2eb860b097219f433f87051e723d0479e85c5048646824e9c9d31e5546561f983c71b8201fc0478031005a46547988eb30852134c85f840508fe46bc0a151c3838e07b24e9c9d307e5469e0e385db2415274e03f87091e7e17dc8eb43f39b823ccc02e83f300fe))) (q (q (ReplayFast.packedGroup 6 0x3cd28dcc0ff214d46be14482c0a35b17e40fd421f843e169a8d5c109004d46a63768a22a34706442708af289b7136c1f651a18b26196279ac0a1044139f682490dc8d1b17a434642b5a18e39c404c84090006112421a84411cf63cd473b8e75056a46a4410806d1cca39f471b91a10f9239cc17d872aa34316bc71b87c923420bec8d14e7d88a611540ad82451cf946a67129039234f1ecc86b8e36a34718148e18e83059a0b928d0c7c30fb61f0483283d1093a12e48cfc5770a11466e22a90cca3331a5c86e519787721a6c141519587720a12099caf302662f028c9c5550e590b8e1718158a32317cc83b4633a20a1a0c319518f8aa6120a81cc03720711dbe35d876ea30316dc8e2517b89a6489a8bcc3430611458e2e083e8a2bf14a42c24f358bb6179c79a515b8bd6185a8abc3790311450e1d08196a0970b3c825511f81460322884c28b02113d6e2f58f5a971b2e3409c8b7ea1ff01bc04a50f38bd64752863c0f1000542fe01f8094a17b15840c350b9a07a0fd285bc06f1e7d42d62b98198a163136c80c509980e2421a848c44f015541161d19044a11b415c8315073a0c616bc01d880720df41948e2506b8bb24412831c5af0c15412e71b9041a36e16d281cc45721993d067a08e36a06b171c1f4502b8d261862814c6ad0c31409e825876ea03f0e9480ec57320193ffe2ab81869e831f2417d81ea9e7f09a479ec5f503f53cee2fd84049e7317b42024f3380b645ea798c17722bd20e60bb901e9063177c8bc482b86e2458a347c6230d1d208e1b8902a82830f140a04821807e0242401c06b012120061df918e8ff701a491a47f9838a42da3f8c1bf223d0f662b0904083af07140eb41d5838a07521e8c3bd07a10f4e1de83d283270ef41ec417582ea064a0f7c1c703dd0fd61df83f483d7071c0f541e9838e07a23f7c3a720690fde1df83f68f9f1fec3fc47ab8ff61f3a3b5c7ab0ed51f1e3f887c68fab20843ea47cd90421f323cfc82b0f3d147641c851c8fa320e43e847db90461f6a004c8310011161e40185868ea720042c3451d8fde1472004c75300113cae2cd865a9e3f05dc90f4ed98be645da759c063242116d603491d285970f1c16541ff839607fa0e9c5b503a539e61e590f29c6f01a48844dc1879242f2399c7150e65330e10790c699830f1485f483380f6424240bc3c521711ee603c90b48f6b01ec846478d82ee3ffa3c2c55320d504260bd81088d871c5c3614221839a08820fdc1cb03f507e60e581f888a30f24228418582ee06120c3c177030d06360bb818c83c707240f141e1839207820eec1c903b9077e0e481de83ef072c0fb43e7878a0f9a1f6c3c507d918b638c862c8e631c54398472f8e2a1cba396c7150e5910161e38404852b073c14a44b7879612da0edc1c903b506660bc8198833f05e40cf419782f2065a39ac7150e691dce1b9901c87d30f141f443e5878a0f92394c0790ee513f62fb84fc880301e48e843d7839a47821eac07521610ed603e9072875f0f1484c43078abe40e215ac06300d239c20a0c47707d104ee013859703f5000e15a8f33000601a478f8141027601b40318e7905eb024400682eb84ce037a15ac141027601b41e3843509ee10020fec06f0396099c0fd413b856a050409d806f1db2019c0fe8f32856b050409d806f000607f62fd8143886a421209dced91e3e01940a08003086a0262086c071010717cc842407f886a0f1c27a83068007050403f8f330106000c2068f31233a3cf4385870523023caa001c2eb1e5601fc001808324023cfc3828f3d02823d041dc8333056a0cc417182e903fa3c7c0e3813b1d6645b4798878d00da3ccc1df8cc3198202443ff8143007e1a6c73c8e371e76484404e87c1106604320fec08305d63cac09d8eb3028201fc3828f3d233a3cc401d8f410f1a01b479983bf198633040e587b905da1f04198832f03ee07f441983af076a0aac2ca85970b12164c3da836107ae0f5410e91430972114c36c84510e5213ca175c083000601fc79985d9064e0c641758f1f2356474a175c78500fd020e0018ed9010648a20a1c14100d6330c660836104c2464a041c14104de05040208f330f1a205c78f80831e560bd479f8f4107720cc4199828905d6050403f8cc3198202443ff86a70285205e0a08041101701bc04847578b8e47da086c03b0f6a1d5c1eb810d00111ffe141902505091efe1d190268f7305040578f3f00de01fc79985d9077e0fd48c784df1db20bb48a1478d828201fc2d685af1e7a46747984003828209bc00140af80de0fca001c0af0282010403f8f330bb2000c78f81c701063cac17a8f3f1e820ee419882cd012201ac73c878d0f8e1fc43c581ef049e094c141869b1e751e3603f85d9077e0fd490884df1e761dbc34d904a85f71eac3c642f580fe1c147a08f3d057607b61dc833282770504020807f00da03fc8ad8f3d0e0a3cfc17891e48107020c03f85d9077e1c2c38482091e7a3cfc7a084d50d76478c79c813b1db2469c3c687ab0f92202c1fa860b09be19fc3b78f3a8277020c0a0807f0bb201b407f84f903da1dbc4188f3b100a418a001c141015e0104799807f00de1ee476c80031e560fcc9198f3f08821c147988f3d09aa0aec197812d059a03ec8cf40038f723b640a0806f039602bc041807f1e660efc38587091e7a) (ReplayFast.packedGroup 6 0x45ee8bd8fe6a3c3166c36f4ff79fbe3fdc34c80e2955b0b3c0c88aac8f1f0d043c7822aa3bb0a5c09546958d2a18528e7c5cf00a2077a8e3c3b90505469e17a91e51c3146968d390da85d7173c1755199823245ee2e19198a28b013490e50758aea4032801c4090c211af635e82949fe316a42e785cd239e3ee2751c04b07cd39de214917a9c4b173c02883ec927f1a4c7fb47c98062023a3bfc59b0b161b7a3b8c26704fd12b602682bf2395123615c81e085d7014491341198232478209ec4ef09d614e208cc77f1fce09ac17a8e19027a102420e841508363f7c7e78fb9009611dc73b83af07ce16a42c485cb1e9212e426987b51fe600bc76a8f0f053e058407e811903a904f617a8e19027a015c751805b1ece0154829413d891a1dfc7f3813d1e9216c417587c91f9e3fc42ea826b05ea38640478767231241943bd88090ff2075430582230cfa1a0c7ef8ff7232a3e4414c92131daa3fcc023893f1c4a160c7dc84ad08a6436a246c2f51c320f543e48fcf05ea38640b288331e1d04f617587c91f9e09ac17a8e190092400c76a813d1d46015c246808f02c203bc7878fdf0f6a08f48e3448d827a1234751413da0063b5402481c905d61f247e783c70efe3f9c13582f51c32027c03b802701f644540c791a520ea023c3b286770ee2451426f8147027a3c3a83ac2f51c32016402d8f0f1ece051c83a51a585ea05ac70c50038f923f3c80190b11d45451603b82f51c32037c83b824f0bf64772858c049078e072403b809f004e04046b18d61222a037c1d391a523fd400e17a80ed1c31123617a8e1900ae01243bf8fe71fe21d9433b90b11ece094c24642eb85ea386401780311e923ee42e7823d05d539de21381408f930bd470c805d1fe21dfc7f385d504d61f24014804b0092011c7dc8f491daa16bc8a2826b05ea386402e8e772312400a73bc77f1fce3fdc33e85af04d61e048e887f91cee3e428eec48d1ecd1f2617a8e190f924792858c77f1fce358c6b0823d03be47742e68e651f211f267f882f51c3201743bf8fe70baa1f24882493f887242c249ec4d319811f269108fdf013e0bd470c805d04d61f243b5922b011e05c40b2816b037a06fc7c88f0f1daa01cc07f8ff70b060ee449e893f004d48ae17a8e19005e00c47a48fb92453173c21c8140a4430bd470c805d1fe21dfc7f3826b0c6616a42d890c71e9118ce2ea86328877170421d8140a43f013c85841418096050290ec5c324370adc0f052138536484a90cc07b211d485e2dd90daa42716e40ea521181e6396a8f0d1e11cb5483e3578618a417113431652078bda18528fbc28906051dfe8f591f682331dfc08c52018b8210fc30b51fd849e3d028fdc2f501f238628fbc2f51c320f5607c8fde85d70bd470c8029005e077c7a4426b85ea38646b18d6104d6002c1758fe723ee396c0248f49040608347b38f910bde0f543318ea3076609048fc80ef1fbd47e63578284a3ef0bac7f382f51c3247ac07a8fdea3d71abc2228618a3c30bd40798e1885d7002c00682f51c32082c1088f671e92012472d82f51c32039c1758ea2a39f473c7f9426ba3c209ac72d509785ea38640b481611f220adc76a42e18bf607ea135c2f51c32358c6b080f51fbe039c751826b1fce082c10982111ece3e447a4807504ce07dc0fd82e105ce16240f081df056208bc1b0426b85ea38646b18d6107aa3d9c10182071e923e442e181e103be08ec11782a706c209ac1d69096a3c30bd470c91e11e92080c7b382111fce0bd470c83d523cb03b475151e185ea38648f58f9123c23d9c10591e4a3d70bd470c821323cb3f9c11e91c0a3c3358c6b091dd848e08f40ef916b0b12162c153866304ca00540fc822105ce0d82123c2b1048d475e22b8b32a3a7436c82b860aa3a300ec14c81d4a39b019416791c2a39717340f051c98b1242128e3c58903bd47062e181dea37f1dec403860aa3771ef43ad81d4848f091c0ed4e818b9e078217ace811cb60bd40748ea2887b011421e8094a32f173c0ef4e819d023d9c0378820a18f08f40ef508d87723fda740c26f1d023b5404c8441086a111c2248fb91f9e3f7c7f3803b1c6e1f04832877b219a40e42298e5b02b6088c11e8f49040a1fe2740c0411d023f3c836c071086a025a79ec77b06220752740c04110163d9c04c84411f7211247f384471fbe0bd475180630bb2102488287c120ca40e472d87c905f60104917806d1e1e1cac7c88e81040a3d2411e82b703b53a0603185d9220a1f2417d81eb1062093c7f891971fed39fe036809099871ac47fb443780e210da17ac06b01220bd47b380991986010c7a4820508923f9a17ac06b05e9330e0358cc31f72011422080949987200c04c8409086a11242238fcf1fce3f7c2ec8cc28eff41b43bf4e778772088c1424e7589aa04b2732c70b1fe5330e0218041007e3d2476a8e5b2072133c3de86830eb63fc47fb8cc304da465c7c84e25881210a42178fb91fbe1a0c831448d8bb6082c0f54487890e148c246427184e23cf2394c027028a036a267d08d2071132626784c8856b0ad403790c70e5241d473b4729a18e0ad403780990812000c048800f008a00fc73a8e251e7e39fc39484491cf51ca62ef90390f66435c88280671cca1ca40ac91bb1d0142be2fc90aea3770bb43848e728c4f0d8411cc2390c4e)) (q (ReplayFast.packedGroup 6 0x46fe2d891be91b3104420b8d089163102c6884883910622c40d088d893eb05bc14c89f4a53f05ec0bb804d056e049a94bc439252d41e683c865aa53b17bc30946798cf207aa0f1c04d03c54a6e613840d18454a6694c841b083a343294ccc2b082e308a94bc4d107c94a5602e83f4a51f171c947529385de1bea948c5c708724a3e23a83e8a14b05ec0be90a49713094c5c451e188a612e414b91e0a51b05ec0bc8154a51705e45734cbd997a01440228c16997b308c0218cbca44b01640b09224a51313d41814c53a512116422a8c52a513316422d8d0ca50f0ae40ee52858c86192c2d352838aba029c04f85390696062a15fd059008e1e7a0a6c147029a009a0f1c2bf03c54a061e283c9090549fe1d28575029e066a93ec5950b121b7a93dc5cb243e489c116c0c1031908a6116833904513e9e7d38e03081e3ef293cc419082e38527d7cfaf1bea10747db52778c4a114293ac6cf1fe949ce1c38730a48f158c923479f8ac61e7a791cdc51e86082c79141e38b9a078a232c53f107e1192915c56d2455427e39e8f910636427a938c6ed20591e7e1c381888e3f0e1c82c84790e65089e36783710c721c7c41d883d0f3e1e5411352578aaa495a937c6a30bc6120a0fcc5f903f149b62a09050a4d708544155269873e09fa933c37b20cd499603a81f6a4c718147f552618d9e1c3a92fc4fd1e760c0291fd23f1075404e1cd90128ec31d8438942a586d2074418f82a4a4bb1994805525b8b92077a92cc7470e62419c2e291e1a3c2197292bc74720cd49562a58722a4a71c3c7c8873c95cf284c0d48ae6a4a301e40fb42a18b92077212ac1e704a9089e0e88227067e0a82927c3790775493629e85788f2708b43c982a4a497085411552498c7a152c3925247870e419a922c54b08c90a8e11582a30f271e7c3c9524386760a8a920c5710b0920be26a850a8ec31d84417523f8fc2130291dc1f1229148e61c891a58ad6469291bc3910e79403e3f684e69037412c3438519201e206a91ac5691e6548b6377870e8fbb12bc37684c10fba1cf2915c39b2349411e2b6839b0dda411c7f85097870a425a39fc6670e7d488614482c4a43b14a424452118b8e489a8fdc36720461c828f9c5470e1e3c3c390519986da46623bac3950ada04e4378817505b61e943ba50978aaa425a8f2c5f503f1469e2ab8188a12f1d0c84b51a58dda1cf28ccc2a30f3e460e41d8720a3031814345517ba0121c7286fd0590ac60914833504d892e4132858c27b0e95427e368870ea13b199c8254e5b8b1a396a3d3c79b0f4d425e3279066907f20fc3e78578a11b151c828506f85761b72826c6372097413439f4cad987a0594656500f8fa2118a7fbc5f722ed3fce2a386cd0e413fc636687729fcf048c0c44fdf8dde3fe27e7c63d15493ee63878f918eba21227b3c55722ad3d2637b873c9e670e5c377873c9e1f1d7441d47ed8fda213276ac5cd03b939d622885389ccb013c81a4e5b8b36196270cc4d50db9358e02681da9ac3170c0ee4cc38aae416a5a7cb7717d602dc54d493f969e18245f2472b8aae062a34ac07b210d0f562e182f58086077a156c0ff008e39d214ac073201d09c62f381ea84d71b7c36c828921bd04660808294822f04648d3826d234e045c03b82f51c32037c04f9210822f0bd470c83d50d2a0bd470c81171e9200bc13582710ef243441118119234e330c15642719f9e04648d382711ece179c17a8e1900b609ac33b81eb049e47ec7fb4695822e3d242d88fe7023216a449f42bd892e4692156c26d04fd045e08c82f51c3241bc08b840901063f3c20a84131fce3f7c2f485c30d29045e83782f51c3204648d382711ece016c13581171f9e17cc0419077055a3b542198fe7085210bc27b8fb91fbe3c3c01882bd0f661ef433b876b23061cac04782cd1f22425c19742bda34e40e48588e5a855b41bc08b8fcf023217cc83b82f51c3209ac27b8f0f02c2273a08bc119022e45ea0cac4bb2301045e17a8e190232469c1388f6700b609ac8468117032a3b5402684ad056e3fcc0f085ad0b9e3ee4018808f0ece41948e286d1138906568468119234e09c47b382f51c32016c13591e4822f423408c91a704e23d9c2f3906f05ea386402d826b1ac635847c8904b1cca3b54016808f1e661d9c3b2824f20ca427433b90d71fe216d41fa82cd09be1c2c7f991990b5e3ee402881e103be0a5c15682bd022e007484f819502b9045e17a8e19005a469c6b18d6101ca42840ca80fb06c2045c11a81811cb546661358119234e09c47b385e71f220bd470c908d00b6399476a802d011e46244048f33049e182c33e80e2a13f0034052909f03c139962568e64a11b0bd470c908d02e23e42846c2f51c32423415b816b1da942368468332a0df0bd470c91a700e63c3c0b291a700e601dc7e782f51c3246647f38415209604641388f6720de0bd470c841504d6016c15b8ed523cb00b48f9506fa3ca0bd470c91a700ee3f3c8cc8fe7082a002c08c82711ece016c13581e10b52173c2e68fb908963fcc0188b15011e1d9c368906ea3cb04648d382711ece01dc7e782f51c3246647f391e5243a00c421c8fb8a43b0bd470c841500b609ac8f951e5a34e01dc7e782f51c3209ac8cc8fe7082a2cd2825c119234e09c47b38f0f04d6412c7c8493f927e4372138c07504e1) (ReplayFast.packedGroup 6 0x349c0b78781a3161e0269cc5e71e81349e2dd91d09a2b0724024802699f316bc86d4427884e4a3a66bc0491ac932e63938cb587721d3263ec04d0bc131a602885e098b31c9c6214c4f82a6020a346d2af181513c63488cd682a7313c29b852702a61a3463485c90bc208fc0248051090a13c463692af18b131b665c8c2f1836082460f4c5982a631a42f08049189e3162634c68d189e31a46368c1f18fa235c6174c6d989e1a346348c6d11ae33e2636cc4f0d1a31a446b8c6c98d332d460b8c1b0402307a346c153189e14dc1a8852706ae05e468a8c690b7a1a8c90686190c261a3421f85950b2617bc6938245090a196469c90a51a920384039827506120cc26a4c35b0a5a0d44293827305060ee49554d3986b60d241a885270016014c82a90c904e6471c3984d278b7a1a3435186130bde186421f835b02ee0d440be817909e209fc86a8273018e002c88a4d158a6e0d2429385c90bc208fc024928700a2121468a8731255a197a68ac6a7232931a663c92af18d230ac0788c0a98d331a40788003042234e2278c6a309e23452662c04f231931e66628d5d185d31a663c821118d1335e2fa826922a532e66ac9206996b32e41068207196932e666b82031971054e0a9925b1a4e002c03a8d49188d349e92d81531a4e111480391a3251608440768c78a51703b46344cf999f2084465c4c6d842631b2623c0ed01e6311a8d1c4390d52468a92dc1531a4e10e422286a9198a468e11f828523460d241a883bb19c3160c9544cc5a4b633841018cc4a4b7082c1088cb4a40f33e41058cd6a34708fc14285c90bc2012429b83490a4e4a1c1dc87310cbe41c495441539a4e10e422286a9189e05ec0bb85270a6605e46178c232346306c1048205183e305c2e485e1047e4a7c9438049001607741428c0f09ba30ec6038329030212ec0a98c89133d468e6938445189e30bc354920718fa305c60f91a3001601d46a491eca34710e4611803d085e309c204817b02f2401c79f83f3181630dc61f8eb30f82419490b8453095214140aa91a31825481e3548c4f0bc208fc024877123db301c0748c0a9abb306c1028c169a4f05e4573808b1ab93446693840f1a2135760bc8ae7189e47ac3048c2e9ab3084c1038ce098fb083c1098c1698db30bc1068cc4989f313c04c48b1916234e230ac6a30bde1852627cc4f1a7a31f46368d5908923572636cc4f1a7a31b2803c17d02f2099c06d4c6d82ee05e495789a3088e112428282b5041e31e40788d38989f31f40be8179189e401c6364c4f98fa05dc0be80e9189e00fc12280c69acb172412581de9abb33141008ce09ab3356410782091969356665c820519ad352623c911691af17bc90a48af915e068c46b442d885a02525c6c253171a2b22458c8b11a4d34f602185e09a57112430c4d158d4616f432e4cc98d4616f49034c7d8a5a149c04c92b3077245a49544c5f82f605f49504c3382f605f42ce859f004d1fc622380988bc308fc92d40838106178469e8d5918be34ac02e8c7d1a2a30cc664803d010610242f08d3d02ee05e42228d490422357404787f10bc234f42c18d649abb30cc66480830bc234f42228d490422317c69585d918fa34542dd803d08120d242938767231241943bd8809238a436c0ea860b0972114c14b86d10cfa357425486dd0b06419a672c07320a9317e04185e1085e34f2619cc5f008630cc005804919c9317e2f08d3d0106317c6acc447186512362e6848c98bf03cc62f817702fa4ae263ec5e11a7a10e4041c5e11a7a020c9458d5918fa01dc0358c331a5610548f64d599ab234542f08d3d257603a462f4d5982f22b9c2f08d3d1ab230cc20d91eda3d635226acc08300e234ac20691ed1a91020e0418c5f20aa03a463e4ce598be41540738c7c8cf3172c94b4083a3da35242f08d3d02f24aec68a8083007e30cc20d8ae6810747b46a485e11a7a4af469580831ab217541e392bb1a2a16bc0bd817702fa42940639197004e0b2c1118ce5039231f4664806104a600f41028678a57b47b46a48179257a2b9a95dc04b25754af62f08d3d082a10346198d15007e4aee23b9116a54f103c88251ed8bc247ac69e45e18bc203c463e519782f605f40e5807d004d23e601f80c88bc3465c66492a718be123c29b852702fa05e495d822323da01dc47c80db1a2a120c127826d04ce00f42dd91171ab2339401f85e11866080c02d86798cf243428f6d197199241540358c3300ea339410191eca3fb09b407051ed9a56179c034905500d630cc209817923fa038247cd2a718be012c1e2848f2576465c664817b02fa05e403b80db004e4294136826704ee356467291ed1a92081434188f8a57714dc0bb852702fa0334063804b09054ae611e80c6a32f4a9c62f848f047a012429b81770a4e05f4067919709054a9e95380f518654abe13392aea54f03ac9538c7ca56f01e417681f6a56b060452b52b382ee06d60bc898c834b069457181a1141506960da81a513714ac62d5820b0c154abe0be817900ea0392956c6a90d4e149c29692ab8b0a4aa60bb817913454a9e035905498eb153c1b9872285c301f41704c5998ea316407380eb1855316660380ef18b131d66058c4701ea31d28c6c17b02ee4632952cc2708224a6c9488c2a96130b3c58452a3a53630ba30ac5bd0c294a862c78591004d)))) (q (q (q (ReplayFast.packedGroup 6 0xdc49244b4f8aba3f9a584c4f9215d2c1e0278e76848f01241234a71878e4382400c06710011fbe1d0901c87b305dc1ec453382f21fba157c2af0a65136e2e584da92430dec92b49078ac649ca479c07d1e7520c638a847508ce43c4833480f83160afc06547698312062c04f907a8eaf15ac7a4472787ca158493d46bd8ae61d242c2468da01e1cf2319d00d15cd18461b38ff28c03195c399447b8e02351a19dc46d08f614e216fc07d085213d479d42dd85be0cec16e41ff83fe066a299c1010d79136e02784da884f01b485143f782f605f468a424b8e4e07ae2c1874a83bb105420d8d0883230a7c0ea4033810600cc3538c42816f01a43194033816e0fdc61780830322002c95280330b2616242e981dd0b5a180461d8b7718b1077605b83f7185e020c0c8800b254a309c0198597189e07740f58c2b200e30dc2f88c3f1782310a0eec0550ba6092a0c8c0b7184e00cc2c483f7185e020c0bd834906ae05f4852819103ba4a6c20690a10096013c23a8cbd180e303c94b8907187507760198191016e309c0ee85d303d6092e3e0910483d700cc2c9858907ee30bc04190650ef620c4308865c832330ac05b8c2707ee30bc20881dd0066064485241dd80d2018c3468c1a832300a405b8c270066164c2c485d307ee30bc627808302ee44143e090650ef6184432e845319f2308c65e804f07be0f842d881d5181e2a2c08a8be2819f419467c40b7806602dc2f98c3706a217dc61f85fb18360d6c1ab807700f6302c1398c130612094c16b8b7e816f348c01985f306a217dc61f85fb06ae304c18480b720aa302a05bcc1b05ae30dc1ad835102f2034c1298273032100ce1fb8c2f1ab230dc12584090066308c94c92a3077a0b2c60587b5182602dc60b81c5007a077421380cf080a13d44908c3e819f017c1fb8c2f0baa313c041817702fa002c03e91731836303c12980fd03d61e1c3bd87590c2202746038479019d109e12583f700664a8c61792990f6a304c20482cb1816356461b8c4f06b60d441ab8c1f084e01f460d827305fe094c5844427983e00cc12583f7254630bc204840509ea1c2461f41dd987600cc61180b7182e00f4125840907ee30bc94c92a30596302c3da8c1300be16bc6ac8c370baa313c0bd817703ba14cc3ab8427024d1d5e1e38297024a07548cb8779183619dc3b4453382f605dc09484278016109a0eecc3b182e308c1a4852706ae14cc60784dd0592064e25d829f163502de125840907ee30bc019929925460b2c6058c230f6a304c02f85af077a313c04181770a4e14cc11f87571876077494f85e119ae303c26e8029180e12ec07e809d160e29644798009016e1ecc0c941dd8eae020c11f85c906920d5c63e82c503b91d5e041823f0b92092c1fb8033254630bc94c87b5182610246ac8c370baa313c1a8835703c6303c3ab840509be13d49438c1f0606203c9188c1a92430fdc617892101051d5e12583f700664a8c61792990f6a304c20482cb1816356461b835b06a20d5c005807d091a306c1398c1f05fe094c1678603170500ce125840907ee30bc0bd817d006616c42d68c17187646f48504033849610241fb8c2f006630ec3ab8c2b0822309c8de908492431c246218cb9183d1d5e04180331876171c23a92968067092c20480830eae301c1e683f7185e0d241ab86c5006632f40278051181e241e164829f0c0605dc0c08a70884f10143828d0c8067092c20480830eae301c1e283f7185e356461b85d5189e4a94908842718561a0c2698c0f006631a4607919718361b140bd834906ae05f460b82c9053e24840ea80270ef2015403b86771a71092e1fb8c2f1ab230dc2ea8c4f010605ec0bb817d19c230ac3418b77169e30ec2d6860b100e1dec1258c23078a171c6728c17200e35940138c331166241c801865ca00f1a0c2ea860b100a19dc00580550c66309c8cb8077183634e63b48c0a99cb31a4041424b87ee30bc62786830baa16b4305880720ca020c69c84cf182e301c672824a969f0fdc6178c370baa30ac3418b77189e2d3c61184cf20c6301c40390650ef6442c8038c16a21705dc0be81e30092303c067803b08a64332803c3f7185e16bc04185c5189e00f486691c523c207525a7c0830b8a0fdc6178c370baa30ac3418b7709a22d3a5bbc3f7185e313c041823f0c2246fc60b4b4f82ee2ddc54d900302ee0fb45a7804b180d400e23f80b1180d3396014804d19c93596014804f03aa0a7c607483188ea20c2670cce1188534e601e8d65181e05dc832877b238a075425c91dc9a4713dc9464ce5832a303a5e0c7050d1e30ea421c84303d520c6611845308f233e401b8c068c230fdc6178c4f0106088c122823f180e305c01a87f887ef020c2de86a307ee17a480180830d460fdc2f486231a46309c8038c1b00d2313c8868d3887ef0fdc2f5921501050fde1fb90071a46339461f8c1b184e14b41a883570a66304c18484ff05ae13845e043f7986e348c61390071836179c03480830d4616f46278c0b04a620c413884090f161f1c1fb86110bd61bb461f500791ae020a691d1f1010506460c88ac6876b0c0c1da4d0d89ea30fa46cc8d91a461034686424b82ee05f412580c69e8301a44184d65832a0a7c8dd4c5998b2196a6aec03d0b764342286c4ff0b0a14326acd0830105352600d910a9a4f) (ReplayFast.packedGroup 6 0x1cea3d3ca2f05b315d40cd900d0262034c16c87a704b128be51281b30e822a8a4dec3a1061649fc1948a2f200226f45be8ba107321e5a4dec36d137a2bfc9818b8a95ff199c1cc879717de1b3c57f4a2fa6124c1c33383990d9e28bc5518aff8ad61bb48194a2f8366448481b8a2e84bb446c13a837717f20eec1d0839d04ba2bfc5ca910d0cce404a12ec37707760e741d0838b04ea0972809c0d52026405412c49bd961e44945a2425da6264c5c4d193110cce079c800825d062a26f450d856f2099097612e91e51eb14b963cd884b25c9446e987911a93f72b4c0d489faa62f27540d48ab4a62b28cc0d48afea6272b2c0d489eea6232b740d48a06a61f4c341bc9255261e4c445fd8b7506160dc45e18ba718b24a845fa531186522e9a987cbf916ea2fec1138b4ca61b2a640d98a24a61727540d98a5aa61327ec0d98a6ea60f299c0d989eea60b29ec0d98a06a0a715d482953038c0a30fa980c2051c052eae3668baa9dab49a41dd472f9daa0a8439752ff848a0a0297ec04b22551afe2fb86bea0671c3c7c88738980714a48194bf3888e48ca5f8cc0b05012de6006801d02592dce3cf82bf025918063008bf316f618ec60146018c0218dc5b9460197e22de21c2c3850c014bee1c28360a5f3172c36f52f78b92196297ac01f0032036a979c01d002e037a5fec6d117f944861b58a328d8710c404944b5896a1b0a3a0c3970e821bdc09b9120a5e316642cf8670a5df007400780c8a5db007406451998da6151c08991988e8315ac3a052eb971e199c5fc52e9826e41e2973c28f06054b965ca8bc90e76300a971c62f24cd4b862f685a6a5bf0e641cb8b80a5bb09b41405079872e1bdc89087569f2f171483c425d8cce3e5a12cc25d067a096296dd03723494b661068e7a9d03162436d405180a23a0296bc5bf0db54b5600780170121472e02491caa5a70e0492d83ba978f1bbc5e340e79c7a376c0738e8ea37f4b2c8df80caa5a316c40ea422b86ca08aa967d11500ee01ac22552cd801604a294bc381252e1cd2965c0150016032a964c6fd1f354b1e1c086d70ab61cd2962c03f21fd4b061d392c0a587011424352c1a41a03640368196a57f10245f152bd84f21d2a6eac2091ba92fc631e8bf089cf144c27351bba376289295dc21d0176424295cc14b24754ac62e2865a8dff17e437f52af8b92196a3a0c6f70e81477e38c91de8b7b16f430985930cb54ab60a58145004d0a3638b828ca557002c06f52a9801a024292dd25b120d4a9e410803f002a031a517d1a5145d4a963638754845b15841bf822ca5471aec30d86d89e931fb427143ff98b20dfc0bb856107b20ffc7a4866ea01f15ac37b8757095e04dc80752a18dde192a94fc2c10b9a0b1294dc07b02b132e61448cb88e4b152c31b8724a5330c54734529785861724801528f86e23fca946c0b50c7a08a2945c55f0c9a1cd2943c45517c54a0e1cc866704b5309e1d0900c96ef0dc45bb9161184d49ee2fb86fa9b9f17e437d4dbd9b9636f41078dcea4e703d46c8526f8a2e1f7c260525b85761e7a40dc4970732199c40d50958ac61e7c15d8734966348b45c04a0fa12a2cc41938a0e8e770e4c39d52578b2e1674338525587420eea40cc5eb10321bea924c5250cdd2f1e3768bc69bef10346fb521d85120bfa231c49708c5485e0cd8073201948561be811f017e0612906c091104201040c2520ba00a1d5a903c6d9058546568ca8dd4a3e736346c8820f1b2547c66838d57041e33528f0c5eb0df544be035912ea3bb12dc29c51738732469240cc58d0c251e5e3338637092e412c80586870aca0ce440c900d0f2e45ca145c28b06c147460368158a38f1e9416e51bf801e05628ddc0871699468e2b585b8a32f04c40cd4cbd8aba32f28cacdc9040a38528c6c28b01fe0b028c5c28b058544368868bc8a2e7034c12d5153869e0932399c64d0e6544365aa81e71729442e301868aa1e3147c90e50e180d6025286fc4151efd402606c90088c971b348f9422d823e08b22e8c64b0ba1431e896800b225542be806809f1a4507ee03c81faa1431b641625061a0c2190284ec11b023e009a84ac323064a275283dc4bb20e5414e0a6819aa067113c691500981ae009a803c19b20660562801c2c3058a01340ef4b738c722dca7f3c28b004d2d3e2b0837f169e0f640c4853307fe3d2608d80269e7706246ac818a843f40fc10f83609cef01248e04d658092453a6acc047019534e60c58189008e44aa146c28d06c1348e0cd900d00e6037a68ac0910895343602583ec9a1300740ac4ce588f212a21edc3db09050886052822099c30a9c1b04cbd824606323b4c55d0ed1309e31e8c268437086c9054cb9874a0d8263ec049218d31661bf8b4e987f18dc24b9009187514be2978482987718dc92a45d187ba1742365c6cb219530de12682170505309e05a822a8cdf0dfc0c4466d8cda19bc2d34c238d5e49ba60dc39921390af624c82bc982f102c84a48318abe20c205bc411016d304e3538cb891b3176c958473f82ee4a0a267c417099d0ffe00683fe8e4f172c39345b987321cfa0c8c5b9032122c646c88b0981f01749534227863e089a0eec1dd2535302e1c290de85c704141714757872e1d5a603c07520a52f8e01e921684e301a41384bc18b9a4a1a0cac03b03292e0e036914696ef)) (q (ReplayFast.packedGroup 6 0xd7429a83530a4a4d8c98e84a70916012411e914f035a0cba9b1c6b11aad4d8638c85f30d3a19c29afcc7b19c60d741a98d4d16ff09cc1298b7ea6bb4d441a9835926b7420418442cf881220cc67d835306b232a40b4928919c60bfc10382cf138d4a26918928911e54d6634c8d36a0f733ec6798d03191a1a1483d53578062466a88ec7190e2e0f1c88e46cb8f521b2c31f512985d6134c894535589f24d4e38b917499df286c67693510e0a33ba9a8c717269549ee38b927aa69f10340ca534d943630f29a5c5f709ea1be28f4c5af083647a29a4c705022d4d1e20d8d0ea68b1c146b54a1b8e2e1c5450d534380e6428a9a0c7170e2a34cc3828d3114370ae450d533f8d224c7299ec7170df21bec26f82cd20814cee3768d74a6731bb4820d04122014b8638c8717078e4b8299bc049047a44aa99ac6a926394cce0b787c8a6631c6429a835f0a56149468e8d0b078e1afa0f5c6b103d54cbe38b87150db14cb638a87051a0613445d5532b8e2a07aa994c45b21b54c9e26886d8a63b1c6438a931ca2071c6488153258e321c5433e867f186a4c7611f92ae8f93106c3e44783878e1c6438b81c90b4e1734992878326394c9638b87831aa54c8e20a841b1a154c86690840f188924963768924a3c31c5c8f0531f89aa1b6297ad2f51a0a4c763858d6ea5eb1c2497a531b9a8a4c663848cf6a62f1c2467953159a0e1c246ba531389ee1a52988d3110822105c68553119a4a1034687530f8b9a1b62986ccf500d23362985c5890df14c262f8867aa60f1c6438b81c9078a173c2d353058e1235aa981c70b1abd4bd63828d02a5d334a4689840f18614b962d785ad1a354b8e175849f1c4947961bd91e49a1301bc68452df8afe04f296cc37903094b3620584550b66441400090daa5571ab43a648438bb6210a954c19b15cd4a2e2b983a10335497e01885b32389472e15c91caa4b301b4919524b85320a6c76b5249847a473a73bc23d1ced44062f3910083af00f40eb523f8402373290ec45b044a2d6a903c37910393e4e7c98f4b04023da28f9c0172599414e1d09052a3cb1d1c39851bb850e4ba2352c37b0e8a1cca1cac5ed22ed0d8e1b1831b0ff90b6684686d3247d097616c825c84971a941254175872a05d225ac37924a9064601c819085270a4c25a51a3805e000a899c55524b11f762b587dc8e5301cc394509f80f6497a449c391213d06b60bb82b724920ac20d3c1a7112606dc42c41a7834e06b4429512389ee448a809c3c70396404a898c01d025104ee0e5813aa25313441624d9981f203c46cc4e9d9c1603b474e512580f2451a891c07b0809448600a800b018d44762fd85a69a1b11fc686511b8422080c7ae4dc99b921372886c01d001e032a850c10302512a8e0e18aa2a09b158c39a504b88960f141ee85a6997b0dfc65e4cb982f232e2819c2eb047a121a80ad09d0311404e2fd92849fcf0ebc1f28cc10b960b1a7c8c56320b2027c4074f53a006165436c4f2d8b7e170c1614f21837e06ec4c74f1d8b82489a748c2bb251529e63778a789d0b06fc0d889a89ce70a3436c41ff8bf244a40ff4dc9875e0b1a51cc0b314710bd62e482f498a7314c0414dc389b60b0a6dfc5c707c934362e38d0c9b7b0d341a182c89a4f01c4684c0430129338605a80b11481300602190e085630ac46704bfd97fa34246008205042236f2684cbfd042608246de4c019b7e082c78e4bfd97fa3004100820d1b7930067a982031bb92ff67968f21040e370a5f7c5cb0db12f261aa8347059112de2ca84b6977f01cc03a921c975f0dfc0bb903f1fce0d825d5c5950b121b625d0c1c9039e168c2c8920696ab20dc9224b45858a1aec598d29f21412bfe00a8d08954706fc43441758ada04e40ba47fd87221ff48d24a338b42163c36f4791a4961e442dc44e789ce4142150d1cf054245ac24345278a4e4b8c6274a2fa2d6358c0c24a1b8b9a1b6a4fdc9fb17fa2eba4fdc6cf175526f60188d26903b15740c540dba5ea036c2d347a780e605523c9c79301ee03e46bd479781e638223c9ce3d01e6376a3a0c06b2552037219fc00d25550246021809081b7352401080da85b347cc10992d884bb39cc748821123e5096e7428e73040a3a4212bd13117aa095c12d8c0b2619096e12b8bf904b60c2c9868907248e1e7c82c925b0d8a18bc08580ad04fe0b6488e89fb04ba4c5a16cc37b24b61e7c48392c103c62e9c5ba8b4d237607446e4425d83a2097212dc37b07760e2c1d0839d073e4c4c4d193110cce491c605862f223a085439d884b0f361d7c12d80f10d0d09761b4879284af44cc5fc911b04ba1e5c98a8275172a0e64333830b07422d543d38bc9221a095c16c8a3284af2e5419f92e504ad0b661cc874105b230023d3c30b24fe30048d186ed0c0a2a8a3cbc25d223609d45fc8797103a4b7c4d1900126261e9c33384970a9618dc40d91230d0e03a419c9010903b0ca498989a30cce0e6480087a7092e18dc891904b06da15bc56947a795d606a450d479797f2097488d8275137a1e9c80092df07420c2c517879716fa2c3c5c58c59092e18dc5c991810d9a2cc43ae881c8f2f0e841858797177e2d1437786050e762a8e7c88710945f40041b68a2f17164bac8914a2fa0021e5c5f447a7a5be0e841859305260e4c2c33381e70f4e0cfc12b879b1096) (ReplayFast.packedGroup 6 0x111c9544007800e353434e9106800f33ec0b4803100ce16dc1df826f0bbe187c1fa87c10f8a1f1c8329171238a04fc00386c90ea5092e9b184ab1aa60794689802d0e321c5c125804d03be0a742fc8d4926ce3594618429d99f609bc671829d0fe230c214ec0690062081c99e85f11a9a3d0463d829d0eca479a14ec67721ae1fec2da910119520b3426f9342849733ec68986c50e321c5c1a5852506b214c40e482c509ba325c0f0829d0976004c0218b1b0b4e30c42fc820719c500b60f29363095609bc38b83530e2a0d640168d1319f635446a985cd095a325c36c803b0972092c6a585b3238a1ecc86b8c8d1946338c10391011862137c9bc4ca38e2a173438b86d904de1c640e485f926a64dec2d3850302de21b2646c02d0956354438a85cd26c6092c6a584ad1a2614d41a5852518fa3174245818d08b62d2452a870d1e1e1dca125c24b1aad00b601685af0b564b9468b824b1a4100b6137852b06a6323440388051012419486b9189005a346c584938118792c262ec8c0e805b07949b1826f039217342568b09194634746798c8f194a111c612805d005a34160b7808e994b435c38c871711d2169c2fc8e3719b5328e25685cd04de1c5c38a86d9097247148f4803b194532362ec81e504de1c5c29583530e2a4e242e684ad1612182c33e932b0db212e46908d07194200ec8e287bd0ed632349c08c44991b01749994b09895a17342ec81e526c609bc38b8715271634146798c8d00761b6425c91c50f66435c9868b0926a6329426f806707e94c362ec83ef04de0d4c1ac930d19b20fd410584df18424de637e937905fd4e2e137852b06a6084c104937b270230729bdc4ad0b9a09bc38c87170e2a07249bd8c4118222c242fc86d926a630542d3850302c621b29c4c26f1a064e341098209187a4dec67641e5a6c612ac1378a1b03ca35446b785d925ca42e4676938b100a4e249c6c60b0cfa4cac6b9538ba17233b403485d90cee435c1fa84df0dfa0b342da938984161fc461e41e5a6c607949c3cd7525271ac49954c8b8cfa4cac6ba41e5895609bc64581e5270e4a4c64b5387a712344a0f2d0b903ca1ac467852938d624e1a85cc7170bf24a4a0f2c67d0d62079450d92e50bb209bc2928531270e13749b7910109be1bf4166938d0b6a082c65190b9269e41944039375088e142a85cc7f11849328e3f88c10991712ac137871726564e1c9c585d927221be437d84df09f20bbc9c78cdb1916328c0ca806721714e4699585f919e209bc255932b270e4e2c9c7ca1b265601a4137906b26df4dbc3e0538d8f0e4dbe832936ea717344c64b9389832a1ecc86b93890bf238dc67153898e2e1be437d84df05de44046715387895609bc38b921b056e358c2d485890b920cbc37c82ef09be1fc49c38d131862352c671803122021f04832823d21b6116c62e5387988a33c4105933ca6eb4dd43055385967a2cdc3698b14a6ef010c15b9371a5aa04b29b1d37109564d8c9bb53838dea432a9c0c44726ff4de49545371a6ee12ac3589370a6fb4d7c689537b888e34229bbd32b26ed441e38c9106a6f3010c22390cea6ef12ac9b88d56a6eb31149b9c20b19e14dc6372922914364c529b7cd731a424d3c650521b809a486a9b3c447012d359611e8d64a453355c8f7c7051ae512ae22284aa8d57081c8f744ab8d5e4d9c25342cf8a560d4c319426f881209bc2559229075e0b3c9b686ab26414db69b68413081e343a9b6cc2d08163092167c26f081248a41d782cf095630a468584191a4a4dae3558d36a45312ac204936b239e186411e9228a6d74d9c25546ab8b061aaa9b3d3230a6a149499a8e7709151aae38a86aaa64714d4292848519ae120a355c6ab0e9548a629a85252452473c24286a1091548a629a85250ca21abc24444ab895609bc16792e9186234a42098d3b245235960798c5c93471c1462044ab859e09bc2878409075e43a425589a30b0631124d1c4150b0634da287d3231852103461244ab859e09bc874840926ce143c13d84aa8a1f0b3c13790e90a6a14ac1a98525239e143c99a848b1aca40344d1450f88120d2c2928189145e048c2875367869614ac1a9852503922a140c4900103160f6405d8a2f03be046c2c78027242e2b92874d0e9185a10546925365a6d20eba593cd291a26102c69d42cf88120b3c6938b26859f0b3c98e840926ca344c1d7936726d314d42928c69249212229b3d365263a07ae38a81eb1aad4d96167841d265b1c549a5930726ca1c24382932d1436350c0f58d72a6cb14ac1e381c90a4a1c6429a835f0b9e1afc38a8d4503d635d29a5c71726be4d2c68e535f8e121c146798a1b1a354c9630f867f0c812c9e0e482cf184a173c29583c70a4a1c6429a835f0d7e310498e8c3108120bac268870518790b3e167841b03924d7c88e8409082e349c60e87170e320f1c2d385f3187214ac292853506be1afc6208c2d06a60d644198c1506120b5c9928609164e1ac4622535f859e105c20d84092392349c616535d8e1633da8e4c5cd0b9216242d783bd0596472402a807b00fa01c460a8c1d186a30f460685db26c230e430f825305f6161e9a88c4085f7071c35b82d70b0e0bec0f742cfa63a0b3c61884091a4d4c760e485c325c10b3e20c84091a760b3c9a88d53106632a49ae923119c60b5c9b0935f079a))) (q (q (ReplayFast.packedGroup 6 0x26321f9c0af07e633cc10983f518490fce05783f5184a082c66d807507e61b221fac04310050796031906a815f07940578c5519ae345c0039323193102be0f280af191e01340038d0f2646178468b8459167d02be0f2834b0a4a042c0578d1719ae31540c692b4815f001c0f28d0f264609bc38a80af167a2ccc31e8459160608f462a40af83ca0fd468985d904de001c68783ef089618c42c485cd0dce3474057933d19b502be68d8d13021602bc385907a8dcf07941fa937c8c630fd40f28d130c621b269af8d1c8c6307941fa8d130b56001c68787190e2e072431885a70bf217c466d80b71a3118c600381e51a1e4c8c476847b88b231f462a43f583ca001c991826f0e321c5c38a81c90b862cd41fa847b1a3a17ac2d388fd11da18dc47d447b839209bc0f285c307ea4a7437786ed2082336a1fac7190e2e183447885a683cb001c99183bf04de1c6438b87150392079401d83f50b6611ec2e186c908aa2ccc5a488ed11d6436c2d387b30ba617a42f5860d168e1a043188d6b0dce1d52364c47b0b860fd42d981e50076001c991826f03921b2499784b9238a286c3d987bd19ee435c3b5876f185a010c22490cf22b6329c4008d448edf017468246c982161c6438b85250e2a14c426e8d431e1e12ec6468b5311ea18dc2d3860d16a111ee1fa81e50076042c003932304de149438a853108f6173426e86c90bb21bd46a184bb16a62d0431b90728deb466c82b8c9a8d9334ec6a8845509762d0223dc3f50b66079401d800726460efc13787190e2e1c540e4847b0d9234ec22a8b4911da23ac86d8b470c62169c3d986810ba619dc6a6875521ee17c46718d530dea16d2364c47b07ea001c99186c908aa1a145a346c98bb20fd42d981e50076001c99183bf04de1c6438b8715039231f43648c5b0cfe116c6088d41169223b447587b30c62169c3aa85f10dce351223dc3f50b66079401d800704de1c5c38a867d0ede17643059073100e12e425d9065233611ea3b7c67d07ea16cc0f2803b000e4c8c1f7826f1a76355c22a8b3321b6112c3db80431022077c11191d90d363532364c5b30bb2182c40390652336304462d43f583ca001c991826f0e321c5c38a83f51a7e172432c867d0d9234ec2ec9073097212ec23dc6d91a850fd60f28007264609bc1fa847b0ede03dc5a184bb166e23d43e28b091a951f1638c87170e2a072466b85c918ba169c30686588edf001c99183f508f607942ec876f08ae133c5a08683097635a499f8d5e8edf0794003932307ea11ec2ec826f168612ec5a0849720e511ee38b8715261d0fd60f2810b000e4c8c13785250a6213742e68a1b07ea11ec2818b3488f711ec3b2c6ed169511ee2e687190e2a11ec256c23f0cc111ee6a590f3022d0fd625c87190e2a1764839867d0d0619646b38cfd1ab61d2c38485010ede045a0f2c47b01ee11ec0f284ad07ea12e4003932307de09bc3e287f10eca115459983d1089641944038c9b1946317264dc5d90d0a418a3b2c76524360adc2e48d63047a31823b2c4ad16861f1464d8cd70ec9326e67e870b1a952d0e6af8cd718c91fc62d785b71aa11f1602687c50b8609bc38c87170e2a072422a8b3311da140c28385a7168617ac30686ed0e9635d223dc3f5000e4c8c13781c908f634ec2e191451a7e1fc422d8c7d18b51fc638c87170e2a2ccc47685070b4e351c306874a88f7079425680071a860fd4991826f0fe234fc23d8c5b1933328c652447b88b62ccc283847b1a8e1c2c1dc8cf687eb0794256800726460fbc137871507ea350c64d8f4118b632642258d64993312b46a18715228a326469f51458b86439e38c87150d9219627a0c00719ae329469f4f0f8e2a359659b8ca98d9a2cf2652c00726460fbc137871518fa08f42e1844b167a2ccc31e8b0299370fd400393231936316c651c23d02b5326e1fa8007264607943f88d3f095a350c38a8c9988b632365a486cd1681304601b93288fe312b46a187190e2a172432c921b19ee1b243858d3a8d931a7c6a343f583ca0fd422a84570fe21b2258bc69f18cd2c262e187fb98fa31823f8c04d0f8b170c63e85e118c11b2622b8455095a1b243b284ad19ae33f49818d4a8ecb3144632870b18b91b26256800707de09bc38a921b056e17246af86c927090fd60f2800726460fbc1378b3316820fd48a286c9a6ee112a1fac00726461c545a486cd03ca001c991871504de12b438c83f51aa217643648d5f19ae172432c8c650cfa133a364c5af0bb21a143058807100a419486b92cc87eb340c47687190e2e0d4c1ac81c90b86169c2f785eb060233b46b782d116410796003932319261d941fa81e516821c545a48a1b21cd0fd60038c930eca4c8c13785250a6213742e686c907ea325a3b2c45508ae326466b8c4a8d932ccc2818b4321e61bb464e43f58e321c542ec8c7d1896133c33e86850cb232620f2c0072646324c0f287170e2a1b640038c9306960d6416281e10086012460880f5189507961a585250e2a0d6429885c90b9a4a7c64c8c9b09ba11545a08b490da62c5a016c5eb2679001e003802d03ca4a4c1fa44aba1ae2c221fac70b1a0d0a76137852b06a64dfc622424b84de14ac1a99380800f4d8c2558d531a2600b40f2826f0e2e14ac1a98359049616242e486f90df6352c26f84f9059a32a417f80071862) (ReplayFast.packedGroup 6 0xd7e003936a85df1c543588cb4835b015c98e81eb0135015e04d800700ae06b46858d1922061a6469041ad80ae026c177871906be06b461c85f30ce21a64622435f800e092c61442ef80ae026c17780071a5e4d649958d3685df015c04d835f04de0fd450d93611ad20bbc33e932b1ad90bbe38a82ef19d6082c46c880720ca10bc654925e85df48c4177934487eb015c04d9361085e17fc137835306b2340410983f50f6a4a2417f8cab163e0b4c3c143f58bee4c1202bc09b0962015c23d85d506be19fc2d5826f0e2a0fd422d9065085e19041098b3d16761ac49968031182233e431e8b03047a319a320c35f0b5609bc295835319e600c46088cf918a2114c99b863288b7175433f85ab04de201c30588d90426116c66c43f586be16ac1378c2107ea201c305870b0e124e2c61e43f5984a0d7c2d5826f20ca304460483f518f912c602b819526a24e1a0caca1b0bfe4a4c914405788f60d7c33f85ab000e09bc6858c2900ae0654832880711b2337485c9340832b09bc6088c57047a472c8b58d31056e065464840578062175433f85ab04de33d41099063100e20248329189182233e462b8453266e31cc02b81710f9111ee00381ad088e010c332826f06ba0d4c68490e119ba31cc1398253170d116e2fd807d085e42121fac42f23910fce8888d2e87a7357c3829351022d0d7e99a92931acd06b62188d26815f4d7c998409b800e349498e8d3b006e001c692931d1a760f1c38c853506be14ac29281c90b9a1afc50d931a806f350c38293511a89001e0039323015e0fcc01b81ad1a76026c6a184ad07a60fd462d804922d6077c22d82b719264d3c3d990d704de4cdc63b8eb31a82412434d8d4688b733dc1098ca318590fd60039323015e0fcc01b81ad1a76026c6a184ad07a634fc2ec83bf04de0fd46b182b726b90fd62d78c110f76116c6a185250e2a14c464984dd09762dc44af8bed0c6a1b1c3a943d384460fcc0038037035a34ec2d7826f1a7e0f4c6a0861f0cfe08f462d845b07e3418460843d3806e001c1e9823d18b50f4e01b8007035a34ec057871907de337c1058c2d07ea03a463b409b8b5e09bc38c85cd095a31f469f8c5b08b630443db881107a6088c9928d4107de337c105820901350f4e2e681df1782010c67b82131859026e616809b19ed06b600380372646170c87385c3006e0fcc003826f0e321c5c0e48d3f035a35042ef861f07a6169c2f585ef1a8a337c1f88e7718b50fc60e385b3077e30443d990d70eaa1ba488043d3806e001c69f83f30b864c8c63e8c5b08b625720d6c037000e06b43498d46835b1c6488840378e3200dc0d685e90d2e19c20d6c03707e606b422a845707a602bc003932304de1c64256869b07de352c6308ce7047a31f499b820922d6173463f8cfd056e4dbc0f243d3800e4c8c0fe8c61209231f20d6c03707e6001c99181ad07a607f46a5910719c616cc13790491c6e31f43e08c5d20ca30421e9c007035a4c8c5f58037035a441c003932303fa02bc38a868519ce359c1048cb519f906b601b869b07a600dc057800726461c641f78d5701e206b499b8c4d04160fd460441ad86ba0d4c6358c49041208f4637916b035a03321e9c67d006e1a6c6ab8719006e0fbc1f980eb2072419440383d287df09a42fa867a87a70fcc2d785d904de321c1fa937480cf4c8c2564037800e4c8c01b8067095a356a033c067006e0fcc057826f0b6611541e98c390062436c3d990d707de1ab46b643ef987235342ec821304164a546808ceb0dda42e46b543d3806e14d429585250a620fd4078909a80cf00dc0338d4d0b8631f463183d301ea30e21e9c5c318fa318c29a852b0a4a14c41e980eb21350f4e2248c0080cf0fcc01b8007264607f46ad84550d0a2faa01bc00707e64c8c01b80670dce07f46a5868317d6001c99183f307de00dc033826f0dce07f46a5868317ca112c22b8ca318c107f638c871525ed019e0039323095a19f4003932307e60fbc01b826f0e2a1acc0fe858918fa019c6a58c6108ae40e45ef87b708961f6c021849d03be15dc1e8c27b0e9d019e1f9800726460fbc13785b308aa2f7c4ac844b0086019c0ef87c104461ea48ec41fd8cfa177c1f9800726460fbc1df826f0e321c5c0e481fd0b66115430f8bdf12b2257422585a70b9a03dc03387c10f52419432083d104461b2c63292cb0121019e30f85b30bbe0efc966910507e21ecc033856b102a1d5433586f309620e6434641fd87e6001c99183ef04de352c1e98c6108ae40e45ef87b30896435c0f28e3718fe07f467343d3800e4c8c024823d225603c463f40378e321c5c0e485c3006e169c4ae845508ae0f4c23d86ad1acd0f4e38c87150cb21fea01bc5c304de1c6438b87150bde1b2432c86e719ce38dc3e0906518fa318401b845707a6436c25c85b70db2357a373c4550d022faa364c5c304de1c6438b81c90cfa18c422a84570ff611ee66b8b1687e7001c99187190e2a0fcc68985c308f6345c32c869f1a4111ee1f98d13000e343c38c847b0cfa1a048888d1888f70fcc68985c3000e343c991826f0e321c5c0e4847b0c632fac5ef895d0c1a169a1f9c0071a1e02bc99183f318e24d7c68e80eb18aa31f42e68d1b0e1633cc31890b9184a082c66d44ad8e321c542e484ac8c630d2c1a98d2107721c04651901d0e56)) (q (ReplayFast.packedGroup 6 0x33c41018c44836f165c2d08693036e140437c933b12a106de436889d036e254a34bc6970d32140c34989168d33165c2d086f92676247a34bc00719aa0f1469085b7078e34dc2cb80250036168414d8d070d2e102428180810df21ecc6ba90d7100232cc0ac82ed1c6e33c234bc7150d261b3c4ab4693878e34dc1e2801b0026024c990468d800e33540128013052e0a7c0968ca08cd70f241e58d711ae614e2332c59d0b1e0f241e28483090a091432d4641a17615e231fc3670356216c318c3230ff90fc62aa871507920f2c1f8461d835206f446245f590b206bc43445f3895a229a2eec0e901da36122e6cd9501e638a22d9d055188e47b22c3d0010cb512b60d188cc87e305e41f8447b88f6006c01080dd12f2004c01080c9095a18dc46381a3114112c63338910895b39740748ea488f7236c0d188b488b725e422d89630c7a242a22dc6370c72240a1fac3a120e90fce38a874c87e315cc29c43ef910224ec0d588d4834f069c44143d5874e40321e9c55325010f46376811686bf106c6fb42e7874e066a15cc5810afa40c214ec2e70c3909be2c485930cb907f6089810f14b107ae58d8a4f022227120cac059032906b62d8860a832b00bc0b4820d011d050e1b886390a821c8a04dc3790ed1020601e91c480cf15548f24007800e01441a5835900ce020421c912880cf019c003930700a20ae404d85f9028643ac0039293260e026c2fc8d75032a050e0039307013617bc0a1409b8136001c02882b9035a050c0f58439252607f4125c099188907f6003809b035a050c0339307079a07f499685fc83fb001c02882b9013606b40a181eb252633c40d681430d3a001c21c826f04162cec0ca8c8a83d7019c87541ad800e10fc8f593648287001c92480671a76317412580f31861026e0038067260e17ac04d81eb1a75026e0038c69260e17c42fb8081252633c46b681c7000e10e41d7805105724c1c2e991cf0446026c003843904de1c5459e820b0539026e2298d371ae6359c1df85ad0c3e4c94952880c8103001c924806700a2473c38a936526d2389428381430e96351a033c007091e019c220936480cf019c003924918d230d407a8c6080cf019c2478007260e173c13787190e2e07249b2924926d2020422185e9181230e422c86810c610206003848f26d238949b28507000e123c9b49249035a1c543a5835f0101019e2478007260e1c54033843f013617d40d6924926d23894283874b06be07f49b98d5686bf1a146ab41fd968e116463341ad800e019c24781ad0a0e4da471241ad800e123c9b48007239e01447129249028732f413d8a848137001c033843f0c5e123c8e7871524924da47128507013602041e886b281371a143408d4c81031c543a58c6708b22faa033c48f26ca001a02bcd2315cd001e13781c900ae123c991809b000e4c7403380810bf601f488e85a90b9a3cfc83b84f502864d2c22a8b3f010e285a0a1cd131aa235346a983bd0062115486d861f0bba1adc3dd89590ea502060408007263a026c02b848f264603bc07a8c7b266e3172040c0812696001a040c05700ce1a14003809b04de4d5c832880711b202041098cef19b10206137809b00ce015c342935720ca201c46c8455091e4c8c5a390630baa33c434d8cea80cf019c02b80811a2e115c630809b091e4c8c077933718fd020602b848f264602042568d168103001c98e8057091e4c8c0a1809b0062015c86687b30cee019c0408007013606b467385db00b6470c16686ef24f6045a0d6c007039244742e683d28103001c04d8057091e4c8c10984ad19fa286c1e9400780ae123c9918007010212b46964081800e342c0d68d290b5e015c247809b0102112c1de932304de1c6438a845526ae2f844a28b330f66084c1058cf519ba286c1f78d311a5e187c2ea92a4835b026c0038d0b0062015c247932304de07242e181ad1a5a16cc22a90db0f6e20441af822307aa34bc0fe867d21b90f5634091d886bf001c6858057035a34b422a809b006209bc2d990db0f6619dc2e183bd0e321c5c0e48d612382004c2d385eb0bde0fd46998cdd1a621aac15c8cf483fb1c6438b85e90b4e258c3498d36835b001c98e8057091e4c8c0fe869f1a6d026e04d8007263a30a41ea82231a16170c02b848f264609bc38c81c9095a31f46968c570b66115460887b7102206b433e868107e506b638c871723b234bc2f4869712c6169a04dc057000e026c61481ad01ee315a0d6c057091e4c8c651409b80ae123c991809b035a12b461a406780ae123c03341ad808609bc2958353086a433c9544143895a352a04dc09b008641b204dc09b078e1c6438b81c9186230e42f985a70b9a02be61e87050b0d026e02b861f0d02026c6188c250b56175422a80af1812133c81c87b30f6e204431f80eb181a050c60e826705c1050e61283bd038e08243aa8c210d8e4d32057c057184a1154332848f26460d741a98c7d266e16242e68c0d187a02bc83b807d183a09cc5c440af89ea268a04dc09b0286010c0ef823d000e0724057804303be088c2d5807100ae115499288130f7640e48cd803b189610d491941438086015c340861f04de344c2d984550136077c63e822307e2317204dc0710b12050a02bc0570136001c0d6835f1a510fd62e985e90bd617bc6978d3319ba187c35b81c70ea9) (ReplayFast.packedGroup 6 0x5dc01085970b420f1c434861d0ae60fc481889430026141c2828699126e1be4877893a80270ae44b780210036004c04981b712510f1e15c896f0962155c0bb80210036004c0de85f50ae60fc41c89031111a0d2c0c4810b078e024c43681b7836e160c34943c7857225bc283850510f622041e2c6cd0a8e1f720dbc3c7078a06da1e9c79f105e241a1e4c5250a5616121a8c6cd0fb90ae60df8874812f0e7404b41dd865242a20aec5690b7104ee3209234812f0ca48fb4081a32a080c1088f6480af0b8c1b04033907e4142012c5691835008643a8021037e25ba010c59d0b1e00cc3a487470b0215f42c180210cb60f4c22d8083206234fc380897280430f1c01985830afa16043a387490b3a165c2c78013078a00841d8866504ea19643098d23004a0ae40bb911718a622c402b8948804b09d400d80250026008409d80330b2e163c3a486130e8e16742c085830cca19641dc837706ba001c12680c9241a001c1e383c517fa143c22588e880af141c28283c90366229a019c0330afe155c2a9855500360084040805704f2037c3f785a4810300cc04085550aa2163c2d086d90b2e09ec1bb861307760e7437d86f2810300cc2ab85530aaa16742c7801b00420eb4040827b04ea196457e847a81030eb4019857f0aae154c2aa801b0042015c13c8afd0b49015e2ce858f0cc2008400980c908b6397407b8fe08067015c49085970b1e481400d8033078e004c1e28d15010215c404b86c90b2e168437c803300ae0fc400d801315ce02541e286b70d66104c20584111bd9025e019805700ce0dec1f885970036004c1ce83bb065228cc2838ae7230a025c34840e5882210746f440818b0a00ce02b89210c5e019c1bd83f10e2a03942c785a10af640c41a883bb2192009400d80330a0a111c0aa84ad1912214a019d1eb0036004c5738093078e0f1401981dd1a21015e04083ef094a015c00d80130129015e04083ef01ca008400984a3019215ec252801b00ae16cc818405780420d4c0ae827900ad12c645381b310e90fbe04080e50d7a17ca1e4c8530ea621ea0dbd36d1a4a30a420c8d0a82bb0f1c1e291eb0a1d020607285970b1e006c00985a102ba15ec04086d90a0e406c04981b7113a06cc43641b7878e0f1428786cb2061057607285850ae617ca072c59d0b1e0de40c483c907de03942c3865881cb12c40db8571004a0fc400d858f0b42019c864924f073a05742cb870301c912c62ce858f0b420e7c13a924f0cb6432403343ef86f20624661858f00261684010866b079225cc00d802101be1fbc25880210036037c1f78911119a0354753466b873e09d492780cb219219ac1e943c984f60f22072c6c90036165c83e802101ca0fbc7fc8f1b1d562e347b545a5919a06a443a43c982ee19ec818857b1986004c01080cb0ae60de40c483c918461692348c3c50d8d16960098cc30042032c2d2859d0b2e0f1c00d85a1078a208482587548cf7330c00980210a5609ec2c284a301950fbe2ce859724ae19ec1f7463fa06e49121f7c72312de1c242ab83ef0d221c6c31f8699010118fe34d925687df1a44391896f0b2e009400d85a10ae215f42b9815507de1be43b7876b0c7e21623b7c8c510d204d43768f1a8ed71c8c4b785730c390fbe391896f0ae615c41f746ab8a8e12bc08982d88d231c8c4b7876b0d22250c44689570722141c2828983130e15ac37691a510921fa481686ab026204dc46f89270ae60e940cd46918e4625bc38492570e861a44923476b8e4625bc384855724ae10243b581b7070e1d0c2b88189105e1cc23b5c943037a22323adc6ed0ad6224a335c57b0103020433547558d8e2b9a3a9c881111a411c42c4709a4ae1c2449881bd0372214a391c72315451d4698f82c08e47495c384c59d0b2e19ee13c867a8dd337d43748e008e03125c4ae46f38de61c047f787071f1d1c06382870b1f351bce7cc8ffb0e123fb2374c40d1c291b9e48384d50f3d1b2e0ee8d548d931bbc49246c78d6649e47d7450f8a1e4ba2359c3c7078a1acc7d3840d0d7f10546f546b7878e0f147d18dff08363f2a359c3c7078a3e741af8fbc8d5706ac446464d8c9a491a34ec32907751a662c785a10db6316436c46978db649d2327c563070e491c399864f101d1a363a285b78c9e499a1e5c3870319069e1ba81a6858b30ec31b883d0faa11820e0c75104ad06de38a81770ac640c20d3c28906520b120d0c28906520e7417f4081810240c41e28d1f078e34d40bb81790036004c0d381a10a0e2b9c2078093188506861e28d1f02ee05e401280130252327c25d88d11156068443d40818e2a165c2d08081036e1be46ba86cd0dda261a0dbc081036e14141a5800706b212e40128013078a348425d8ca1025a0b0c38a85970b421b344c4888d07961bec19481c112850f2e38a834b000e0d641618cd5078e0f2c27f8d75245210042248cf1188a080c47e41b78e2a1a4c366895681030f1469085b7000e0d2c1ac81b70d1a246c161869701021024349408189be0f14690800719aa0f1c69b8597079602043d990d7220233c485c87b909fd1a5e2cb85a112fa1be499d41b7878a34840038cd5007a16dc1e38d3706960d642cb8025003616841e584dd0d2e0a5c1618123036e102428180810df21ecc3de8d7521ae1d6c40081d5196648a40ac82ed0892))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2560038cd50e321c543e087c70ef620243fc81ad044619f433f865b1acd01f602a80391a6e14ac2988d750132311420a807d196613fc2708b3880fb00e469b8099188a10546ba805500fa33c404a82cd2671025601c8d37082a001c66a802f0bb216c404a93390de2065494a90d921a1065611185ff245210540038cd5005e17642d883bf038a1c5437886eb252a1f043e3877b219620240ea8635035a0a5c6b3867d1f2d025638a86ef177901f601c8d37005a0bb420a86ef163d01560038cd50422092a01cc00719aa00e403e8d57040a015203ec03908b632849a88d75000e33541a583530a4a0d6429885ed230a35cc164829f2402348426e84bb108a1bbc9ad8b988073025401c92031aad00e604a93511aea17fc0ca80391a8e1074622919d245100e604a800719aa16c403e8ca100721df440893511aea4d846b6829b08ee09c4633429b8bfe19e49144271800e33542d8845308ea359c112932480fb001c66a85b1012a14d42928b0709a6171c6608d6708a601f46338489044a074c3be8811264a4d846b6407d812a134c6608b070b12065423b8d47083a01f20cac52b06a606549544039800e335401c87170e2a07540c88297229635ca0cac09526a235d427b867523dd025604a819504e220cc65942718a560d4c09892a8832b351c04a8d2126a235d438c8715032a319c14d8b3308aa359c1228661199209c214dc095032a319c0038cd51a4216ec01e93511aea1c6429a85250e2a114c24182451992355c2eb91d30e0a19f49588d7284e3171491441959a8e348429a8525015a12148eb40959a4202546ab841b049502566908095188a10640c9d1eb1a8d02562f68d21000e33541a5852506b214c40389233230a32841648d7309ba064a03ec403188901568408cf0805b00b4683805523c235d4383843d1ae5015668380070e2e0d2c38a83591aae1c2c98a8d730df64a8c2c483ee805b01f40168d3711e601546ab84f52629015603e802d1a6e17ec02a835306b2135c8918302805b004c03e81cb0e321c5c0168d570bde0a6c2d3402d9a0e001c66a802d188a083401784150b6209c465981950ece1dec04a81d484e301f417e931480fb0b34683800719aa00b4622820d005e0d4c1ac8cf106020bfc27e8d370b6a1e1c3bd92131ae6025427c81d521e616c46ab40559a0e001c66a802d188a0834017835306b20154166827100fa33c417f815100f634dc2da87870ef6484c6b990f3012a4b446ab407d80aa341c0038cd5005a311410687190e2e14ac1a9807500fa01e40fa81f1190e067c69b8d490536355c20a8b0b01aa2ac214dcd07000e33540168c45041a0d2c1ac85bf0b823cb46b9932105362c52138c35306b20c0403c830280ab341c0038cd5005a3114106852b0a62015403e80791a6e32cc1388d7509fe0b4c2708b2484e31c5c6e7405580aa35d4138927b1a6d09c602a8d7519e2341c0038cd5005a311410687190bce11643c58271239a093c6598073190e094c9848d6c88b333c42f380551aea341c0038cd5005a3114106802f0e2e1eec22c8d7324261de433b8271239a32cc03984f9190e1c0c12985f11ad9116638a92a3237a478425c8d2123d2355a02accf100aa341c0038cd5005a3114106802f221e1e1c3c5877b0f8e484c6b9847b00f634dc22c8e3688f7341c0038cd5005a3114106802f19e2015488787870ef6484c6b9878b23120b441ae83531966065422c8d3700ee321c0778d4726c22dfc6b64459a37a4c8221ec0070e2e0d2c38a83590b7e1d4496b43efa29a13541604095800e335438a829705360a646b98e19194100b621e8cf1005a341c295835306b20254035806d190e32cc17f819f155902560168d07000e33541a5852506b242fc1f78094887b00b4683800719aa0d2c2928359258a43fc1f7cc6700823284160818d05320604527402d805a341c0038cd506ba14d41a5852506b2116c8f8820119420b046788299258a01bc30a8c67087a359c126848b243a3482016c00708b200b48f88d57262a004c6a387190e2e11ec67881cb258a42dc2fc85a718ce0fbc6b685c70baa1a0c2678d2088f7001c66a85b100fe34dc05b8d6d0be24cf2016c4591a0e001c66a84ad19e208046788d0708f634dc258802d1ae912c61a983590dca0c0486944ada58a18541f7447b9a0e0d4c1ac884500fe32cc1818d7505a62c7a22ccd471a0e001c66a853506a614941ac845919e2080423d84ad1a42102c69b884500fe332465983031aea359c24182d308aa2c82256cd4708b211ec683800719aa33c410085c11a0e001c66a834b06a60d642f1919d22da456c160924b19660c0c6ba82d3162111ee6ab84111a6e01fc98a44599a8e0d4c1ac92c508b2355c20884171a6e34848b6928888b3319c6a3800719aa0d7429a834b0a4a18546b3824d0912089422c8b6e88b7001c66a845b1a0e08341008c4519e2010487f445b8026001c66a87190e2e026462282110406355c67881cb080217bc2d385c107e3483c690852b06a6351c20c92a887df359c6a3800719aa0d7429a834b0a4a1224633824d08b208945b443c786aa0d1c16042b98cbe171c242422983a208a20fecdd91bba10446ed41eb83d6272418d89c483d70c841928b12836f07f40f54093801e45f2010c6cd1fe9006e3f087d280270ae44b784b10aae) (ReplayFast.packedGroup 6 0x100e1bc85570e5610040c442b9a01a485c15c4401a5160fc43f743ff8ae614ca124c573203a004c0cd4237846e09241b043f784860dec14243f3882212743eb906a87e3027c023801287df40341a1818a85eb473c17a848687d715542b9838703121cac15f901d0336027c00943b580ee421a1aecd991d390d060258d0d07da172c39a42958c4a028c228401380260a5204dc01301350bf6009905285df004c80a42df80262eba16cc01321390b5600992ac85a3004c1ff42cf80262d3a161c0132011087e009821e8573004c3b4429b80260fda128c0130cd90536009814c83d3004c94241ad8026444a097c013025d02be00985a6804f004c013408f8bb6016c106802f015e470c0d68319011d06b62d88f3d0ecd02be02d85b1041a00bc3c3878b0ef646240ea8321011d0256842859308a100de3a58256805b179c03482bd182e06b2002c02d000a00dc0578095252607a20ffc4d3237107a60f4931303d20d4c1ac82ff24f607fc13882511a8a105c68e425184a2105c98c425184e24c5a0ffc1e906a60d6417f927b25e907a604c90e8832b266450481b314f902560028037015e0254473852b06a62b9c90b92a90c660d2c29289cb037a2ca40ca81b314a50656009809b0312062c2858047013e0532057c00503fe07a40ca803704a202bc9aa92f484a3001c1ac834b05821c5c29583530e2a1b6c2c481fb255107fe0f48195000a001c1a5852b06a61c541ac81ff058613545d5825100ea18ca128d07d15ce49fc28541ff800a00dc0ca81e90e2a3864295835315ce485c0ff92f483d306540168005006e42040f4929321d107a61a9835900de43040c84195805a00dc84081cb0bfe0d7429a83590a62099c949825100de4b1491982cf015607a40ca4251a1d20b3a0f4c01322da01148d541938a8e0b620c8d1ad060607da04ac0070322025465d4191800e083c1048cb6815f14ac1a992a8812b083c1028cd880bb001c6818cd1040233b201cc03900ba2d6c31b8b5e80bb18f431c8ba280732e945b0863b176100de01c8007198e001467d802d06a60d6404c8c31041a00dc671805d015e02546a9830105a22c8a04ac71706a60d6427e85f705fe1bea02ec00519f602640038cc71862083459a40378a560d4c02e92a91862017405780371a2610649498d3a806f0d4c1ac80371a7603bc63d82df04ce0ed202ec05d09ee23ca02ec079039633ec0578c31012a0172057d29303210256003834b06b202bc04a921f0586050602784d3025902560038cc719f60d2c1ac82c1012902be0038cc719f60d2c8c680ff012b27d464b405d802630c4694805d000e331c106852b06a6344c28789bd192e03fc0798c5d008e009c04f8632806f03b40798c7b18ba00dc165406188ee44aa01bc5890281001601682ef005a001c05780050b6216ac0c98c1319950016002802d012a00dc057824b03d2094416680070536018440388050ef6435c1dc82d50572334a16ac00724f61bf426f9101197e0ae6017909303a901862ed871500c2182a14dc095015e001412586ef03d1094607c8cde8497001c1058211196d07a600280af006e00b404a824b000e1c540f48ccf19d60ee42ed805b238619dc3a688050cfa06b20f4c005015e00dc01680070e2a1754128805b238607a433b8003100a0ee434188d90e9a1a9c6654251812a337c07c800483d317548e18677100a1c540d680618cfa32d2002c013053602bc01b802d012a092c1858007185a307461c8c19180a0ee40e385db0d0616c410281ad016e201c4028c2920ca1dec33b8061181a01dc15c80ad013e0bf4002800100ca07543fc8c1506d2088c27e8c4105aa07a41288341049e44b4140814f0d4e101461a8599250e1ca40258c2486832ecc39b86690756432c3d686b906810b561b48005038e0b5414393830c42187c3c742fd800e306410285db035a201c3bd82b900ee16c48ac88428573001c60c87190a6a149438a8c09006a074c3fc8c3504461a9c15c865a853700dc14d406184a60184421429b8a560d4c86092a8815f00e40574037807200dc057cd3b013203e46184037813200dc13880af083a105c61240afa68e30b201bd0e9015e107401b42718e2e1c542e5932684970ee434d83f28327001c2d885ad19a102560c9867d012a00b20c9c02d00720ee40c9830b0496301c167424b805a001c1ae85350696149438a8be717ca2f2c35383eb16da0e442448b6b07562f7c5aa87ae8327064c8408195a6222c9a0c9d0810322011487f4191a1d234ec61884131a5102561dc83f280ab1b440ea4039a05200b601c809500aa355c016800719aa0264622820319e210041f84039812a01546ab8039000e335429585250a6217048ad92010bde33c41018c4522da47ac2864095966a01546ab80391a6e02542f5824a812b2cd402a8d57007234dc2958531012a13fc0ca916d188a104c0c94095807234dc02a8d57166a02546ba819106a60d643778b25061217bc125d2010329064602a8d57007234dc016840119e21bbc2da87870ef62cd402a8d57007234dc0c88195a2de4c820c8c0070322335204ac0551aae137c04a933a832319d491e8d730322328204ac71700fb17ac37c4055849600b403e90b919e2015401c8d370bb2001c66a852b06a600bc20a933d0b1217c46b68095252a137c37e82f12551)) (q (ReplayFast.packedGroup 6 0x410a1c6c5c50c4a02ba008c01107e10bf6008843c8493004412442ef8022100215cc01105710b7e008840280270044009409b8022026a16cc01105f90b5600892e085a3004417742cf8022412a161c01105b1094600882d483d3004416841cf80220b3a0e6c0110585072e0088250829b00440a641c9802207a2097c011025d02be00880ae804f004401340db80ca476a05bc51f033502061cc901680bb3c8c02e8f610406383a02ec211040a3742011c6ad0d46491a00fc3810dbd006604091951e4e082c7a340118a1e16440e585a3003e0044011827b01b60ee435683b707621a6c35386b1003205dc81f85250a6a001479d840907b62e8437084b11a0635446a1866d19da01746b4808f0b6202dc61e84351a61036e06d8019803217ca06dc0110046006413c80db117a06a442f40db8032232401180110032168c2c8859f04f2166406d88ef01aa0de40bb81cb03923a247418c87040240fc1d68e948033008c0088279074205e400c801f01be348c80e852b207e0de44b581bb1145008e2c7896b039a24b41b3886505be0e3401183a510fa16640e585a3039e1be42ed87fc8047006401181590b390e36280927f10ee175c43185470d9a0e3216fc1bd12590b1630881d7906a401491c401192e200440e6c50f12e9004628784ad0e9a0042010ce790a71004625685cd0a1e12b400882230b3e16440e681c90706400432c824d0b22167c32c802106ce02b40e5801903920b7c14b88210b2e18dc24b8c3f058a3d2c7b48e1b040a00f40eb81bd00b6106c3c042df80420b7c31b859685bf16442d186db1fea06f426e40218b22168c49586370042316416f40218b22168c49986d900410046256850f050213e428685a511fe18e42c8859f0cb6168c6b3801105bf1a5c48940118022073400c801f0bf20b7a2d2c5a50c7206f442e45a58b22167c32d85a31ace06bc0de85a50db613747fa45a58022073400c801f05be0e9c42a458f838624b2286c4ad0a1e1d3227cc5cd095b13e41bb8379076e0ecc287859f0b22196c008801f018e072c0e484ad0bba3e4a256c8e1095a18e472e44f98b4a13e481f852b0b1e143400f8d23117a22e433583b90cc113e62d185910b3e163c2cc817901b614342d285b7077213e464245b782f222e433588bc8b1f1434287859f0b2209d432d85b702f2163c04145b78a1e16442cf82750cb616940e5903f0b6e23bc2df85dd8c7224122dfc67719ce080467e45b78a1e16442cf82750cb60ee43308d670c722382286c5b70b4a063c00c801f01ba072c0e6850c8b6f063c2d2859f0b3216442d180db121e167c2cc867301aa068c2db903f02ee177464045b78cce320a2d2c5a30b320e7c1ce85bf076216dc2d246618b3216440e58cf10cc208143098d568cd7167c2cc81cb039219cc333866b207e33fc6748201199919ae3358d01040233aa2afc31b23f5115e2af873485f30be4179836080bf115c2058be3207a2002004c0fd00be0022349c59b0cb9173e2e7921a8d230e1c826467b88e6119c263853882df05bc4e24559801e002c0ac43db8ab20f6a11bc007046d16ae2d5932486bf105c1af44ff861e46ea218c0411cfd0fae27f83ea83bb0e740ee41e5882207920ebc5bb03ad0a5623882948437192410d410d8862043233bc007199519b60038cd08cd7001c6674669800e3062332c007198d19860038cd48c6b485c803463386f644ca310caff237d0bbe1bf82ee8c3b08fc81942b1800e0ac230ac71525f517c6098828720f116fe2cf8599223116de2cf85990ce616440e585a303921bec30985b70dde3d347b582051fdd16de486866724c5169647188e50cce1bec7ef450f8a1e1694496450f8a1e070c4b545a58a1e007c2d285f10b6e16fc45745b78e8a1a941bd85630b6e3cea2f8c50f0b4a17c427f8615036206fc42a46158762095a2f8c5a50a1e22bc2d285bf837606c4447450f803e15542f883870a1e425c3a18733101d143e28785f109fe16fc1d485f9874e21922dfc50f0b7e06f444245bf8be217e482c85a3070e166427f83a50df6143c2eb859f0ce60ea430a885f0b7e199c7ca92ff212a0cb230ac1bd0a1d17e628783a910c9143e28787471259143e2f883870bf2143c82c45f98be217e427f8615074e2fc230ac8650bf317c41c384ff19860e7c605850f04fd17d61d183088be317c42f9c8c90346228a2f8c5cd0b4b05e438a85a48a1f1d0c28745dd912e199c45945cd8b9a24b22edc30b0601175e192831310c517360dc88a28b7f1bbc43145b9840a30721c6c38d23f516d614391988b6720dc93643cb8ac60f2a2d6c4c708f90f6e25083da89af0dc495044b189ae1b3c25845a7882e474a2d2c3a106f640fa115c83d10821e543d8822b067a0eaa2d0c34b031116762b98019003e42d40cd83a701bd165e49581bd10dd163e31c88ba8b0f17742e645318a62161c76284191d7d161e20784131d8114c66ce8d9b0816367a287c011003e425c39980ca8a1b4bc413944ff82ee1c541c3903e89f3232406a890e89bb2184367888889af248c368897e89770d0c17f44b18d9a2462256c8e101622252245c49b144d032600a800b019112161d08573242e4a2c3f781790e2a0dec49087470776015e1eb805688f70a2491d445b88be146c25f4459874e407221ec3a70491101684687f52499) (ReplayFast.packedGroup 6 0x48540c283db009a1494126836104ee396c08c41278d2644fc2ba841f0742066c0a383f50aee049c36486c6824f0e8490b838301be42bc006812725b11b262ba83a10336051c90b8179242a06b4857905b25b2149415946c7a16212d234bc15d144d16d618785b48d271a4c2bb827515091a4e51f927f0aea0e840cd8131037606fc7908993132a1bbc34b9234855f0abc08c86910b1a1a4a360c017001604b22fac04126e116ee0f985f4805b00f42dd802c87d70e9c1f546b9851e46ca35bc0bf004d1ace3778bba8d371bbc592413b8ad204ea34cd2090d821bfa34bc1e7062e471c424468d8b1a3caa343ce4d01f2361a33cc6cf0dba3aa233bc4a321e119ce230905c8cd71264885466184263752322c3191dd117e604c8bfc8037006c51142918e2e0a422ebc5570c89006e0de854c8013006c00442fb80360bea2e6c01b0eb116de0698131216916961c184e28a9b288c2a685a488c718dc23145a583662a5a2cfc6670c6e125c805868706720cd4808454d8a9a06a4579455f9d4633047ff454d8abe15322cec37f09c5157e16f8bd28a9b2fdc0df8a228a9341741ec811d017609441df428d851a1be229dc6ef15b5143e366917a8a1b1b3c2af44efa4ca07dc03c9142854b1814152831f0ec113a604b912503b90f4e2b9874322ce0f4a271c5570e56062402384db874a10f404f901c897f1e7c00890588973158c34644238aa6128c35e44218e8e4b4a1f6c3a10aea0fb41fa419f8aea05340cf43cb870e108c39384210795118605d80c1004d1176051814c810308540404423809e487c908869088433434348441f8aea0fd41d090590f3e0fb6008819a878712cc0a3811b22110f0627784f703350efe1d381cd032d006e43981bf00350ef6376846085730de41d082b886830e1c2b183410796013c26d83ed0b8e1a4216ec251084d006e00d896c816f0e8405b915682e7079c16e401b82e612e400d859d0a1505ce00d859d083e11740b9894f12f6316443f891d064213944c286cf11ee0ef41df808d0c12108c339871282e7107c22e842102e60f041e185a5119d0f0e62c84bf07860efc37685d709c60e6c3f28857117e20941909260897f12fc272c7470dcd12fe2d288dc88bb10840b9801b115a1694448442182e6173420fc173003611741e183bf126a24e444c856b0dda138c3f28825083e230c62c891508420e2c1f589410d9e219c230c3210e1d108622e801b0bae24e220fc01b08ba169449c43c1803615ac2b788ad05be234a0b9c45d125e108420f817307820efc28788ca8843107c2b5817300361674945813108c213a429d854f0fd61f3424289551116108424784990d7a262a1e0c3c3077e0f042b5850c88c315ac272441f803625a21c2c7470709006e3358501077a107c2fc86610036258443884210f961f7c2cf89650a921e14033889f22ae1b1408584c2803719842fc866b0a020ef41e0801b10f210843e587d1097e22a466180ad08be11842a5862f1242260225fc3bd078202cc2a6845e803717e433583bd0786006c2a286770fc612fc0858f670cf216dc2a446798b3e22da33bc6610bf219ac1de83c10f9a1f54210845f015a02cc66188508cc317e420f866b0a0216741de83c1128e21ac4a68545003625540d9859f11361f8c3308cc28037151433583bd07860f0449080670c5e1b1400d45f98b3a252c20f849112b5107e280841f12cd17762b887490bb7128c2c2441f8bf217742fc85490bb61f8c3e685f90cd6167435281b3077a0efc43588870932107a2a4c5490cd60ef41e184bf097a044436280671115167e1de83c30b3d17e645285530cd615c42ce85f90cee123c2c287470e92255424c898a8cef17e4335855322ae042c16f83bd0cee130c362806711ba06a444546778cd616743f187cd0cee1d1c4aa8421111519de2a985710b0a1c7c4bb45f98cd6154c8ab810b20020ef41e18547097e1f8c3f087cd107619dc2fc842110e519de33585710b3a123c2c28749251e242424c89008807100c33c872c8ce71eac416466b88ba24ba330c7d5015a117a272c3c3077e139232dc04b20310fa68bb90870b12002c1f4464587061e3405c8189017e0bf22fcc59d129510861de83bf0112108222ec1bd10e5006e22e801b0979107e301841e8be7155c1c1878d002206222cec59d072214142eb81bd10fd175e1e183bf0dda46942b58f488b1f0c4c41444e58b1e1f9c27245b78a9e0ef41e186cd097916762db892f0bae167446e82df116e176e0d9888a8baf175c2ed85dd8a9e0ef41e18ff10d9a43922edc507036621e22ebc59d1196173616f88a48b7f15cc2ab85848b6f24bc2ce88cb0b47141424244e987860efc37684e88a3b18dc63a450f8b46143a286c51d0a191676282859d10fe16962b683c3077e1bb42d184e28b3b14144b4856d0b3a168e3f488492455167e3668547097916761e183bf026a1392286c7e70a19144e1ba90fc8987130c28984c4846b08d415845999f1e38541038f648b2f165c7db840f1f99165e20d84151f49164623389d3214d163e1e083c30a39143e28985110a1b1bb427144f98c8a02ba26ec31306320c444f944b18aaa1cd2256c04725da04a221ec57304a2066a201c4751b7d10061c38f9087e3156486740ab843a02aa093c027024e04b405c881c87b70e0c0c5434d869a))) (q (q (ReplayFast.packedGroup 6 0x147441e875f092e0b6e8c089ce852309ac1488a2918b20b7c189836d13ed0aae32f8f10852309ac155801b05b60a4494581310ad61bb4514899d0a3a20d43f2902d14410b6e51589a5218a28d42b584af0d9a1bb43b9928b106a04c481042918522151437682db0c6e1b3438e883b0eba1c34302833885b727040d189a685573d9c08582df04d6006c1558a2906a209d416d43518f7627aa155c9bf145628d41cd854506a109ae50b84850e8e248413584e5218a0aac13a873701c2038c75380e9048a397a155c4e500ce1b54490874704de03343cc86f923523982148c9bb0346267a135c485075643143a3806712420dec38a82ab04ea038c1c7839d0b8a18bc1198339189e0a441354339931e068c4d442ab80ce24842e2874706f609bc32e86330b361be419c839f07760aac8ef8527139d0eae3a38c0b198605dc03389210b8a1d1c2aa837b0e2a3cec137865d0c66028431185130cc60e3c51343918aaa1d1c2c2437386e60dc44c84313862630ea1c7c6fd0e6e1ee47fc4367873208aa19cc0e3144e1cdc8d48ff8862720d480289b92456288a16dca29144626e42a5839b245608ac42389e30fbe1f1a14ad2db067106560ca8a0a845718fc8d241958456289450b829505b60654189850100350c4e1b381b90c62263a14ac2db032a0a5462c836707220c4c41a8841200a1ec48d2801b24fe0c6c1d543138a9641444fb42db832a0a543e48c590a02006c1e9836313f906563e48195052a0b6c00d8557031e141418983830312042c510854b0d9a184441a883b200a1f8426184c1079e145c79987b48627155c16d801b24fe0e441b38573062614cc22c80d705a20c6c811833886270c4c4f1926b13d90c4e2a586cd23f61c0c189926b13b90b6e1c88367058a469416d884f0706175c3d884e313da163c502419594520a542b985550e86425c8b385850a16100c1c7868b019a1e640ca83cf1c850e3e2aa871502f20afc82c840108d613cc85a4295931a0a5462c839106821ef42a5850d08bd0d063a186e68673152c922905113b50a564c683390a8a0e4414a838f0f790a562ab81770e2a1d0c84b834120b21e7c92389072596042c14a86c50fba006c2b8858522ce04f485f86a109662b9a22fc1af135d0e3e2a5898d0d9a1844162883b107a006c3f087d50a0a2b9c1e784bd0986146c0858fff015a124422f4339835e26ea16dc391234a211c41b8611248a278a115ca0b144a08ac51387c505b60ce41d389ea85b71f141c782db06720e9450143398ae640740cd85f30f910b6e189873b109e1ec4425879b10921e94377882906720cdc94185b705b51a2e0dc899e845728943e28a271416285c3e689e106ce30ec41e875f0f2a18dc24b868b016a4a34115820f139d1f365148a0b05020fac3e4c1b913391f1e366902e8f8b282c0d789b88f7b28440d789c08e1315d438447bb8a9618dc2cf80e910351ee650186f714450d1e50a808b13b108761a3821d1e751ede14482c88cc705dc1cf83bb259634e433182728f6b26d42718a008ed70ccc3b583308f5f180c4e546e3932e283408a89f283d707ac18f86e28f5b280c1898a0a8e071c0c4f44799816a02cc4c847378cce27aa0b9c7990f4a05ca36bc0ad045318e40a191610451156e2ad86d7252d12e63768736896b1d1425c84b48d3b0dd434e418d8586063225ac3870ac605dc38a83a1096a4b4c2008f3b20b20cbc8a180a124451eae19491ae8f533d441058f7e8f1f08743b546f1a26a4b9c09646458de219123c5d0b3120d1d9e3b387f68ec30afc89a879e88cb1d8424a913b037e1e2c0e181bb0ad2282c4ce841f08ca28a23c5c11913c11e1613c8a848f0718ec5ee4781837e26e23b7cac30c7a2c023b5c3a321f91da631b8a48863b07ac18e86e28ecf1d7c8c04761837e285a3acc1b1037e26da3aac57714611d4e3cf871506f205dc1ce85130d962dca3a8c1b113551d2e0dd89908e7306ec4d347378ad2190439c47358c763f3a0b9c31502e51ca605a8a3888c7118c22847278c6e18ec5624723931e274408a89c48e2702cc05a8a628bcb0e644d644638c560d8217dc54b08c5019603282fa8a270e74289443d874a10f21b2c06b104108ae1b2822a8b4f16bc2d342fb8bca0bea37ac40b0de9073e0bb81ce8e1704445ce4709829a066a383c66717ad1c0e18989e68e030e7434e46ff87be112a148c39d05211bee3688afa8de7147c8da461b8b1a186a375c0030cc319846ed82031ea11986106923e8b3316643308de704163d62374c0030dd2083c1008f5c8dd33dfc1028f508dcb0cfc370c3a10aea05e40cd82d9014e13ca36dc58923411b2e0bd908a8a83150429f8a1e8d9303544dc452f97722ed41e78bb28a431484297402589360092363d27f14e91b0e0628657090d1ade1c181888c8f380c703867f1c0918a6323877f0d21137631480a708a10c6e18d84dd0d6d0c6e26e831a8d7f05440a4802686370c9418d89f08d6f27fc1908b968d272f6c5cf86cd17390f6e1a783da8cab0a2418446498caa192405746618cc216622cbcfa706be1afc7ce44b38b2e1ba200ec01d096639d21a7c0b90d6d06b603886c2830b125450b4147869e485c0d641278aea0e9c806819b028e073208cc1b1037e26e40bc857524fe1a4c1c19001024e0e9c10b900d0336035c25f814d017e) (ReplayFast.packedGroup 6 0x122c25e801b06f24b041cf8177052e0db42028275145e000c510855d240e0ae410e8f3b1a724b2c295914306c22bfc17182f30cc209cc4eb925d139900ce0df8e850eaa0574019900120ba1b5c3a8415d84ea146a019c71b0065023e012913d037e27ac0479139097a150c00d408f83620572012c1bf004a023c39c8025011e06c40df8577150a1a9413c837b0e8a266c10c815d04f603343a587991e421cbc338408f811e15dc3cf913d0d4a1d142f84025804a023e0df8a28804b06fc4ce913d004a44ec25e801b20b20abc04782bf0f3e0dec2bb8399023a15240e683bf0dfa1bb4213835d19ca09621ccc39f02761e7c1bd87150ec22dcc2b39142855f00941cf808f0276158c15f879f20b205dc1bd8715036206fc2b4857708ca34e4965910d043a006c1b082af241a0e641df84a905ee124e376835c87331d543ac89ab135214fc2494025837e44ec25e89eb037e289c3cf8577004a18bc12cd0b30d21046603b807b2285023e13a81190036416405c9001057e1e7c0df84b918160b7407189eb0aee12a40df915d0d2e212c3cd875f011e287429f8398811f199c0128e070d1218bc07685ff047a0ee412c8f810c06023c00144b9837e45740d887550eb226b4333853f097117c6232878a877b0ef44128827200a1e74921873c8a930de42a4456784c21b2a186c30d0be109ae190826a880b159c20246d5820604b2364c13b13ed146e09d81b1135d00ce23286c90a364574019801a8d9306c44e043939722035457c434d87260d32359c6ed14f11aa603681548d433a6c1078e8e8d3b45ac6b181868af31b8c38584b3821e044c5414399837e45741cc8465037e12cc2bc87f3200a46a439e415d843205744d7469b8e0e2e12019c56700651a2e376869a898b151c262431386ea0c4a2c8c5470f8d0e4e9a9868a84ab0e4c12a44bd86f212f22a0c56b24e112ee1bc84ba8a3715040ca45178a2e2df210cc2970a3502f605e821888e711cc2c846998dc20fd2345c3550d3100760bd801c8ce3074471c45198a322b22331c31f04d518c631e878288b71f443ef845a8b672b540e88ab8898b1b4c84690e309890c4614383110ee915365b1863716cd150e8b985b3108d14f6143830d20f104ee09d85430a7a14fc318854d0cc631640df81b11375198e09d85430a7a14fc318854d218518c60df899b18b228622a6c13b0a86153462c855b837e26722a6c13b0a9a0a5c28d819f233d153629e8543037e267a09dc13b227d152e0cd854b0a9904ee09d913b18b20dd425e919e827704ec14b82790a3504ee14b851b0aee198c09d8289065218c42ad85088cc744ec93f813b837e122c09d81bb132918c61cf86310d39124e31d84930ece15e2320c6a90d62491a31fc6cd150518ce3948ce1157918c695e874e8c4741a480145eb82fa1e3a2c7c4d10b1d00be01781d48bcb3ff433845b7a1da1e9a2c7d1cf09a60b1a2a6c1970336453c878454ba1e2012c379453386ca4b0a1e1c3251659067e1d383c3045a073495d819e8a4f26cc4dd82c5138114761ba87008a3706c40ae87808a33199c57b4255842a095228bc15d03622b220c8c191034114361c0873289374bcc24d415d82ba06fc4f544e78b2a3a02272c0b301622d6a261c6cd14d912d635284b482bb05740df89f685bb0b7489791428937029401344958dda1aca0c2c6cd14b105760dd81c3037e44f40c2856909860574232899b134214fc24a864122e505762b486a5134a00940ae849b0c5e213496387cf249a267a261c57718b2107c28444c1863248b20c2d13d06ea06fc0c28465097626720c2c01b133a13042a0856922e621343e781850af1130662c801b07321584337810b14420f1451444bd88ca12ee2b0915707da062a1d4d00104fd0c961d483250f5912ce2b38a2284330864848446b8e9e4b2222fc6cf0e1e209441387e5106e139a201c20b1ce1084e1098dc71e8a082c7924401868a45e21e9cddf02d63ae2109c213040a08446e942139ec6080c708420787a6081c10482131ba1081e7b082071c1d0f4e7c58ddf04163d521d5c07b02a90e3e4fd8f9886e703fc87c436785861e7a19cc34509750cde19b817102ce36d219bcde102ca3b9a189c32905123cb4309929d0bd6077214ac3370ec509ae3768fb922e508e693e90ac832b28940ca8a17052a09ac13d823905f628a413c89eb24d6278217dc7ef0e2a09e42aa86e484d7285c11c829504d60b7c93f8a29144e18dc4ce8c75016620d441e8a03072e1bbc80287d50e7a146417d4295942e0a4411c82950e92140413c850501c22b9c2af83511d320f3c5104295852a0a4216dc1a3133909ae2b8826b07210a5650b82390a0208e414a874722ba289c5108a290a8a1b3431b871d107a1d7c16d42958aae15c42c2826b8a0a129a11cca1704d60ea411c854d04f609e44f5836713c108e611c8485145108e6148826b047209e416f801b18b20ce413d831305290d4636489ea867309ac11c8a290e921b9a11cc26b075208e42a6833906a2288413d8373251604c42b586ed205a417c7f9435184d608e41488339875215347b3827905be042c18983c514410c4e1cd85e4847308e45148485052326740d189b8847328a416f826b04f2038400d8cc3212e248411c87530dfa1bb40ad86a906b909ae50b8a2704d60a445148637133a)) (q (ReplayFast.packedGroup 6 0x540f1922f03ee0b040118bfc814f029c2644145874a32e40cd8145028d14ee376853a822b2aac08a8a368d2304d409b8ad68d131b44550468782ca368a339c58d261519be36786d117fd087e202821e8ccf139c8c2466182d6059475846539b4e057c6dd44b38af212cc53444bb9752043c25d464d837a1a4a325c57f09e5179604585e48c03028401345e58112199a27cc68701ee1e5a0f3c72f03ce074471a42558e0606cc34b417382e60952157c74f055d0a6632984f882df083414c816e8807100c6c98e87040639ea201c4031b1e08146c644038422100a2edcea104223a0a0d5c00322364c046e641a5834a290c0d58a808b4710d484c459f86fa1eda2cbc2c905120cc22b6c31d1d7a05ac6f3456789a60dca2b2c7a91bb5157620990de8ab710fc30c45179eae0814100435f8686454a072c5170b2e0d7c07245439b36367c20b8da08a471124814448b89160eba28bc5970a2e10642058df88a2f37b42098f9e88af48441f3901908ad1426291915e85f30be492844ff8b123d4a26bc5730722168c25344bb9752044c54f43f586420fd225acc6d0a2512a609d8f9a88bf0ee46ee441f8c06413a14ac31905290fd62b586ed08bd0a5637783970d9a1304325829510490fb620984191efa480c7b94315826a48ac3f6854085bf15c43a485530bb50b7629f81b303860b660098566838706a40e142c18ada004c326428b82f2098414581cc857306a40ca422b90560cf4115426b9dfe3dfc0b18eca84b3420c2f2425794c218e454a41bf8e4e2af431c8aee83631dbc57640d394ca1cd4549409b826a04dc56f403f836e1c8a012c359000e0b02009c01307ea0b7c012809b007e06fc16c409b804a004c25d81950aea0ae41d0841f24fe0b7c1bc809b01a60eec0d886010cbe0f4c1f684a90d220204114c0f31c9506fe06b8542836309e435686a70ab61c3438e84ef0cc218f410340d386160ee412b82790e0e1c3438084d70e39026e01282df04ea150a01fc041007e4b62040cd8501ee3812012c01307ea034c20f84bb05be1c2c0ae859f0ad209ec935866e80270b7c29f83a1004a006c009809b15fe348c2b2813105be02040d840b7856e1a7204dc2df0a7e004c0d8801b026e0e840cd856505be020637b84ff0eae21243f4902d0aba31640df40258026006c16f83792582009429f81b104521bdc18a808700eb1bf46f2402584f20b7c1dc82568027004c13c801304f60b7c00d809b002612d48a183a10336147c82d809f01be01d40d080b70aca042c04087290d921c7401286888103020428b870f0e1a0da437683210d9e0ef2040c53f02ba06fc012c6cf04d5004e16f8259200219bc04d91430742066c00982df004a159406980810a85004e04d91430742066c28f905b013e02dc02381cd04c2004a12cc09b22860e840cd851f20b6027c05b804706f234e412c81cd042e004a12cc2df0742066c1bc91430a3e34e482d92f305b9052e70381651e05026e1bc814b241a0de41d0801b029605dc04d8c270a56147c82d9157008e0944050836105c60eec17b8cb905f205141a78673032a0b7c365825904de420c13980250dda38740b88f9484b305140a5867305be026c1bc8c270a3e416c1a7852b22ae011c12880a1197205dc17c83a106c20b8c1dd86cb0a12096430046cb8d5a45ac5fe82288a130de41d0801b02ee026c613852b0a3e416c8ab804704a202841b082f707a10f4e1e9817102da368a04dc14b01360b7c284401387420de40bb86cb184e066c082801306c214948ab46cb87420de428f852b0d96455a16ec0c504ae02e41d080bf032a0d3c90b851f22ae12a434882dd077209d407180251f050b761d0870902e209d4071802505ba381a348d1370ad1189e34883870c4e4162012c02525d506560128194806f009401b43f3804a0fca300c0250c011ce60128a0e8e5300944f2471d804a2d6238cc02515951c3e01289ee8e1b00945ca470b804a2fa2383c02517011c0e0128a7a8e0300945c946fb804a2912372c02515d51b860128adc8daf009456946c9804a2d7234bc025140d1a260128b7a8ce30094560466f804a2dd2333c02513a919860128b0e8c9b009455a45f1804a2a422bbc02514dd15b60128a5a893b009424e4569804a2fe22b3c025153115760128bf48ab700945c54549804a299a2a1c025171d14fe0128a248a7b083c1048f2484033d8c7a282011f19146e03d806d089512f62c1844a8973035c128448b8a0e3892232c09f11f1109e2b9901d0e7e0922202c7170e3202ba059c0b3149602d452a40b3816202cc582436b8aae19ba0ebc1d706d50e6603b9190871f0e3c56886cd15a90e3e36786fa861b028c0654257804a095a179c4771d450abe01286dd071d08a60128b4c843308645a986cf1635086636686d11639070e0128af4838315b418586ed0736494a0dfc025174d06ee85a819b068634e20d8c025178505760128bfa828700940e0413b804a2f1a08ec1390dee39b2047c7430c9900ce5ea8025838606ec2ad8025011e44f413c81bf02ba400409d89f702ba4174056837907b200cc24584bd003610140d882190a9204741df81310286275c29e8bc48287050c11488352416271a10cca2b045227420d8c37907b240044f189c30a9204744ee830d077d05760ae82750d91057601985770952) (ReplayFast.packedGroup 6 0x4e46c182b11aee08ac10292b71af10ac68e781db06820ac46bd447b815a295c23cc1b3032911ae3f782790ed90d066be82e10d5e12946c18209078a0d046bc42e19afa360422a8d850d46360c072820905c235e21a0c2e11afd08ae6bd820f1b05070e056819502b706cc0d48a428273021c0ca40ad832a02b400981c2815b0de400982fb04f609e43a48f671986155c08580ad218e056c79d8195014206a455980870272006c009827b157e08ac3768af9068219043a986fd06b904e62ab850124821414578848f077604e2231c1b30352290217dc19505f606cc54642fb802606a457442218b36088209cc3cf05f604e43e5445b8a020862225c6150509019630f8064884f109c51b4425884a0eec0d18427835e2942212c3bb155e06e451b44218c7e2f6220ec3bb083e2ada204c4090c15106e20491c48833102488244178812127217dc42505f5105630382fa8827106c17d408b81160bea042c08505f5104624882fa881f126417d440d88320bea205c41705f50ffe20a82fa87e3104c17d43ed88220bea1eac40f05f50f1620682fa8787102c17d43c1883a0bea1ddc60905f50d361ab834c800310440004191865206421cdc6610ca50dc60908426843b085c10e436989661b8a0bfc17f0af100b6208802c828710840a1436786ce050a012c34b004900b6102802c8583155c7ff804110710abe1578e9b01da380a157c0f921f5007e833801f0e5905ee0bd85530a7215cc87642a5837a1a6a113c4630a7105d655980d51619022604482fa8273151422d411d832a04742518a271986065408e84791242127c17d82272002004c4dc89e1145215bc31c8f33103e19aa08ec11d0272141417d84990272065428282fb0ae20da4280811d200227845148a210c0618e42a3850e8273089c00d86f700260b340ab86fd137204e47828757109a1ddc0788174823b004c08e835104f2289a08ec0131372089c16681950026155c51382790bba038400d81570dfa0472113c1bf198606548008f67015a042c50189e1073a089c514874700ce4b4c36289f7054a273a113c01313720e6c2b781952002278408583710c721e444f589cf044e27dc09181e90652288423d83c502a2006a0e0c3c50b221b342a383350fc2460a0dfc1950026155c1bc8a270e92177435289b91406147400d8a29073a27dc1dd86cf038106c60df81b0854709e4070429389ca0b02073c0e7089649cc71341cf82ee05e40d2415580da474480f8154839b49f4842419f8bf617bc072413b8c320392067c2fb05463ce42984001893a0fcc3ec8001019d035e75d816b1bc502d636e81b704323aea011c279004615cc8a040238276008c23884810ca20e9c806819b0c6a036400885a0804709e4011819f0ae602d41d3819b04ee036205ac19f0ae6008c06b8f37016a0bec250850722ce0ffc0e786dd20ee10d4219832d0636162463e8bfd04323e1407c8de2833f008c33e83310781008e05a82fb0a0a09e433e80230e3602d417d8331062e2a140cf8503055d035e09d80b505f612841d383c307da0f541f885730aa6407428391670dfa066c06b81cd06ca00441498277018d0a4e1d3819b020e02d417d84a102f2073c0c486dd06960a4c31a847d089a0394306860f015d0f561d3801304ea0f521f8c67d0783008c38d83c087db04ec05a82fb09420e9c198801304ee0f5606c854a878704ec05a82fb09420e9c06080c30ab2152a1e0c739078504ee05a82fb024e0304282878481b32bfc2ac80c6816b036405a83a70781036613c8331062e102404c813b09461ac42f28de6816b09e419883170dfa02d425186b1095102d613c8409013202d406c9087062e0cc409dc13b0d5a379c1f68f8883fb03dc6bf41978d6606e424a413b83fa15741ea8f74816b102433e83a7016a4074011871b04f204ec37e874f1d5603b40cb83f11c450f0e09d846a862f0f0c1938323062e27fa225c0ef01d635ea1b3c3810e861cca046c08d05f5039622580e505f5050e38d8367004619f42428143002645421b3c367090b0b74572436785120e0438a84850bd6126c95c836722a1126e0bc8715090a1efc1c08cb906522a142b1879f02863a4410e4485874a05e41448715090a0ca4542879f0576189a242c485057e4542242c715070232e41d28485201a065c28f82510142062c8a84485977e126a1e7c3cf05f506361bf818c87ab10742098f76877b131c290439786421bb42b583bc85b30e5c16c42fb85f62a2c0d98a1286d31d1c38f839085f70bec573801317950c661329044861f0a0c2eb828485f706f450942d986321bbc2609253104e144493742c18e2629aa151c54305463b0420e8ec28547106c20c8eca85170a2c1308cb90ab10a1e2b981790aaa1c54945848512420bec3a385850c9611a426b42558a020f9a112c20503a608943be88110b5507de1dc879283230a241ce819083cf0dd43d541e38aae3ffc0c490bf00d606720aec66f1751051e0a38194804714fc0118146815302a41b04147837a00ca05ac57507a9008e2b480230e8a0572011c15d035215a4011827b06f609e435281b3028e004c12a85770a92298c06685f1016a0b0427781e6828f19c437d86d70dc21b9438c8215016a0da492389070f3e0a1c187862f0d8a042c151402384f606cc13c82d90df6241c327879f24b6)))) (q (q (q (ReplayFast.packedGroup 6 0x155c0ca8013049212fc69c80a7030604841958333017200cc2ab869d0026141c13e86dd063a099c06b8bfd04310cae01980b90026111414286ad0b7d04861248121006602e400991f9205216fa124c0b90066004c22c827c824302e401981bb017e155c0ca80131a72029c0c192fd049204841998dd702d63ad2124c19500260c720ddc5570ae606ea090c033017e0f340908013028f0ccc2414121806602fc00985830666379c2098f8e814f00cc05f855701721a742b980130e563ffc1f7834301fe051c180832b014e048413e828504ce1abc25182a3106606541a28371003209241e7839286e30ccc1b84393837a2caa1b8cdd71eda0ffc7b84345863a0652124c1bd165d029e395834b068615cc2ab83ef1ffe05e412480a710710cae2c180328603429c2668370828f00cc7ff80ff0e560d0c1a285730aae0fbc82c80bf0172004c2df8141028e0c0495580e4860309f4133840706660c020fcc4870d4e0a120a3c32b06361e4a05fc0bf00da10c44108ffe817f15cc85a819b00d60d0c9064033806606f429f4033802600ca05cc0132002051c2609001032a06f48008195010e1e3405c80bf0706155c0c480130ae612cc2eb84e320020cc418b823d03f2379424a814d0a0a140485a8da9127a49946eb83931b9507e637e81f90c3614148ad8bfc8983004c8008195037a2cb2259c36508620662258c1b3037a29fa254c5530d6912968db84188943103c2088bea81a7034c0d181b088f711ec703449d8fde0674258874c8937126c7d4447b88f63eaa24dcfbf07aa381224ccf0102ca3812248c49107860fc46f744919f4210346fd44898b2e0cca240c4811bce3e241f883c11efa480c7c744859b420fb46ce4483890a120c206840b1bb912167b78ddb08263dfa241cdd707823dc2240cde71ee610347c4447b87aa10347e0446b87aa3bda22acfd5081a383a211c40b082638121dfca630c7a29fa1c9c2d70a5d0dbe3448a7286a3386c7e883d51f7502a60548538803f16542c4826f003d095e8f990a281a7034c531863b04ad0d061a0816b02be36ca1a0c6871d590cf608881131475043e550810f063f2eb40888a7286230f146ec42fb87ea057c1cb40b180ae14fc08e80b125160a42058c53f14460c4405889e105f620d4802827522e627aa17dc28714520ddc08e899d0a9e15cc3f790511fe227dc510850704ea001417d833f028902c61438a29023a2674513836f023a26740588a27050e28a441a883d200a1e54411833d23490c4608e829085f7055c57f83a10ae6348a170c19520020b8413a82b085c3038c0708351218a1cdc75342df88ce136216dc43508662ff2158c19520022632151c057094a12840a3429d837a0652093c277077e049c31040b589962fba04fc12b0169008e04f80df0046037213dc5ad1e3909e62c18e14845710741dd841f0346297210acdf3078637fa0e8cfad1f860f5470541c3893e06520c2c0e101be01cc94541758016489a0b9c2e90565048e3398622811b0c9c30c83bb011a377206acfef1fc61a0c7fc405781aa015c0d482da81ab015c050c1bf05b9015e050805705ba108c352827901aa0e4c0ba8f6702160b7c00d81230a16316456741238a0e070457840d580ae0b74211874904f609e40ba811d05460b7c00d80d5249e0e740ab817302462afa0b9cac7155204dc94c412395ae04dc37b81731565035602b86a505ba108c57c82dd0142015c211874901aa147456740d580ae1a9416e817505be006c3a4842305463d9c197812301aa2bc20bac05705ba108c4dc81b31485035636686ed1d523aac5d591d4815b473c8c78cd70f4102860c282dd037e09e413d805705ba108c0c2874909460a5c15082df0386035407080ad0d4a028428386788143015c16e855309461d240ba85850a5a09e413d8423030a0a5c15082df0386035407086a50a120f2419783b3015a026428581d1090612241f080c701420854460829d06ba100c3b2421581aa0a5c33385c122b60d7436787650116365a0e8c09904f6015c16e84a305be02b435286a3042a039433a847f03a1085604c829722ee421c273912103a31b3c27c417580ae0b74211827901c20b740c281750346295c0dfc1a9023905d613c827b00ae0b742118185037e03543a4831f1d29035606a817503a22d5a0dfc05705ba0b7c02b82dd094609ec14b82a1037d070e0708138837f015c16e84a308460a8c09c4185815a015c13d82dd09460a5c150842304f20b7c00d80e102721b3c0c28aa70cc62aea0c2c1d1156504e600182b501f203c46c640ad815a015c16e84230d4a09e433e82df00360e4c57c81a3062206fc54e40ad80ae09ec16e84a3052e0a8421186a504f206a416f8ab9158a03841c980870b660ad46c6405780ae02b48aa819480af070c13d82fb015a09e414382b10d7a154402b81950366298c5268a5f042a06145bb405783861d2415883c905f609ec05680cd0e2611ac1d08573242e4a2c3f7817904f204e46c084110a0a08ac6bb91cf1afa0d0422a8d7b01020ecc02b422b8e92070c17d82b104f602b4066871308d604e46c084110a0a0f2435e83a10ae6485c94587ef04f211ec1158793087e0b8223dc3a102f20ecc1718361014a2bf2158c2fb04f602b40668713038611ac94585730fde0e840bc82790d5e348c19f80a508f6) (ReplayFast.packedGroup 6 0x3d8474f82531fc9109621280570455011602280710859128e2e6878703dd112e225874c8147031c06680a308b105f60e1817d2075127e5e6849717ad100e93b8538840b06ac20180eb01de360c6bb82051af102a620f893e806f00dc054449d895202a20ddc1bb0151126e24e80a8892b464c05440b9817202a2047c08f015102b605680a8892319dc054445b88b602a20c2c18501510e161c280a889171694054411d823a02a2160c2c1015105560aa80a882f705ec054445f8f4202a222cd18f0151095612a80a883c7078c0544287850e02a221ec48b0151109e92080a8880f167405443ef8a1202a21b5c36b01510fae2af80a887230e4405443d98bae02a21e7c3eb01510f2626d80a88763138c05443ad8b7e02a21d5c43d01510e7e2f980a885df0bbc054439388b202a21c5c3c901510de67b380a886e34a2c054406780ce02a21aad2df01510d4e97180a8869f1fbc054434d924202a21a2c72b01510cae66180a8863b42d405443199ffe02a20cec19d01510c3e8b280a8860345a405442ffa0e202a217ec57101510b762be80a8857715ec05442b18a0202a2156c50501510aa62a880a8851b1d0c05442798ae602a2131c7490151096625180a884af127c05442498b0a02a2113c583015108762c080a8840315fc05441f98aae02a20f4c5550151070e2a980a8837f02a42a985e904b106be0d781bf1c16102c70941bf882610347ec41af9f6a37cc1e08fac83170fb41ff8e0a82e703fc0b980470c01062621381b91659030638a86dd04321a2c6b740118022030400280a90b06111c283849f032a04ac622816b1941030605480110b06001428284470a0e111424f81950182147437e8189188206cc359418980361bb40b58165193a095c65740c1832a14ac1a98c45018205c40b5819b242e341c65090a3057648a41788d74802302a40d78c590a4a06240c58005038602a42c183530e2a00142238445188a05940b88cb31a0e00448379229203a47d46ba41af815206bc2838004835f02a4292818b0312011c29583530e2a1b0489a8bf30336001424f86dd032a32b40d4838e834b14e426486d482870d3c0a1419fa34e02a20c9c0712321050e3c680a8827319a42dc8c30825b141c054410b86ea0b22080ce1b1fc20fc47e840d5878636b2054c2dd228100de7b380370026026430c841d1c2a142c2c184d3055e0ed407240a18136050c08e8057006e004c05080990c3206fc20e8db11c2a059c22f40a18136050c7b392591986004408e8037002606a402b8619083a09e4157409b8286141405081431986026c11e811d1ece042c0238057006e048400981770036141c0c980a90dba04b42fa838f020236dc61e91b3073a02da054c0a900ae050c04d8cc3047a141c0c98121003604747b3810b008e00dc009851d016e1bf40f4880b1006112422381f9027102a602b81430136330c11e8507032602841189001023a3d9c08580470aae04841bc801302ee0ec41dc85830afa035405481a481ab006c05b86fd01a902a627480a903420a34405819e832740047b38cc3008e004c2f980ff02aa055c89a83ab062602a425e851c8137050c08e81a90135048e813834c813705dc0098379024200dc0a18cc31ece155c0c9809b0a0e048c19483b90dba17d41c78e2082470e7402b8ed50afa069427482890245026e0c9801302ae048400d8143023a3d9c08585070dfa026c1dc80b7035d07a63768db8835f06a406ac64515ad02de09b813515c2070456c409b8326050c37e805704fe0e7c0098157003604747b38cc3008e155c1bc8177249e02dc19782a903d24b2c24f83c9056609941308263027206bc69581f901361bb406a41f983f23c1c37e8201040a1a2c0788e6c840303c473541f99dbe03c473341e9865e0e7c01b837902ee48340f4821d05661bb462041938a0a050a01bc121032600da0ebc0772111064e0c9811c835f141c1dc83ad079206bc87680e1025a098415941af8dfa124c00d41a5808e04b437891350206040417f9353241214e413291b30c563cd20c9c0870026060e0d48ab282ff2aac55c836d0d9e0e5a0a1c121006f015c01b4121823e015c090817f24d2050c197924e82ff1e7c2b183790e62135402b9059248e171438a81770a3a1d4c36f82ad04fe0d5413183d70d760c62093c1a90a310486605811f8e8e0b7205dc0bb0a7a0802060c1a50329023e28285070036047c0ca808f0e861434060411f944202c400d811f0562149c9158847106e06bc508928f13bd047e058801b0dda15ac2b9811f142207040858121106a40143f2873d0a820e2c8cb4121a11a3fc44f9836b132d047e00d82c51451030626f80b10a0e03048b385731319030626f80b10182283451689f903ae267a060c4df016212bc08f80c113e628440bf819281830b14060411f89be02c44d382c5132d03063ad89fc8177145c79740b98aa2141c26984c709a23722054c28906520dd46e181e6814f02a41134033837a2b8a011c033014e40040098561004606241ec872b01760bf413e4023814e15cc1a1819d242e02e406084db0046048205cc0a70172128c09040b986fe029c85e83430ae6066c07f83012002004c0fc85be814f00cc053837f0e560dac08d8013023e16740908127017209f2090c013061d02fe248849a814f02e401981bb017e)) (q (ReplayFast.packedGroup 6 0x36c34a839a81670ac404980b1025a026415d8011016619ec0448c428167024c02b80c88127134c26384d1025a02641548093057602cc06683af01720ccc198848918b2167c1a4813b08d200540ca80fb837a06cc1df8a88819b024c00882bb09a611dc33d90bd036902e6269812d0132065405c856c819304b425340b38576131c26882a91062125439892910692003493b813a810b0ccc0424093825a024c19981eb01321202049c12d0132024c19883170901024e05983e10126134c2688289019a0b2406485e1239e001c14192490f7e14dc85540c9a39e194406440cd825a02641a180cd01b7036c20180fb07e2385206dcfdb1f8a0ffc70640cd856204b44798a710d2a1952059c0930562134c268812d013206541d780db06660cc4244859f06fe03340448d8b0166006470a8e0d11e603ee1f6840281b704b404c80da817f376c6ec83ed1bb9024e15884d309a204b404c85c10c2e456c2f780bf075e458c04980db81720212049c2a906621224200809304f2092205fc12d0c32170430b85e922b617bc15884d309a20f8435180bf06660cc406484891b7a2f242cf840104fa09cc25c85b681930aa49248491049102fe09684d109a6026405f80c9090208ec0289221062d032604c82c7010902fe09680990b1e02160f5848081071bcc040c1c30491017625e8dda80b705ac0b88eb680b3035c0b68da4806b0f74187401580b6016400a8035017e020c04083f11a7e021416e805d0451021601a80150201020602d8015006a03e47df405d8096458c78e83bd08f9016e02d8e1b002a00d461a8059017e020c16e8081009609ea02dc015006a02fc02c85e3032a458c40b82b100360d041e9855905e20f4202cc035002a01646fd8e0507da383a02cc05907820fc47e340599faa0ffc7df4035802a00d402c81cf00b6065423b805d01e6391a02ec3ff01e63942015c201057600aa02dc2010576020c0b5805b005724f4269847708ce00ac09d405b9da20ffc7644059802a08dc01a80f30876089c72e4035844e386a015c04f020620e485040158056005401a82271c36104c1138fe8806b0054015842308a90056814839505fa17b4165908f0106161c01a84eb0492186401a801502760964228858b0c2d00d60fc81c3019100ae07d8035027e0164840814102ea3d840e3805b0056021402e820705d6173c92482b11da239448bb8695076a3b647fb85d31e123a7c129811705ae03f404e84a2805742047b08083262629c4784811705ae036c3c387890ef645c40e684df05fa13ac158922508fa0bac7688e511e862c1c01585a90b12075484282970d81073604182331faa0ed40778e9e82eb05040b0c395211e002c1588f1c828300d47d880fb042a00d47d885ed05963a5c02c80ef1f5103ee01a81411f62486407d414187d2095400590850b120ac41f2413f9a96345c2e082d481f712bc0ca4059806a37bc9018e0e806b01646f780fb09ee00d449e8341032900d607d82b105d637142d884f71b6613d408b84eb05fa30d42ff808308fa361484080351ba2017406d87870ef6075414b87051c2e46f40e640fb82ea13442598e1680b30f041e2805901f60fa4041823302ea134c766816126263c0207dc0590782020c27b80fb0466126207dc93d068101661e08083032a08cc25b84df056213d427b82eb022e3c0400191a3210201642d882111ebe0b5c06d87870f121dec8b881d5244a04fc14b8ecd01f6050225bc083032a08cc0ba84d11fba12ce538934882eb421c8bb858902e908ce10082bb08ce08cc09d84eb210e45dc00b84b6878b0f047d482271f75073e0e78fb11bde0ffc7d041cf839e104c1e28dfa895f3bc40b28dee890b12146cf40cb855205dc35b8f1f08fa032a21ec09905e70bcc21e818b831637fc1e08fc288d312bc948443d844e3f4c11383ff1c450bce7e580991c260f541f88fb51fb208040b2816b1e163b4c2b384d3009e03fc1798838812b11a404a421584b218620e8c1d1042a10341f88fa2885b0ffc1f68d9e88073f341e08e0086a30ccc32a833084df0aa40e18ea2846f089c1a8423385520aec263813a839f3f1c1ea8e0e825f07a40974147844e033e0678fcd1f4a104c70040cf819e0f141ff8df4827714e4008c34b0021033e70a83d51f6d02a677a83c31e0d00760f58146801f0074989800f003a433c3539035044e04ea007c6a7003a089c007811f0db6186489184a12182039449e83b9032a02a4259400f81321a9c00e8227001e3994989813a801f02640ca800b0d4e007416e821d044e00142168233001e073c072848309ee05b406741cf800a087416e8195039e00346df84c7080508ce3cf86b70cbd003e0ca81cf0016263425f800f00a636fc2e384c7056214e42ac82e30c4a0e9432e865904661852007c00b001e10f4072912309ee4a6c13782e3074a08da25fc245019912f60b68d9e89673b2c0b68f7e895f003493b401d8d4e0072254cdaf1b56102c6d843db8336263200ec1950c320b7400e821d044e001404c80e5127a36fc81a8c89098e0034201401d94e2089c00e801b07d242641ca86ed035d0076002821d05ba01dc1588195003a00540389277027a05dc8f98c88803b0b7410e8005210a164c36d826f003a047c1ed898c80ef05e418e819b00ee0ed41d3907f027910b634f861884a7) (ReplayFast.packedGroup 6 0x33462c81bd173505d6367836d05f505be1318061029205340b5c1bd02a306cc540414d94160b1451087c918b20d8c4fb414980c2098c0a48a2314160ac451086cd0c2220ec3ae814d24fe1f120a6c325245a280a0a4c06104c6006c15881bd17a21b340a4927f176e0a540af82d88293098c8934061851a098c51481bd17b1013e30c80ce805707e40bb802b009e067c35b818700c206720a0c4a700670a8c12c8195011200ca02ac1e300824964870831c80670a8c04c82a301261ac402b803324fe0cc418b8de68067015c02a82590066065202ac259057100f60a08efb0bb216c407c8db908823bcc01e80550b4e10242678453100e2014718877b21ae35740f28223230e39b202ac14101f236e42208ef31df600f437a81170b6219f43418f1b1e260b740a48e6d03ca1f0434790650ef63c5c02a841a829303448fe4141885e10d478280f91b7104fe1ac834b04e20b2209dc2b3025503de07b8e4f1b11043e0e184870d4e092207bc0f701e6382a07ec6ad049102ce0ca810f0166125c0d980fd00262a6a087c0b3032a125c0d48af6816702cc15c8ae881670a7424f801308f22a32010c0b300410406662802a81fb06f45eb40fb8f92282a06acf0708163c32066c1bd17a100860108dac816702cc77c83c11ded013e025804f0631007600e8eef08d636ba00ec01d07e2103477640cb825643e41ba918a815302a477e40bf8742055a045c1a9036643143b48a4080eb038c03a4083863e0a5c089810e80eb049c19b405d84ea038201fc619087e186412b803f0c32095c1228082807f0fbc17f4037817e00dc7ba83c11eed00de1ff83f11efd00866d883ed1b5d000e007803700ea024c17e81510292017400181f9000a0fac01083188007022c01b916d012613dc007807502a2052402e80c9029e0bac001818903ce00fa001c4f702a2052402e80c9029e0bac00180cb029e0bac207898d03ce015c25d40cb881e289c02b898c8117022c065405d927a159c0ff804f0586118402e40cb8112273a001ce03000606ac10782ed017d032624280c91d8e0fc47654021809611bc9138c5f0b1a008202ed2110939016e02d805c8193121421683c11d8902e60c58fd91c260fc47e54075806e45b404984f701b6024c27682fd000a01d401b916d001e087405c83e702fa053479887a3084a0aba05cc21d012613dc0028075006e45b4007917f02f213cc17280cd009e0bf417583cd017203241c8834f0742015c06540cd88da36fa065c0cd01961e4a066c4850112022c1a389d1098a2712065c16d032a289c601840f04da000c0b78646817305e402782eb1fce0b1c1e383e30172032618b879281730e441d083751ce5024e007850a80f3099c1c94075806e003c137804b1d46196c23792270b1a39e4002807500f211f413c815680f305e40ab4075801e489c17584f302f20d5c0bb8349198a317c22b82c900f20cbc2fc845b084a353a01bd0c12626039200ec0d51b55003e158812d003a02c40d4800f00ae00da007c2b1003a02c409680890126003c04c807502ce015c30c80b9044e032498980ce8193015c30c8371084a36c205cc00f025a026407e80c9095101d6158801d016206cc0d4812d0112024c007809900ea02e407e83951fee06ba05cc227019604b451b83bb0132385203ac2b1003a02c409680890126026405c8074819313f40d740b9825a0ac40588089001e026498980cd01720bcc8d880c8819b0ac409680b10112032a00ec093025a026415880cd011206cc0de801d01f626345288075064e0eec90780b881f7007411380cd025a022404c8c59066607ac6f3401d825a03340448093001e026415880fd01f6316419981eb003a3d6c6f240fb819a06f40d9812d0112024c04c82b1131a294403a83270776211405c40cd8562006c049800f025a02640ca80fb019a0c2c0f5831718b20a244c6817904f20e940cd909f01fa004412c87fe81fb003c0968099056203947ad81d081f706542ff841f0776289c4e482590372007462c898e819b15ac3888825200a48dc50540cb825a026415886191eb6098c711407584f20dc40cd83a506620c5c03a40c98622375a05cce1323623772049c2b10dda006a007c12d01320ac426384d301260b74002800f04c602e41f0817d019603244c683ab06620c5c0cb807481930224045898f0372272205cc12d032a022426384d301260b7409680050192003c0ca82630172104425840c9855205dc78f86b70a72012c18640b9825a026400780930d4e00541d78195051a098c11384d309a20174199833118b2167c07d400f825a024c002822705ba134c26384d101320ac41548619017206541d784a1001e000c044805d1c0638246cf8c2b035206cc0de829f02be14e420e8daf0046126c03984dd05c6191c543810b175102e609680c90172022404587af144d02e6064809305ba131c269812d000a05f41f080cb0c32089c15880cd01723922066c179192a26340b580b08193024c16e84c709a604b4002817d07c2032c30c8227013203246178e03017203dc6c140c981260b7426384d3025a00140be83e101961864158822709a20264115817901720cec24d83b5090a03246c081810776295a064c3ed03f902e626382a90a7216b488f40b387e20ffc77f409381660ac404984d3025a015c05880990c32))) (q (q (ReplayFast.packedGroup 6 0xc5c12b80090016017c6ec8f751ef6018c0438a2680c71a0c3408f771ef208fc46b8f2904063d3a02fc3170012014c043825701f2289c18b8a030c0a3dfc40c86ef1f0d014e142828304ae114c6ed8de10bbe012420c87c30fb6105c3408ddf0302379a024c06900c6372c1338d908013012404c92d500121db4156815506390126030802300120ea40ad80b1050500a6306860f00e9008e156809880130264156800907260264224804506ca026440183df08be14d4035922f025a14cc048826104da099c00483a7004609e40bc8053001605bc87a83ef021e00a42fe90a9071a0a6405d874d022206cc058402985ee478c1b082c7076e090c1fb838880131d0496a86a900a6026402284530892110402480b1011e01bc4058091104248bc01482b5038a45d402f86a104d6083c75b8e3d1dca3dbc04e80090f664afa02fc0b10016006c05180eb00be083c73181631cd5017e7498e8b1cd2017c74640a38146083c7158e3b09c23902051ce551c5a1384722408f809209d402b80450132112496a86a900a6023c17a86e901460c148a483390245028e058832704b603ac0668e2a8093028c02480c51319028e00792d505822632029c099008a070c220805304ea020429482ff011f02849534053808a0264220808d06620ccc0298048811b14dc0a9845880a7085c13b828907464094225838a80930184142404584ae026200bc4430131002e00584290016005c024804504ae0bfc86a85290a6a014c2fd825703860b6c040833106660a143df828280a7002c00b82ff0a520c3c024804504ae070c324805305b602041424053855a3cda024c00b0866002c214800b00ae005c022825703860bfc86a830f0a6a113c0e490130bee0fec21a8bfd066606345fe8331001e26341d2835104a2014c09d83d70409005e0568049014609f400580bf011a011412b81c3001e10a41568f3718f22ff4032833106660e8c144836701ba084c2e881090de6148400b817d07f60b4404781bd03661082084c25708520ab41d1828906ce03742e881cb1e6e070c23881c90bee0fec2dd8e7902e614e45e48279259e09ca06ecf370db22eac33990770a360c2205fc0a300920a12051c0a3015b01c441040a38016023402282ad1e6e2ff41dc82ad1e6e006203ac1c300e90236219800a80eb02bc7fe86430c2501260058433001610d402480450016095c0e182ad1e6e0914379807517fa03140618057131a0f24198407580ca2ff463c8081046209043b5828280cb04e412586650406338a022c045009310a40054045801601d4022808d0b120fe41fd804919ae095c03280151782028c0338057255d028e17f852904ae043c1424049a436095c18784590a42012414d844f03c2077c01382a7046a042417480bf06610236005825700ea011403280af0b920c3c1569077048e005415082b7033e4482032c1c300c901d612b81c30bda10ac2e180af00cb11347fe8cd708bd0116022800b04ae10d421482ad1e6e005400d80ad00ea0c3c0328c7d0046162433981d720ee146c18283170aca01ec07780870f723a4a03dc6ed1bc901d60058257085200540568529008a0a1466b810e808b002c214804480cb095c03d830e808b095c00a80ad089a14a402b8391255e0c3c02480a10145005611f823d061d002e0ce8d27008a005402b8065210e0ed48bb86950162002c1a7858903be09d403a4065831642040ce8d27002a31b4022800703864c4c09e837103ae019203dc049014501961b8805700ca04741158599044e0aba032c05701190056022819d1a4e062c02b83b901ba002c03d8119002a3b641589049032e077a00ac093008a0674693818b01ba002c2f08015091a046403d83b900ae420415883fd14e2053c2d4819704fe076c12782b70736289c20a8fef1e1a3d947f580651fd9065e80082e123e60e6a0a7c0af0436077a06ec3b900ae349c00381c3210e421417e8589243631f498984eb00ee05f406e839b144e105475080e91cad01160ce818b008a4204693814f14e24c4c18283170906089c2cc414f81260bf40ce800706620ccc0cb84fb029e05f44c6822d0d7d065e0ce833105624204538819b032e187413e419d831642045389313033a17e4198819b00c20a0a0cec18b01260bf484081c3013217e40409081044e00620cdc3a306a1065e01982828317483c1ca82fd038603f430c4045a4060112040c3b90491011602290810102062c63c82328317020400783528103020400782ea81034204022800503862ff404083b9000629c416e8331031601dc200846f068a2632040c1c3001e02020c5c045001e142c1758c79027906261568036830f06cc088405da22a0174890402f8b6200ba00bc1c3080a41dc0578017089a47720c0c6570e9905be13c82e681a7197c0698116829b1acc0d1853a82671b740a68477026608ac72980f31c21053636e813304563f247d983d51c21052621281331fad02960528261030903de37680f682670e3c0d1811186de1b3c26140cd8d2204ca040c4270a150186066806100ae05aa030c11104f2018401980810329044608880cd052104460ad80cd819a04740308033075a1f12066c057037a00cc03083ad224d01860308263029205340ba80cd058a403c0e0831517362edc0888ae3080e2a02066c0610292098c0a6817502de) (ReplayFast.packedGroup 6 0xce3698113052e1b7409581b30b6a29dc5e28031892e3b5c1138ece805f00bc050827905fa00bc0ad80b0805f09e43e28279005b06f4893402986ea0d3c0528cb8804f009c058815f003604dc09a81b3147a048405b8ae118b205d4566402782ae02c437e80570052009c13a80b31e0a129c04d80d3023e0002013c027000100a607181271e25009e22980b107723ba40b8816d044e36e47578f050a46168c0208f0b1df610f44058ee1041201a41f98f050d0a045c69e803d1db5008696a86a8801709e40054019855a006200bc0610c3100060108f0d00023c1c00b8257241d00860008f07002e095c0108efd07fe01146dd402180023c1c00b825708a632c46598021021a01c484081ad21323c5485f8ee3001a010c1aa8e331dba02541128f10802f00047838029002e3c340198cb1196604b415d8201088e06546dd839b02e23bac0138edd056e01345bc81a508a249dc6e0877f1e22125478a8f190cfe0572013c02d032a00047838029088e0e6c6dd80271dea04b400b8f0d006608440178b79006235741118d591c6641640e982aa806300047838029088e36ec00b8f0d085e3bf401380311de900be01480011e0e111c6dd80171e1a08442178efd004e3bd414b802f006312ac3bc402d832a00047838029088e36ec1cd812d095a03cc719402980020504783401780023c1c0198445094d00060008ef5005200b40188efd07e2005c6dd4031805a00a400081611de900b601480011dea3c341e083ed1b763bf48ce807f1e321c1478d40298002009c77a4001805200041e6848f081a02a421b8dba805300a46dd800108663bf40168f15005600041e6848f00c206fa016c02b08a600042ef8c0f01ea1f0471990651cee4afc76e402988920006015848f01aa3c341e680011c66121c22f80f501d6113c6dd8e6f1a7a10d403580df1dba3bf4133802d1dc5000624780d5055a3c342d780010cfa1a143418f111e2a09140148eb1007613c477182bd1dfa0e640c98e6f01de36ea014c031025a00a2018c0a125ba03c47374029808e44c40634001891e035478683cd0056114c15680011b76039401880ef1cde0e6478a85d50b4e3cdc01440018056114c786848f01aa10d40008efc80570184059402984163b8a013c441087236ec07c8f06804336ec658842f08263bd4010823307360652010c42f0202104c77a401d822e3fbc33f8ff880330bf40fc8055000a005400c83ad0056013a00cc013000a0bf40fc801500aa0ac4113874d07960f3c072902b0032007401081950d860a02010c2a502ca11ec01f8dfc8033416415f81f902ee1174279401589ee01da005c17708ee0d1418c837f05be11ca004c009001600a400a80e504ae051a00ac00f03860054019825708ee119c23a82bb02020d4c0088093217a00641428c3706be0d2427983da8033003c00a8475069a2fbc12b810108ee024c004801106a6089c15d84670052070c0108375004e0934085835709e60e6c0198a27082a006472b8e150ee203a42ed402786b602d45e440218042005423a834d04ae040423b90bd001e0d4c01980290012002c19785f9006a04ca010c01508ea0d3412b810108ee42f40498009001e0d4c0198029001649fc0f38132802b00a40048015006e00840248065239e014411783290969008601082ad22ea005401b839d00420ab405883dd001200a400586ff001e0174133825f04ea07cc0f88269239e0b3c202844d0c5a30cc289847f065602ac0958027051e087c1d9825d01e2016a02ec015006e015c01082ad01620f74004802900161bfc00781c304fe038c1bb83850436006c36c82cf03ea429402e8c07014a0384979832b04f20dc487c808105f2069c0c38c3d0cda083406b405d8012124a01bc01500420ab400486fd006e017c13a926500b9017e00a803700ae09fc1338021055a1bf4004805d869e028402f4037802a008415686fd00ae0024014800b006e09d48e7804997fa0ee400c403784fe038c10d85fd059d00560108061002900d603c926524a20c72010c06101260bf400782eb0052002400581c300422ff463c80810662012419940218006008404982fd001e070c01a83710102062401b8dcf02ce02e408e82d3132a068c4d8403783120dc401080db023e059c175811d144e00dc0f392f9081e052201bc2eb243e032a01ac005006a0a0c14281f303e209a410d80af07c6172c62f83070f7e1d340424035862e0cc401b4029806a00a404982fd0066070c07e403f878637c201ac619002a1864156807d0c32095c2ad800f0386017411c8067006a0ee404086f3007e16f202ec3130c320ab412b855b0012070c0508035010214a413c845f00ba017e0a6835c806b186415680b1010e002400d832700f500a6019843f0051005600a833106660a2412b800905060a141d1803525661ffc024853508be014e122845880930a0c1d182890ffe156c03240158012017c1418285006a00542ad8c6d17fa01943df8050802b017c1418285006a01240048257002a03e437540358746095c134826703e607c410d80bd0c9202bc01a83dd0186023422c80270a6a1ae2024c049064e0c8c505404980be0b34004800b1bb2014c6ec828304d2093c0248dcb0bce12940f7405f862e0a0c142805f001209a40318e7d17f9018e004825704da08f4073405f850a)) (q (ReplayFast.packedGroup 6 0x20c1b881590036004c1bc800b25de03da00ec019055a006c007800b0dfa03da00cc0930112000400f83710026002c27b80191b4e089c00b80c8803300040098379002e0064000801f06e213dc0028089001638540b68227043a01140fb804b0d31003e007801d000200841ce808324fe0dc41a7828702f2008c1bb802507720b8c01a80a506c10096013830b064e0092011c00100420a1c00e86dd0026002c0118027005205c402c40298002004c1bc8186804f1b74000801306f2002c0c380d6804b1b74000801306f2002c0db809f043205c46d2402380020e74041927f06e20d3c0bc83b907660b8c01a91ff00dd0076000802124fe0dc41a7828702f2004c1ba832903ce0a240128513006600741108b3080430184578800100260de40058021004606cc0358a3b146e181436880871b4a00f46d0402380c200040098379067900860118001073a004c0058375034e0ca4144802500422eac5a2830303ba060c0fd8087183e0992010c0210001008e19381828043047c28e40138026007e010815a802700040098023003e04b4095401f804600041b8834f0026007c096833f0a29007e000837101fe0d3c039802702b20a241948375003e047c25c8275006601e409284ff0e2e1be40ee4027855a008e00083710026007c005802306e6024c00b84f70089008e011800500020dc407f834f00e60ac40148158804700040098022803f007c0108023801e04aa010c0a10001007e00080a10042024c0968021003e000419491f321460dc4013401f8042024c02f800106ea49540108093025a47cc8a3801f04ea0644013401f8042024c09684ad00020dd492a91f3228e008c033801f004e4754274402380c2002c319808f00ee38bc6c281691c7d008615680890016005c70a8019883e0eec0d9803a80170264096806100162bc4000801900ce00841bc802b22de00b41c7802f00460c9c30281ed1f19008e030800100160064010837900ce008c016801b036e05fa017c0611dae3fb43028114805b0084011800b003200040d3802680434b540008041014204a200cc099055a0264096800100321bf435d8021005a45d40d0402d8002006401086fd001601b45c1809103cd008693e802c8033002c0118021003200040058023004e026404b86dd03d2047c03f402d8dba1dfc1bd811f025d009e01380610a7500ae03d800b813200040058287002600ac0968030805700041a7876d1006002c1908297050e004c0e18019007e01fc13a808b001207b404f400b80020dc41a782870016026440182ad007e43d43b6805b04ea022c0048b18803304b404c400b801e002a006c001050e1b7400980770031002e000834f002611941438803001601dc00686dd003300e414981871cb10036000834f01320dc421888030742020c04881e7055a1562005c00d00020d3c13a8184800305ac005801901460224016800100aa00ac0218141075900ae62c838707620c6c1968ddb044e1b9a005c00b003304b4000400b805a0014015816b00aa00641d6804d001600ba015c1bd008600b40328150800306f40308ae3005600040b58037008600641d6850b04ae01c201bc069000200ac0248037037a013c5e7404982d60004015804300c600641d6804900ed01a60b58001006e0064034807183760dfc2038621068901a60b580190036000401b81bb026200ac03b806307ea00e2031c02b0dba010c3268ff4806f05ac01b805d8032142a01bc16b0056095c02183ac800306f40008150803b0df400381d90129000601581f907b2122c00c850b008601a41d6807f088a000404d8e1f01da3a9a000c06907060d1437e801b0056010c1cf8001026e00dc04286ed003900ae0318071070205ac01683b1079e01d41b5811b011a050c02e8019044e029c1cf807d0056026c0a540a78dfa006c02e8492811b05ac01683cf00a101d692383cf010a4162038c071131a018c0bb871503d241643cf8b7316f24434081862908a201d2038c071079e1d845b992f3063901c60de81b3150629a41b480710da2006c16c86c680e306cc5418a6906d215ac37683210da20e5c19a925280c705ac0de806300cb0f3c800805080c70184571405f8386017a030c1a300c206a44ce4061831e06a408e87c480bf095c031404f80be0194046807080630184018402f80c2013a00ac02f0029028e03084a0803f018400f409d805e029a04dc061054902560178144811f01840d8408d80c218c2045c0610d19021603092fe8073018401c4083805e485a040c02f1a4501fe017830080fb018401780d080f70184862407780c2197a03ac02f0a7101c60308b6480df018413f406b80c2291a034c06101c501960308bea80c700bc124405f8c76153202ec02f00d601b40cc404d805e013202dc371069e004c1ba8329014a32e429a8005004a159c17782fe80af0ac4049405180c20a02026c3b50d2a066200cc0610031012612b850a808f00bc0bc84f30c69011611380e4808701843a6401f83d2007a01fc0450a6500f603082388077018452e403780c22f1201ac011071500ce1d3828a80630a5c09586dd0066020c0d98a95022200c45524033836600cc54f8a8f0c6e125c14b811106da1c9441e875f23022962019c1a9036600cc2a386d306da1aac390801b107a49fc3af8463218a022c24b9181146d) (q (ReplayFast.packedGroup 3 0x400407d4003800202c415680170002001400380b1055a000c1b840058002001c0ca80b1055a00141b883a124fe070c0238015044e119c0048099019d002600080b1055a005a003c00100c226e2000c0070002007c1b8800f0742020c00c82ad02b204140838aff025a0a1c0bc801306f20044100825700624bbc040809d04ea0dd40064007803204b4156800f0026006c38b80070dfa002c004801d027e030200ec00f00320ab4000801f06e2004c1bc801b003a0364005853500a5006e000801f06e2003c1d0808300320ab40ac8107069e004c1bc800b02f6300c00e827501b1002e00c82ad001e1bf4000801f0742) (ReplayFast.packedGroup 1 0x600040ca40038006095c02b80070006095c02e80088007001c0028009075a001c0018051079e010a004c001000603ea002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30239 : (runProg 6 (evenMask 217) (s30239,get4 s30239 0) p30239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,(R Z4992 u76 76),Z991,Z991⟩,⟨(R Z1813 u103 103),Z5855,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2639 60),(R Z6855 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z141,(R Z4100 u76 76),Z141,Z141⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5140 u39 39) u103 103),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1970,Z6154,Z1970,Z1970⟩,⟨Z2843,Z7093,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4331,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5308,Z1408,Z1408⟩,⟨(R u108 Z2269 108),Z6520,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7372,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),Z4667,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2473 108),Z6723,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3495,Z7707,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1091,(R (R (R Z5029 u39 39) u76 76) u103 103),Z1091,Z1091⟩,⟨(R Z1840 u44 44),Z5988,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2694 49),(R Z6882 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4156,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨Z2068,(R Z6232 u64 64),Z2068,Z2068⟩,⟨Z2878,(R Z7162 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z503,Z4454,Z503,Z503⟩,⟨(R u60 Z1429 60),(R Z5354 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),(R Z6568 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7495,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4915 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1582 93),Z5620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6758,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3570,Z7736,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),Z5064,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1859 108),Z6024,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2757,Z6990,Z2757,Z2757⟩⟩,⟨⟨Z291,Z4210,Z291,Z291⟩,⟨Z1354,Z5217,Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z6370,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),Z7249,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z537,Z4547,Z537,Z537⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5383 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2332 45),Z6616,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7545 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4935 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5681 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,Z7772,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4070 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1177 88),Z5093,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1947,Z6084,Z1947,Z1947⟩,⟨Z2785,(R Z7036 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4254 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,Z5256,Z1388,Z1388⟩,⟨Z2209,Z6426,Z2209,Z2209⟩,⟨Z2997,Z7330,Z2997,Z2997⟩⟩,⟨⟨Z567,Z4595,Z567,Z567⟩,⟨(R u93 Z1499 93),Z5441,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6682,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,Z7618,Z3339,Z3339⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4958 u39 39) u76 76) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z5759,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6835,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R Z7811 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,(R Z5002 u76 76),Z998,Z998⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u60 Z2648 60),Z6860,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z159 8),(R Z4114 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1281 93),Z5146,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z6170,Z1974,Z1974⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7106 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z455,Z4355,Z455,Z455⟩,⟨Z1412,(R Z5328 u84 84),Z1412,Z1412⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6534,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u60 Z3061 60),Z7383,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4704,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R (R Z5551 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z6729,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,(R Z7711 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R Z1118 u24 24),(R (R (R Z5034 u39 39) u76 76) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1846 108),Z5996,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2719 113),Z6896,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,(R Z5194 u84 84),Z1336,Z1336⟩,⟨(R (R Z2080 u72 72) u103 103),Z6272,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2882 88),(R Z7171 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z507 u76 76),Z4516,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,(R Z5363 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6580,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3196,Z7513,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4921 u76 76) u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1606,(R (R Z5628 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2522,Z6768,Z2522,Z2522⟩,⟨Z3589,Z7743,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5071,Z1139,Z1139⟩,⟨(R u108 Z1864 108),Z6032,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2770,Z7010,Z2770,Z2770⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4222 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,(R (R Z5227 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z6382,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u60 Z2949 60),Z7260,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨(R u93 Z1487 93),(R Z5388 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6654,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3310,Z7559,Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4941 u76 76) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6805 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,Z7784,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4080 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1181 88),Z5116,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1953,Z6114,Z1953,Z1953⟩,⟨(R u63 Z2802 63),Z7057,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4276 u84 84),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1392,(R (R Z5277 u39 39) u103 103),Z1392,Z1392⟩,⟨Z2215,Z6434,Z2215,Z2215⟩,⟨(R u60 Z3002 60),Z7351,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z573,(R (R Z4627 u39 39) u103 103),Z573,Z573⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6692,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3357,(R Z7626 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z958,(R Z4968 u76 76),Z958,Z958⟩,⟨Z1761,(R (R Z5791 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R Z7836 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R Z5010 u76 76),Z1005,Z1005⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨(R Z2675 u124 124),Z6871,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4123,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z5160,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),Z6200,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u88 Z2870 88),Z7122,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z472,(R (R Z4392 u39 39) u103 103),Z472,Z472⟩,⟨(R u60 Z1417 60),(R Z5340 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7391 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4906 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5564 u39 39) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2510 113),Z6737,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,Z7725,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1124 88),(R Z5047 u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1851,Z6008,Z1851,Z1851⟩,⟨Z2736,Z6930,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z261 8),Z4172,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1344,(R Z5198 u84 84),Z1344,Z1344⟩,⟨(R u45 Z2095 45),(R Z6290 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u88 Z2886 88),(R Z7187 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z512,(R (R Z4524 u39 39) u103 103),Z512,Z512⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5368 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2323 109),Z6592,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,Z7523,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4925 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u88 Z1641 88),Z5648,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2526 49),Z6773,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7754,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R Z5077 u84 84),Z1161,Z1161⟩,⟨(R Z1920 u103 103),Z6060,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,Z7022,Z2776,Z2776⟩⟩,⟨⟨(R Z299 u72 72),Z4228,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨(R u108 Z2176 108),Z6392,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2962 60),Z7278,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z558,Z4568,Z558,Z558⟩,⟨(R u93 Z1491 93),(R Z5399 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7580,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z894,(R (R Z4945 u76 76) u84 84),Z894,Z894⟩,⟨Z1733,(R (R Z5725 u39 39) u103 103),Z1733,Z1733⟩,⟨Z2574,Z6813,Z2574,Z2574⟩,⟨Z3672,(R Z7790 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4087 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z5123,Z1193,Z1193⟩,⟨Z1960,Z6132,Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u127 127),Z7082,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1396,(R (R Z5285 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u108 Z2221 108),(R Z6448 u64 64),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u60 Z3009 60),Z7357,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4634 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1509 29),Z5474,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R Z6706 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,Z7691,Z3422,Z3422⟩⟩,⟨⟨Z979,(R Z4979 u76 76),Z979,Z979⟩,⟨(R Z1786 u39 39),Z5807,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z6844,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z5022 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨(R (R Z2679 u84 84) u124 124),Z6876,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4147,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1321,(R (R Z5167 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u8 Z2049 8),Z6216,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2874,(R Z7136 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z483,Z4442,Z483,Z483⟩,⟨(R u60 Z1423 60),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),Z6556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4911 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5591,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),Z6746,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3539,(R Z7731 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,Z5058,Z1131,Z1131⟩,⟨(R u108 Z1855 108),Z6016,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2749,(R Z6958 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z281,(R Z4190 u84 84),Z281,Z281⟩,⟨Z1348,(R Z5206 u84 84),Z1348,Z1348⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨(R u49 Z2908 49),Z7243,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z531,Z4531,Z531,Z531⟩,⟨(R u29 Z1470 29),(R Z5376 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6606,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7541,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R (R Z4929 u39 39) u76 76) u103 103),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1650 88),Z5656,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2531 49),Z6777,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,Z7761,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4056 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1171 u24 24),(R Z5081 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z6070,Z1940,Z1940⟩,⟨Z2781,Z7028,Z2781,Z2781⟩⟩,⟨⟨Z343,Z4236,Z343,Z343⟩,⟨Z1381,Z5251,Z1381,Z1381⟩,⟨Z2180,Z6408,Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z7312,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4589 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5426,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6674,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R Z7587 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z926,(R (R Z4950 u76 76) u84 84),Z926,Z926⟩,⟨Z1737,(R (R Z5730 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6830,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3690,Z7806,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4095 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1236 88),Z5132,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1966,Z6146,Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u127 127),Z7087,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4298 u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1403,(R (R Z5290 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u108 Z2225 108),Z6510,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7364,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4644 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5499,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6718,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3488,Z7700,Z3488,Z3488⟩⟩,⟨⟨(R Z984 u84 84),(R Z4984 u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R (R Z5828 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6850,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,(R Z7851 u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,(R (R (R Z4994 u39 39) u76 76) u103 103),Z992,Z992⟩,⟨(R Z1814 u103 103),Z5864,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2645 60),Z6857,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z147 8),(R Z4104 u76 76),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5141,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1971,Z6156,Z1971,Z1971⟩,⟨Z2846,(R Z7094 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z4336,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z5317 u84 84),Z1409,Z1409⟩,⟨(R u108 Z2270 108),Z6524,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3051 u127 127),Z7373,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨(R u93 Z1534 93),Z5528,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2478 108),Z6725,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3496,Z7708,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R (R Z5030 u39 39) u76 76) u103 103),Z1095,Z1095⟩,⟨(R Z1842 u44 44),Z5990,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2708 113),(R Z6883 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4158 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨Z2070,Z6244,Z2070,Z2070⟩,⟨(R u88 Z2879 88),Z7165,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z504,Z4462,Z504,Z504⟩,⟨(R u60 Z1431 60),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),Z6570,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7496,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4916 u76 76),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1590 93),Z5621,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6759,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z7739,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1136 88),(R (R Z5065 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,(R Z6026 u64 64),Z1860,Z1860⟩,⟨Z2763,(R Z7000 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z292,Z4211,Z292,Z292⟩,⟨Z1355,Z5218,Z1355,Z1355⟩,⟨(R Z2160 u44 44),Z6372,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2942,Z7251,Z2942,Z2942⟩⟩,⟨⟨Z538,Z4548,Z538,Z538⟩,⟨(R u93 Z1484 93),(R Z5384 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6620,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3304,Z7552,Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4937 u76 76) u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5682 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6800,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,Z7774,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4074 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1178 88),(R (R Z5094 u39 39) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1948,Z6088,Z1948,Z1948⟩,⟨Z2786,Z7047,Z2786,Z2786⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4258 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1389,(R (R Z5260 u39 39) u103 103),Z1389,Z1389⟩,⟨(R Z2210 u44 44),Z6428,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2998 u124 124),(R Z7331 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z568,Z4608,Z568,Z568⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6684,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3341,Z7620,Z3341,Z3341⟩⟩,⟨⟨Z934,(R Z4959 u76 76),Z934,Z934⟩,⟨Z1757,(R (R Z5761 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u49 Z2589 49),Z6836,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3712,(R Z7817 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R (R Z5004 u39 39) u76 76) u103 103),Z999,Z999⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨Z2651,Z6861,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z160 8),(R Z4115 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1286 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨(R (R Z2866 u24 24) u64 64),Z7118,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1413,(R Z5330 u84 84),Z1413,Z1413⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6536,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R u60 Z3067 60),Z7386,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4715,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z5554,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6730 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7718,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),(R Z5038 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,Z5998,Z1847,Z1847⟩,⟨(R u113 Z2726 113),Z6921,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z4164,Z244,Z244⟩,⟨Z1337,(R Z5195 u84 84),Z1337,Z1337⟩,⟨(R (R Z2081 u72 72) u103 103),Z6280,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2883,(R Z7172 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z508 u76 76),Z4518,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5364 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),Z6582,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3202,Z7514,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z783 16),(R Z4922 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5633,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6769,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R Z5073 u84 84),Z1140,Z1140⟩,⟨Z1867,Z6036,Z1867,Z1867⟩,⟨Z2772,Z7011,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4223 u39 39) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z5230,Z1359,Z1359⟩,⟨Z2170,Z6384,Z2170,Z2170⟩,⟨Z2952,Z7266,Z2952,Z2952⟩⟩,⟨⟨Z555,(R (R Z4559 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1488 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6656,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7560 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4942 u76 76) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6807,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3653,Z7785,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4083 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1182 88),Z5118,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1954,Z6120,Z1954,Z1954⟩,⟨(R Z2810 u39 39),Z7062,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4277 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1393,Z5280,Z1393,Z1393⟩,⟨(R u108 Z2217 108),Z6436,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3003 60),(R Z7352 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4630 u39 39) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1506 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6696,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3359,(R Z7632 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z959,(R (R (R Z4971 u39 39) u76 76) u103 103),Z959,Z959⟩,⟨Z1762,(R (R Z5792 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3721,(R Z7839 u64 64),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R (R (R Z5013 u39 39) u76 76) u103 103),Z1009,Z1009⟩,⟨Z1825,Z5966,Z1825,Z1825⟩,⟨(R (R Z2676 u84 84) u124 124),Z6872,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4124,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),Z5161,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z6204,Z2044,Z2044⟩,⟨Z2871,Z7126,Z2871,Z2871⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨(R u60 Z1420 60),(R Z5341 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z6548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7393,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z750,(R Z4907 u76 76),Z750,Z750⟩,⟨(R u29 Z1564 29),Z5567,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,(R Z7726 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1125 88),(R Z5049 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1852 108),Z6010,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2737,(R Z6931 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z262 8),Z4174,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1345,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z6292 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2887,Z7207,Z2887,Z2887⟩⟩,⟨⟨Z518,Z4526,Z518,Z518⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5373 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6596,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,Z7531,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4926 u76 76),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u88 Z1643 88),Z5653,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2528 49),Z6774,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7756,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,(R Z4052 u76 76),Z87,Z87⟩,⟨Z1167,(R Z5078 u84 84),Z1167,Z1167⟩,⟨Z1924,Z6062,Z1924,Z1924⟩,⟨Z2777,Z7024,Z2777,Z2777⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨(R u108 Z2177 108),Z6396,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2965,Z7281,Z2965,Z2965⟩⟩,⟨⟨(R Z559 u76 76),Z4572,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5401 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨Z906,(R (R Z4946 u76 76) u84 84),Z906,Z906⟩,⟨Z1734,(R (R Z5726 u39 39) u103 103),Z1734,Z1734⟩,⟨Z2575,Z6815,Z2575,Z2575⟩,⟨Z3674,(R Z7796 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4091 u39 39) u76 76) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,Z5125,Z1200,Z1200⟩,⟨Z1961,Z6136,Z1961,Z1961⟩,⟨(R Z2835 u127 127),Z7084,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4285 u84 84),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1400,(R (R Z5286 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u108 Z2222 108),Z6496,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 Z3011 63),Z7360,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4636 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5476,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),(R Z6708 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,(R Z7696 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z980,(R Z4980 u76 76),Z980,Z980⟩,⟨(R Z1788 u39 39),Z5809,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3758,Z7846,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z5024 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6877 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4151,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R (R Z5168 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u8 Z2050 8),Z6224,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u88 Z2875 88),Z7146,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z491,Z4444,Z491,Z491⟩,⟨(R u60 Z1426 60),(R Z5345 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R Z7397 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),(R Z4912 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5600 u39 39) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z6754,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,(R Z7732 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),Z5060,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1856,Z6018,Z1856,Z1856⟩,⟨Z2750,Z6983,Z2750,Z2750⟩⟩,⟨⟨Z282,Z4194,Z282,Z282⟩,⟨Z1349,Z5208,Z1349,Z1349⟩,⟨Z2156,Z6360,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7245,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z533,Z4532,Z533,Z533⟩,⟨(R u29 Z1473 29),(R Z5378 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7542,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4930 u76 76),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R Z1655 u80 80),Z5657,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6778 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R Z7762 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4060 u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),(R Z5083 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z6072,Z1943,Z1943⟩,⟨Z2782,Z7029,Z2782,Z2782⟩⟩,⟨⟨(R Z347 u72 72),Z4240,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,Z5252,Z1383,Z1383⟩,⟨Z2182,Z6412,Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z7318,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4591 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z6676,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,Z7597,Z3328,Z3328⟩⟩,⟨⟨(R Z930 u84 84),(R Z4953 u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z5736,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6831,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3691,(R Z7807 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4096 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1242 88),Z5133,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1967,Z6148,Z1967,Z1967⟩,⟨(R (R Z2839 u103 103) u127 127),Z7089,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z406,(R Z4300 u84 84),Z406,Z406⟩,⟨Z1404,Z5296,Z1404,Z1404⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),Z7368,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4651,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5501,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2466 108),Z6720,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3489,Z7701,Z3489,Z3489⟩⟩,⟨⟨(R Z985 u84 84),(R Z4986 u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1801,(R (R Z5830 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z6851,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,(R Z7852 u64 64),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,(R Z4995 u76 76),Z993,Z993⟩,⟨Z1815,Z5874,Z1815,Z1815⟩,⟨(R u60 Z2646 60),Z6858,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z157,(R Z4106 u76 76),Z157,Z157⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5143,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1972,(R Z6166 u64 64),Z1972,Z1972⟩,⟨Z2852,Z7096,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4338 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5318 u84 84),Z1410,Z1410⟩,⟨(R u108 Z2273 108),Z6528,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z3054 60),Z7375,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4687,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),Z6726,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3498,Z7709,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R (R Z5031 u39 39) u76 76) u103 103),Z1114,Z1114⟩,⟨(R Z1844 u44 44),Z5992,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2713 113),Z6887,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4159 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5188,Z1333,Z1333⟩,⟨Z2073,Z6252,Z2073,Z2073⟩,⟨Z2880,(R Z7166 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z505,Z4492,Z505,Z505⟩,⟨(R u60 Z1432 60),(R Z5357 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z6572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z7498,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4917 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1591 93),Z5623,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2520 113),Z6761,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3575,(R Z7740 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1137 88),Z5068,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1861 108),(R Z6028 u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2768,Z7003,Z2768,Z2768⟩⟩,⟨⟨Z293,Z4212,Z293,Z293⟩,⟨Z1356,Z5220,Z1356,Z1356⟩,⟨(R Z2162 u44 44),Z6378,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2946,Z7257,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4553,Z550,Z550⟩,⟨(R u93 Z1485 93),(R Z5385 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6624,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3305,Z7554,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4939 u76 76) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5683 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,(R Z7775 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4078 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1179 88),Z5098,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1950,Z6092,Z1950,Z1950⟩,⟨Z2787,Z7054,Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),(R Z4266 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,Z5263,Z1390,Z1390⟩,⟨(R Z2211 u44 44),Z6430,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,Z7345,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z570 16),Z4615,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),Z5460,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z6686 u64 64),Z2382,Z2382⟩,⟨Z3351,(R Z7622 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z936,(R Z4961 u76 76),Z936,Z936⟩,⟨Z1759,(R (R Z5764 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6837,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,Z7833,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R Z5005 u76 76),Z1003,Z1003⟩,⟨Z1821,Z5960,Z1821,Z1821⟩,⟨Z2660,(R Z6862 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z161,(R Z4116 u76 76),Z161,Z161⟩,⟨(R u93 Z1287 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6192,Z1976,Z1976⟩,⟨Z2867,Z7119,Z2867,Z2867⟩⟩,⟨⟨Z463,Z4374,Z463,Z463⟩,⟨Z1415,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1415,Z1415⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6538,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7387 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z722,(R Z4904 u76 76),Z722,Z722⟩,⟨(R u29 Z1554 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6734,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7720,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1121 u24 24),(R Z5040 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z6000,Z1848,Z1848⟩,⟨Z2731,Z6926,Z2731,Z2731⟩⟩,⟨⟨Z247,Z4167,Z247,Z247⟩,⟨Z1342,(R Z5196 u84 84),Z1342,Z1342⟩,⟨(R Z2082 u72 72),Z6284,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2884 88),Z7183,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4522 u39 39) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5365 u39 39) u84 84) u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),Z6584,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3205,Z7516,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z784 16),(R Z4923 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1637 88),Z5636,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2524 49),Z6770,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7746,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R Z5074 u84 84),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6052,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z7013,Z2774,Z2774⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4224 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨Z2171,Z6386,Z2171,Z2171⟩,⟨(R u60 Z2958 60),Z7267,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z556,Z4563,Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z6660,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7566 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4943 u76 76) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z5717 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6810,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,(R Z7786 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4084 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1184 88),Z5120,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z6126,Z1956,Z1956⟩,⟨Z2817,Z7066,Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4280 u84 84),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1394,Z5281,Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z6440,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7353,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4631 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1507 29),Z5471,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),(R Z6700 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3413,Z7688,Z3413,Z3413⟩⟩,⟨⟨Z960,(R Z4972 u76 76),Z960,Z960⟩,⟨Z1763,Z5800,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3722,(R Z7841 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R Z5019 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5968,Z1828,Z1828⟩,⟨(R Z2677 u84 84),(R Z6873 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4126 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1304,Z5163,Z1304,Z1304⟩,⟨(R u8 Z2045 8),Z6210,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2872,(R Z7127 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z478,Z4427,Z478,Z478⟩,⟨Z1421,(R Z5342 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z6550,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7394 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z767,(R Z4909 u76 76),Z767,Z767⟩,⟨(R u29 Z1565 29),Z5579,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6743,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,Z7728,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5052 u76 76),Z1127,Z1127⟩,⟨(R u108 Z1853 108),Z6012,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2743,Z6946,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z263 8),Z4176,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1346,(R Z5203 u84 84),Z1346,Z1346⟩,⟨(R u109 Z2128 109),Z6350,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,Z7238,Z2893,Z2893⟩⟩,⟨⟨Z519,Z4527,Z519,Z519⟩,⟨(R u29 Z1468 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z6598 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,Z7533,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z789 16),(R Z4927 u76 76),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1645,Z5654,Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6775,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,Z7757,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,(R Z4054 u76 76),Z88,Z88⟩,⟨(R Z1169 u24 24),(R Z5079 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z6064,Z1936,Z1936⟩,⟨Z2779,Z7025,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z308 8),Z4232,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨(R u108 Z2178 108),(R Z6400 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2978,Z7285,Z2978,Z2978⟩⟩,⟨⟨(R Z560 u76 76),Z4583,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5410 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R Z6670 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z7583,Z3318,Z3318⟩⟩,⟨⟨Z907,(R (R Z4947 u76 76) u84 84),Z907,Z907⟩,⟨Z1735,(R (R Z5727 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R Z6817 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,Z7803,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4092 u39 39) u76 76) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),Z5127,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,Z6138,Z1962,Z1962⟩,⟨(R Z2836 u103 103),Z7085,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4288 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1401,(R (R Z5287 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u108 Z2223 108),Z6500,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3012 63),(R Z7361 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4642 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z6712 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,Z7697,Z3463,Z3463⟩⟩,⟨⟨Z982,(R Z4981 u76 76),Z982,Z982⟩,⟨Z1789,(R (R Z5818 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6847 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3759,(R Z7847 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R Z5025 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨Z2681,Z6879,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z4152,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,(R (R Z5170 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2051 u39 39),Z6228,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2876 88),Z7150,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z492,Z4447,Z492,Z492⟩,⟨Z1427,(R Z5350 u84 84),Z1427,Z1427⟩,⟨(R (R u45 Z2312 45) u61 61),Z6564,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7490,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4913 u39 39) u76 76) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z5601,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6755,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,Z7733,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),Z5061,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,Z6020,Z1857,Z1857⟩,⟨Z2754,Z6984,Z2754,Z2754⟩⟩,⟨⟨Z283,Z4198,Z283,Z283⟩,⟨Z1351,Z5213,Z1351,Z1351⟩,⟨(R Z2157 u44 44),Z6362,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),(R Z7247 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z534,Z4534,Z534,Z534⟩,⟨(R u29 Z1474 29),(R Z5380 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6610,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7543,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4932 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5670,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6793,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),(R Z5084 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z6080,Z1945,Z1945⟩,⟨Z2783,(R Z7030 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4247,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨(R Z2995 u124 124),(R Z7319 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z564,(R (R Z4592 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6678,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z7606,Z3333,Z3333⟩⟩,⟨⟨(R Z931 u84 84),(R Z4954 u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z5748,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6833,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,Z7809,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5138,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1968,Z6150,Z1968,Z1968⟩,⟨Z2840,Z7090,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R Z4308 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5303,Z1406,Z1406⟩,⟨Z2235,Z6516,Z2235,Z2235⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7369 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4652,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2467 108),Z6721,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3491,(R Z7704 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z986 u84 84),(R Z4989 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,Z5845,Z1811,Z1811⟩,⟨Z2626,Z6852,Z2626,Z2626⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z997,(R Z4997 u76 76),Z997,Z997⟩,⟨(R Z1817 u103 103),Z5954,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,Z6859,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z158 8),(R Z4107 u76 76),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u29 Z1255 29),Z5144,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,(R Z6168 u64 64),Z1973,Z1973⟩,⟨(R (R Z2864 u24 24) u64 64),Z7101,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R Z5320 u84 84),Z1411,Z1411⟩,⟨(R u108 Z2279 108),(R Z6532 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u60 Z3056 60),(R Z7376 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4688,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6728,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5032 u39 39) u76 76) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1845,Z5994,Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z6890,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4160 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R Z5193 u84 84),Z1335,Z1335⟩,⟨(R (R Z2079 u72 72) u103 103),Z6264,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u88 Z2881 88),(R Z7169 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z506 u76 76),Z4508,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1433 60),(R Z5359 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),Z6578,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7500 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z781 16),(R Z4919 u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6763 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3577,Z7742,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z5069,Z1138,Z1138⟩,⟨(R u108 Z1862 108),Z6030,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2769,Z7004,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u72 72),Z4220,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,Z5223,Z1357,Z1357⟩,⟨(R u108 Z2164 108),Z6380,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z2947 60),Z7259,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z551,Z4555,Z551,Z551⟩,⟨(R u93 Z1486 93),(R Z5386 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z6628 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,(R Z7556 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4940 u76 76) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,Z7782,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4079 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1180 88),Z5110,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1951,(R Z6100 u64 64),Z1951,Z1951⟩,⟨(R u63 Z2796 63),Z7055,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4274 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,(R (R Z5269 u39 39) u103 103),Z1391,Z1391⟩,⟨(R Z2212 u44 44),Z6432,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7349,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4623 u39 39) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z6688 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z7625,Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z4967 u76 76),Z941,Z941⟩,⟨Z1760,(R (R Z5766 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R Z6838 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,Z7835,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z5007 u76 76),Z1004,Z1004⟩,⟨Z1822,Z5962,Z1822,Z1822⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨Z165,Z4122,Z165,Z165⟩,⟨(R u93 Z1292 93),Z5158,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6196,Z2030,Z2030⟩,⟨Z2868,Z7120,Z2868,Z2868⟩⟩,⟨⟨Z471,(R (R Z4390 u39 39) u103 103),Z471,Z471⟩,⟨Z1416,(R Z5335 u84 84),Z1416,Z1416⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6540,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7390,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4905 u76 76) u84 84),Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6735,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,(R Z7722 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1122 88),(R Z5042 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1849 108),Z6006,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2734,Z6927,Z2734,Z2734⟩⟩,⟨⟨Z256,Z4170,Z256,Z256⟩,⟨Z1343,(R Z5197 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6288,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2885 88),Z7186,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4523 u39 39) u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5366 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6588,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3206,Z7519,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4924 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z6771,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,(R Z7747 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R Z5075 u84 84),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6058,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,Z7014,Z2775,Z2775⟩⟩,⟨⟨Z298,Z4227,Z298,Z298⟩,⟨Z1368,(R (R Z5239 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u108 Z2175 108),Z6388,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z2959 60),Z7269,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z557,Z4567,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z6662,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7579,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z4944 u39 39) u76 76) u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5723,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6812,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3658,Z7789,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4086 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,Z5122,Z1186,Z1186⟩,⟨Z1957,Z6128,Z1957,Z1957⟩,⟨Z2820,(R Z7067 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5283,Z1395,Z1395⟩,⟨(R u108 Z2220 108),Z6444,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7354,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z579,(R (R Z4632 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 Z1508 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6704,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3417,Z7689,Z3417,Z3417⟩⟩,⟨⟨Z962,(R Z4974 u76 76),Z962,Z962⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6843,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,(R Z7842 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5021 u39 39) u76 76) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5974,Z1830,Z1830⟩,⟨(R (R Z2678 u84 84) u124 124),Z6875,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4134,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,(R (R Z5166 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u8 Z2046 8),Z6212,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u88 Z2873 88),Z7132,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z480,Z4432,Z480,Z480⟩,⟨(R u60 Z1422 60),(R Z5343 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2302 45),Z6552,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7395,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4910 u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5587,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z6745,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,(R Z7729 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5057 u84 84),Z1128,Z1128⟩,⟨Z1854,Z6014,Z1854,Z1854⟩,⟨Z2748,Z6951,Z2748,Z2748⟩⟩,⟨⟨Z267,Z4183,Z267,Z267⟩,⟨Z1347,(R Z5204 u84 84),Z1347,Z1347⟩,⟨Z2133,Z6352,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z7240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4528,Z522,Z522⟩,⟨(R u29 Z1469 29),(R Z5375 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z6600 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 Z3229 63),Z7540,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4928 u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u88 Z1647 88),(R (R Z5655 u39 39) u103 103),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2530 49),Z6776,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7758 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4055 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z5080 u39 39) u84 84) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨Z2780,(R Z7026 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z340,Z4234,Z340,Z340⟩,⟨Z1380,(R (R Z5250 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2179,Z6406,Z2179,Z2179⟩,⟨Z2991,(R Z7291 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z561 u76 76),Z4584,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R Z6672 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩,⟨⟨Z908,(R (R Z4948 u76 76) u84 84),Z908,Z908⟩,⟨Z1736,(R (R Z5728 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6829,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3689,Z7805,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4094 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1231 88),Z5129,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1963,Z6140,Z1963,Z1963⟩,⟨(R (R Z2837 u103 103) u127 127),Z7086,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4291 u84 84),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1402,(R (R Z5288 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u108 Z2224 108),Z6504,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3018 63),Z7362,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4643 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6717,Z2435,Z2435⟩,⟨Z3465,Z7699,Z3465,Z3465⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4983 u39 39) u76 76) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5823 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3761,(R Z7848 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z5027 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1839 u44 44),Z5986,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2682 49),(R Z6880 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5174,Z1327,Z1327⟩,⟨Z2067,(R Z6230 u64 64),Z2067,Z2067⟩,⟨Z2877,Z7158,Z2877,Z2877⟩⟩,⟨⟨Z502,Z4448,Z502,Z502⟩,⟨(R u60 Z1428 60),(R Z5353 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),(R Z6566 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7493,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z776,(R Z4914 u76 76),Z776,Z776⟩,⟨(R u93 Z1581 93),Z5606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6756,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z7735,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),Z5062,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1858 108),Z6022,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2755,Z6987,Z2755,Z2755⟩⟩,⟨⟨Z290,Z4203,Z290,Z290⟩,⟨Z1353,(R (R Z5214 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2158 u44 44),Z6368,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z7248,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,Z4536,Z536,Z536⟩,⟨(R u29 Z1477 29),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7544,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4933 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6795,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7771,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4066 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1175 88),(R Z5086 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,Z6082,Z1946,Z1946⟩,⟨Z2784,(R Z7033 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4248,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1385,Z5254,Z1385,Z1385⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨(R Z2996 u124 124),Z7324,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4593,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),Z5439,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z7607,Z3335,Z3335⟩⟩,⟨⟨(R Z932 u84 84),(R Z4955 u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R (R Z5753 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6834,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,Z7810,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z139,(R Z4099 u76 76),Z139,Z139⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5139,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1969,Z6152,Z1969,Z1969⟩,⟨Z2841,Z7091,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨(R Z3049 u124 124),Z7371,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z671,Z4666,Z671,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2472 108),Z6722,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3493,Z7706,Z3493,Z3493⟩⟩,⟨⟨Z988,(R Z4991 u76 76),Z988,Z988⟩,⟨(R Z1812 u103 103),Z5848,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6854,Z2628,Z2628⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30239 ok30239)
