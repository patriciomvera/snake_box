import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s16480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659421818926) (lf 57349) (lf 57349)) (lf 925737) (lf 1843423) (lf 3178857)) (node (node (lf 94568470126730) (lf 138001863770180) (lf 94568470126730) (lf 94568470126730)) (lf 2056347) (lf 15638257831) (lf 1008913530189774888)) (node (node (lf 101715094462613) (lf 1130531064315183192) (lf 101715094462613) (lf 101715094462613)) (lf 118760544960648) (lf 925805) (lf 17046683715)) (node (node (lf 1035923583015338118) (lf 134152767569976) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8191327264458147414166) (lf 70926084087873) (lf 810734799445983262))) (node (node (node (lf 1597587) (lf 622646) (lf 1597587) (lf 1597587)) (lf 101716973625493) (lf 140752589652184) (lf 3506557)) (node (node (lf 29139004497941) (lf 138005085012084) (lf 29139004497941) (lf 29139004497941)) (lf 4362592303) (lf 15638241449) (lf 98966985687092)) (node (node (lf 1302683) (lf 14496628824) (lf 1302683) (lf 1302683)) (lf 130856783495310) (lf 16577880243) (lf 963853888912982040)) (node (node (lf 128105521160357) (lf 135255500439656) (lf 128105521160357) (lf 128105521160357)) (lf 15101272279) (lf 3408159) (lf 774711499179786280))) (node (node (node (lf 7231862348606289805445) (lf 17046683712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737953558581) (lf 8929278100447367282850) (lf 10201096216)) (node (node (lf 99516339626117) (lf 13153894427) (lf 99516339626117) (lf 99516339626117)) (lf 680003) (lf 132507057823917) (lf 1597504)) (node (node (lf 855771350710796430) (lf 14496677976) (lf 855771350710796430) (lf 855771350710796430)) (lf 48933972254741) (lf 140204310323415) (lf 94568469331996)) (node (node (lf 7315234853) (lf 8560181054193896308774) (lf 7315234853) (lf 7315234853)) (lf 2056413) (lf 3440961) (lf 1144006672785178664))) (node (node (node (lf 10268778631) (lf 131956428636256) (lf 10268778631) (lf 10268778631)) (lf 499763) (lf 16443547845) (lf 13087506460)) (node (node (lf 118207768879239) (lf 1130537658029604902) (lf 118207768879239) (lf 118207768879239)) (lf 12027736550504384708614) (lf 17114734831) (lf 1144030862041055299)) (node (node (lf 95119098552453) (lf 118757322850326) (lf 95119098552453) (lf 95119098552453)) (lf 9003002018649834406036) (lf 14093889002892771967038) (lf 123155772080156)) (node (lf 1071952929991475342) (lf 761941) (lf 3539287) (lf 117659287601196)))) (node (node (node (node (lf 1138821) (lf 139649654702126) (lf 1138821) (lf 1138821)) (lf 16308936883) (lf 17114587351) (lf 3195245)) (node (node (lf 10671480971) (lf 138004279689320) (lf 10671480971) (lf 10671480971)) (lf 4362575901) (lf 16577781959) (lf 1144006675268616232)) (node (node (lf 101715094446217) (lf 1130534363923857512) (lf 101715094446217) (lf 101715094446217)) (lf 1925323) (lf 141303419363565) (lf 711652309108768792)) (node (node (lf 3825541159) (lf 127556503011396) (lf 3825541159) (lf 3825541159)) (lf 9076798001593970114710) (lf 141304291786976) (lf 10603724830))) (node (node (node (lf 4630683653) (lf 15033172022) (lf 4630683653) (lf 4630683653)) (lf 6936804533563976614036) (lf 1892581) (lf 3408255)) (node (node (lf 86321931657363) (lf 1130534358286712852) (lf 86321931657363) (lf 86321931657363)) (lf 8523341879) (lf 16040960235) (lf 12080144436)) (node (node (lf 1279072873654468628) (lf 1107986672530669624) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 925773) (lf 7852433461) (lf 8855401009271242670104)) (node (node (lf 1044936279962468516) (lf 135256305746036) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 123709622493337) (lf 3178789) (lf 783718698434543656))) (node (node (node (lf 4765048839) (lf 1080987063388209228) (lf 4765048839) (lf 4765048839)) (lf 35737953558553) (lf 7047258149) (lf 810737553593761820)) (node (node (lf 6641530511650192507012) (lf 16846225512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1728707) (lf 131957302050988) (lf 123156241842252)) (node (node (lf 8191210140077751713934) (lf 101165002326036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 102762974726248130400632852) (lf 135805928259798) (lf 8264952078723155656732)) (node (node (lf 130303739076749) (lf 9002902928456405270596) (lf 130303739076749) (lf 130303739076749)) (lf 1826971) (lf 3195205) (lf 8855446054063609479208))) (node (node (node (lf 11342520453) (lf 16845488264) (lf 11342520453) (lf 11342520453)) (lf 1548467) (lf 7449944167) (lf 89620801486878)) (node (node (lf 7895918115861830975622) (lf 1130531062167699512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14430036103) (lf 16040943791) (lf 14362001475)) (node (node (lf 99517413499013) (lf 135250937036836) (lf 99517413499013) (lf 99517413499013)) (lf 1761367) (lf 9445881521099734106302) (lf 6420223629252828135454)) (node (lf 4362461229) (lf 761885) (lf 3293529) (lf 139649520484396)))) (node (node (node (node (lf 1138823) (lf 12080218164) (lf 1138823) (lf 1138823)) (lf 64325255864341) (lf 17114587295) (lf 3252619)) (node (node (lf 11745222791) (lf 137998776778774) (lf 11745222791) (lf 11745222791)) (lf 4094009373) (lf 1621357445551800420) (lf 1080958479508570156)) (node (node (lf 828746454143238280) (lf 1130537662727225452) (lf 828746454143238280) (lf 828746454143238280)) (lf 7315497029) (lf 1153054011731837160) (lf 774702703086764056)) (node (node (lf 7046766629) (lf 127556637229126) (lf 7046766629) (lf 7046766629)) (lf 53332287348761) (lf 3547567) (lf 116558836432926))) (node (node (node (lf 11074084997) (lf 131948912148544) (lf 11074084997) (lf 11074084997)) (lf 9002857884217955877012) (lf 1925351) (lf 878287699444989976)) (node (node (lf 117108525670547) (lf 1130522263792844822) (lf 117108525670547) (lf 117108525670547)) (lf 17114325167) (lf 7315742797) (lf 131952334995510)) (node (node (lf 990878240020267148) (lf 12349177912) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430150867) (lf 134706416615604) (lf 139648178307096)) (node (node (lf 11745468587) (lf 7305658340891777351716) (lf 11745468587) (lf 11745468587)) (lf 778333) (lf 3309863) (lf 98967321215016))) (node (node (node (lf 13355786375) (lf 17046683724) (lf 13355786375) (lf 13355786375)) (lf 31339638497305) (lf 6778560549) (lf 954870333855924252)) (node (node (lf 30238650343447) (lf 17181925504) (lf 30238650343447) (lf 30238650343447)) (lf 11953940565910645915652) (lf 13503584177088541573222) (lf 1597516)) (node (node (lf 417827) (lf 135249863294996) (lf 417827) (lf 417827)) (lf 121510599237781) (lf 2056435) (lf 1008892084880932892)) (node (node (lf 1062952877763674252) (lf 9445840985396633059444) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056395) (lf 3227975) (lf 783720897457799212))) (node (node (node (lf 13624254603) (lf 138001058431032) (lf 13624254603) (lf 13624254603)) (lf 1564851) (lf 7449927751) (lf 1008895937332641822)) (node (node (lf 963857191810515078) (lf 1130533261996294212) (lf 963857191810515078) (lf 963857191810515078)) (lf 13356277897) (lf 62129856946281) (lf 15033720928)) (node (node (lf 8412526040113556504708) (lf 134151559610406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 65426780905495) (lf 2105473) (lf 6420241643651337650206)) (node (lf 532527) (lf 123160135106716) (lf 3318163) (lf 95662612414510)))) (node (node (node (node (lf 1204363) (lf 139650057355316) (lf 1204363) (lf 1204363)) (lf 134702591025331) (lf 141302345474265) (lf 3375485)) (node (node (lf 12013723795) (lf 138003205963864) (lf 12013723795) (lf 12013723795)) (lf 12685058205) (lf 1621357445551783976) (lf 95668450885678)) (node (node (lf 972878684850651272) (lf 9933226004) (lf 972878684850651272) (lf 972878684850651272)) (lf 130856783528134) (lf 7986913395) (lf 98966247473176)) (node (node (lf 92919941079177) (lf 140750776959046) (lf 92919941079177) (lf 92919941079177)) (lf 1549291054346960920) (lf 3440925) (lf 123155906297886))) (node (node (node (lf 13221601413) (lf 14362001472) (lf 13221601413) (lf 13221601413)) (lf 65424767508503) (lf 1990891) (lf 89620398735384)) (node (node (lf 117108525703317) (lf 1130538756467507222) (lf 117108525703317) (lf 117108525703317)) (lf 11806492703664705601592) (lf 7315693645) (lf 123156241842240)) (node (node (lf 1302559) (lf 15838838892) (lf 1302559) (lf 1302559)) (lf 16309182611) (lf 69826975260759) (lf 9371657643955939688476)) (node (node (lf 15772016811) (lf 7305793448880598712356) (lf 15772016811) (lf 15772016811)) (lf 12765570287955020955674) (lf 3391803) (lf 11274813480))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (lf 12416614552) (lf 15638241445) (lf 1008913529384468508)) (node (node (lf 87421443301523) (lf 1130522264866586662) (lf 87421443301523) (lf 87421443301523)) (lf 1026937276495052932) (lf 16175194347) (lf 14228414548)) (node (node (lf 1466531) (lf 7969885233938512265236) (lf 1466531) (lf 1466531)) (lf 121510330671253) (lf 1711438234393477180) (lf 10469605404)) (node (lf 7449468967) (lf 6510321749) (lf 3375445) (lf 94563100786732))) (node (node (node (lf 95118293049483) (lf 138004682309742) (lf 95118293049483) (lf 95118293049483)) (lf 1466539) (lf 6912794663) (lf 10603749406)) (node (node (lf 48932092846103) (lf 1130531063107223622) (lf 48932092846103) (lf 48932092846103)) (lf 14564237449) (lf 7584211049) (lf 16107462768)) (node (node (lf 96218610196615) (lf 108863999754296) (lf 96218610196615) (lf 96218610196615)) (lf 135804250415255) (lf 70927023611969) (lf 783713200876404766)) (node (lf 532525) (lf 8523604055) (lf 3514795) (lf 1080959575597350958))))) (node (node (node (node (node (lf 286725) (lf 8855446057362144362542) (lf 286725) (lf 286725)) (lf 925761) (lf 17114603743) (lf 3211625)) (node (node (lf 774704907278172292) (lf 138001997987910) (lf 774704907278172292) (lf 774704907278172292)) (lf 9224227824150015983770) (lf 16577847527) (lf 1080956280485314600)) (node (node (lf 101715094462601) (lf 1130533263338471512) (lf 101715094462601) (lf 101715094462601)) (lf 127556637982856) (lf 925801) (lf 17047249022)) (node (node (lf 1384489) (lf 135252279214136) (lf 1384489) (lf 1384489)) (lf 9076798002144061571222) (lf 141304358904033) (lf 1008893184392478750))) (node (node (node (lf 7158066364012550996100) (lf 14227767350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134702591025317) (lf 843877) (lf 3539325)) (node (node (lf 46731190542357) (lf 138005219229814) (lf 46731190542357) (lf 46731190542357)) (lf 4362592287) (lf 16175145129) (lf 98966985769012)) (node (node (lf 1269907) (lf 16375677044) (lf 1269907) (lf 1269907)) (lf 1071978770662473870) (lf 9224480056519836713138) (lf 10201169944)) (node (node (lf 128104447385737) (lf 135255768875116) (lf 128104447385737) (lf 128104447385737)) (lf 123709622509721) (lf 3440927) (lf 8264916056523206393896))) (node (node (node (lf 1105927) (lf 1080980466318344268) (lf 1105927) (lf 1105927)) (lf 31339772813353) (lf 7315726437) (lf 13087473688)) (node (node (lf 117108525670533) (lf 16845930564) (lf 117108525670533) (lf 117108525670533)) (lf 1614019) (lf 131957302051044) (lf 139648916504640)) (node (node (lf 999886538786652302) (lf 16509943926) (lf 999886538786652302) (lf 999886538786652302)) (lf 64327403610133) (lf 1144050111280365782) (lf 783712102170083356)) (node (node (lf 95119232770189) (lf 9445777892120896274470) (lf 95119232770189) (lf 95119232770189)) (lf 1827027) (lf 3506497) (lf 116559507521576))) (node (node (node (lf 11342520455) (lf 139653010145376) (lf 11342520455) (lf 11342520455)) (lf 516147) (lf 16443547813) (lf 1144000075715338268)) (node (node (lf 118208171532435) (lf 1130511270958104632) (lf 118208171532435) (lf 118208171532435)) (lf 1761479) (lf 140203907735727) (lf 1008923977362178134)) (node (node (lf 125905692598437) (lf 134150485868566) (lf 125905692598437) (lf 125905692598437)) (lf 9002984002601856041108) (lf 141304358953199) (lf 131951865233436)) (node (lf 1071961176664260750) (lf 6241820701) (lf 3178841) (lf 8855446056262632734764)))) (node (node (node (node (lf 1204357) (lf 12080037940) (lf 1204357) (lf 1204357)) (lf 16308920467) (lf 14967038111) (lf 3244399)) (node (node (lf 11745222795) (lf 138004682342510) (lf 11745222795) (lf 11745222795)) (lf 532541) (lf 16577781927) (lf 783720904101576748)) (node (node (lf 119307280490633) (lf 1130537662458789992) (lf 119307280490633) (lf 119307280490633)) (lf 1663115) (lf 141303419363561) (lf 86871619387416)) (node (node (lf 7046766631) (lf 134153572876356) (lf 7046766631) (lf 7046766631)) (lf 1777753) (lf 17248944352) (lf 1008893184392658974))) (node (node (node (lf 4630814725) (lf 16107044918) (lf 4630814725) (lf 4630814725)) (lf 9002857885867424759972) (lf 1925349) (lf 3506559)) (node (node (lf 99516071190675) (lf 1130504671606538262) (lf 99516071190675) (lf 99516071190675)) (lf 4228243487) (lf 15906726059) (lf 10939269174)) (node (node (lf 10478164998020038606868) (lf 1163404) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 925793) (lf 134706483601589) (lf 117657945423896)) (node (node (lf 1044928033423917192) (lf 140753863966836) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14564368537) (lf 3195173) (lf 8264925063722461151272))) (node (node (node (lf 9597689991) (lf 15033172044) (lf 9597689991) (lf 9597689991)) (lf 31339772715033) (lf 7852630117) (lf 107212853313564)) (node (node (lf 7822122132367603810436) (lf 16846258284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11953940565911115702338) (lf 130307833233580) (lf 131954482479180)) (node (node (lf 303139) (lf 107762072190996) (lf 303139) (lf 303139)) (lf 119311307530389) (lf 139654554501334) (lf 1008892084880850972)) (node (node (lf 846771849111306380) (lf 8560262136579375169606) (lf 846771849111306380) (lf 846771849111306380)) (lf 1728715) (lf 3293509) (lf 123156577386536))) (node (node (node (lf 11342651529) (lf 1269896) (lf 11342651529) (lf 11342651529)) (lf 1548459) (lf 7047274567) (lf 954852741804097566)) (node (node (lf 963857191877664914) (lf 1130534360702631992) (lf 963857191877664914) (lf 963857191877664914)) (lf 14430036103) (lf 17114718439) (lf 14362894422)) (node (node (lf 125906229502117) (lf 140748495257636) (lf 125906229502117) (lf 125906229502117)) (lf 65426915254343) (lf 9445881521099733975230) (lf 756691603112132638)) (node (lf 385069) (lf 15101305045) (lf 3359067) (lf 95661807026222)))) (node (node (node (node (lf 1204359) (lf 1144013269854945332) (lf 1204359) (lf 1204359)) (lf 64324987297813) (lf 1843297) (lf 3449251)) (node (node (lf 11745353871) (lf 137999850520614) (lf 11745353871) (lf 11745353871)) (lf 499757) (lf 13282160193960349040680) (lf 1080958476085649452)) (node (node (lf 972861642219094152) (lf 1130538762373087342) (lf 972861642219094152) (lf 972861642219094152)) (lf 13624729743) (lf 132507124990184) (lf 94568200896536)) (node (node (lf 57728185999397) (lf 129755660517446) (lf 57728185999397) (lf 57728185999397)) (lf 53332287332377) (lf 3424537) (lf 117658348077086))) (node (node (node (lf 13221568645) (lf 622656) (lf 13221568645) (lf 13221568645)) (lf 9002857885867424645268) (lf 1990887) (lf 734173610880778264)) (node (node (lf 117110136283283) (lf 1130533258909286422) (lf 117110136283283) (lf 117110136283283)) (lf 17114325151) (lf 7315742765) (lf 1335350)) (node (node (lf 990895282651873428) (lf 13154484292) (lf 990895282651873428) (lf 990895282651873428)) (lf 14295916691) (lf 134706416484532) (lf 711654508132024348)) (node (node (lf 11611234443) (lf 8560036937906308562980) (lf 11611234443) (lf 11611234443)) (lf 761931) (lf 3326247) (lf 1008898681950617640))) (node (node (node (lf 10134610055) (lf 117661971955796) (lf 10134610055) (lf 10134610055)) (lf 35737953443865) (lf 15906709733) (lf 963856087936163868)) (node (node (lf 47830836387863) (lf 1130504672680280102) (lf 47830836387863) (lf 47830836387863)) (lf 15369674949) (lf 13503521126143666995246) (lf 139648916504652)) (node (node (lf 1351843) (lf 140747421515796) (lf 1351843) (lf 1351843)) (lf 134704738771141) (lf 2056427) (lf 1080949679992602652)) (node (lf 8707709974640019669132) (lf 1663131) (lf 3293511) (lf 95669054717996))) (node (node (node (lf 11476787339) (lf 138001863737412) (lf 11476787339) (lf 11476787339)) (lf 1564843) (lf 7449927719) (lf 1008913529518686238)) (node (node (lf 1253401) (lf 1130534361507938372) (lf 1253401) (lf 1253401)) (lf 15638143175) (lf 7584211053) (lf 15033172035)) (node (node (lf 88859811120685952419553314) (lf 135251071254566) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 103366625961301253300994070) (lf 8658083953) (lf 774706001621647390)) (node (lf 925743) (lf 6510338135) (lf 3375457) (lf 963865983540789294)))) (node (node (node (node (lf 1335435) (lf 5100798006) (lf 1335435) (lf 1335435)) (lf 103916265447589) (lf 123709958095064) (lf 3391869)) (node (node (lf 14161207443) (lf 138004279705704) (lf 14161207443) (lf 14161207443)) (lf 12684992669) (lf 16175145191) (lf 1080959575597277230)) (node (node (lf 237595) (lf 10067443734) (lf 237595) (lf 237595)) (lf 122059348295822) (lf 16577896691) (lf 83567984427032)) (node (node (lf 101716168335497) (lf 134154915053656) (lf 101716168335497) (lf 101716168335497)) (lf 123709622509781) (lf 3490077) (lf 131951999451166))) (node (node (node (lf 11074183301) (lf 1144031961552699456) (lf 11074183301) (lf 11074183301)) (lf 65424633159703) (lf 1925283) (lf 954852741401444376)) (node (node (lf 99516071190661) (lf 16845668388) (lf 99516071190661) (lf 99516071190661)) (lf 565315) (lf 7315497005) (lf 131952334995520)) (node (node (lf 1288081172555055126) (lf 15973056622) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 8929188018558074372242) (lf 69826975162455) (lf 8264898035527627112476)) (node (node (lf 15771984011) (lf 9445777891021384646692) (lf 15771984011) (lf 15771984011)) (lf 1827037) (lf 3350935) (lf 1008898681950797864))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 12416516248) (lf 16443613413) (lf 1080971123422527516)) (node (node (lf 118207768879251) (lf 1130531060959739942) (lf 118207768879251) (lf 118207768879251)) (lf 1630279) (lf 132507192090799) (lf 14227767363)) (node (node (lf 88255274378863047984037892) (lf 101165136543766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 134704470204565) (lf 1711431637323710524) (lf 116558702215196)) (node (lf 96218744414351) (lf 794717) (lf 3424597) (lf 1080958476085624876))) (node (node (node (lf 95118293049477) (lf 137998642544660) (lf 95118293049477) (lf 95118293049477)) (lf 2056371) (lf 16040927463) (lf 1144003926154002462)) (node (node (lf 48932092846101) (lf 1130533262130511942) (lf 48932092846101) (lf 48932092846101)) (lf 15637979273) (lf 925807) (lf 16107044931)) (node (node (lf 127005338443943) (lf 118759604551736) (lf 127005338443943) (lf 127005338443943)) (lf 135804116164807) (lf 8657969249) (lf 783713201681711134)) (node (lf 7583834157) (lf 6376054815) (lf 3539297) (lf 11677564974))))) (node (node (node (node (node (lf 548871) (lf 123156980039726) (lf 548871) (lf 548871)) (lf 3691421747) (lf 15101321375) (lf 3260777)) (node (node (lf 94568470126724) (lf 118757658820696) (lf 94568470126724) (lf 94568470126724)) (lf 4362575925) (lf 16040911047) (lf 11274616867)) (node (node (lf 119307280507017) (lf 1130534362850115672) (lf 119307280507017) (lf 119307280507017)) (lf 127557845958792) (lf 1056881) (lf 85772107743256)) (node (node (lf 2751782949) (lf 140749837434936) (lf 2751782949) (lf 2751782949)) (lf 9076770979996205891734) (lf 17249059056) (lf 10603642910))) (node (node (node (lf 1089541) (lf 14362001462) (lf 1089541) (lf 1089541)) (lf 134702859460757) (lf 876647) (lf 3359103)) (node (node (lf 46732801155093) (lf 1130494775867523092) (lf 46732801155093) (lf 46732801155093)) (lf 8523358271) (lf 1080992019110461608) (lf 954862087988478004)) (node (node (lf 1269899) (lf 16509894774) (lf 1269899) (lf 1269899)) (lf 7584096333) (lf 2007157) (lf 1143997876692156440)) (node (node (lf 128105521160329) (lf 140753327095916) (lf 128105521160329) (lf 128105521160329)) (lf 14564384921) (lf 3490079) (lf 8855211866882985787432))) (node (node (node (lf 2617434119) (lf 14227767372) (lf 2617434119) (lf 2617434119)) (lf 31339772813337) (lf 7852597349) (lf 1144003925751349272)) (node (node (lf 117110136348821) (lf 13288128539) (lf 117110136348821) (lf 117110136348821)) (lf 1630403) (lf 1080994218402152620) (lf 116559171977292)) (node (node (lf 999903581552459926) (lf 17181032576) (lf 999903581552459926) (lf 999903581552459926)) (lf 64327135043605) (lf 139654554599654) (lf 9371729701549977747484)) (node (node (lf 130303739125925) (lf 7305793459875714990136) (lf 130303739125925) (lf 130303739125925)) (lf 1827019) (lf 3522881) (lf 8265105207707556298792))) (node (node (node (lf 92919001325701) (lf 139654083887216) (lf 92919001325701) (lf 92919001325701)) (lf 11584834534455200006170) (lf 15369543845) (lf 89620801306654)) (node (node (lf 118208171532423) (lf 1130512370469748792) (lf 118208171532423) (lf 118208171532423)) (lf 1892551) (lf 16175194287) (lf 1080981571400237142)) (node (node (lf 99517145063557) (lf 135249997512726) (lf 99517145063557) (lf 99517145063557)) (lf 9003002017000365523092) (lf 141304358953151) (lf 139648446742556)) (node (lf 1071961176664227982) (lf 761933) (lf 3211609) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 1008905279020466228) (lf 1335429) (lf 1335429)) (lf 1482805) (lf 2089183) (lf 3285391)) (node (node (lf 96217938911367) (lf 138005084995700) (lf 96217938911367) (lf 96217938911367)) (lf 4094074909) (lf 15503777959) (lf 94568939257900)) (node (node (lf 119309428007061) (lf 1130538761970434152) (lf 119309428007061) (lf 119309428007061)) (lf 15772246155) (lf 141303419347177) (lf 92369177608216)) (node (node (lf 57728185999399) (lf 135253084520516) (lf 57728185999399) (lf 57728185999399)) (lf 53332287348821) (lf 3416479) (lf 10603823134))) (node (node (node (lf 9463472261) (lf 17046683702) (lf 9463472261) (lf 9463472261)) (lf 9002857885867424759956) (lf 1990885) (lf 3539327)) (node (node (lf 117108257235091) (lf 1130511268676403222) (lf 117108257235091) (lf 117108257235091)) (lf 8523341855) (lf 9224444023324234301610) (lf 13086752822)) (node (node (lf 1279072875734867994) (lf 9933258772) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 184725470445644) (lf 134705544077493) (lf 123155503644696)) (node (node (lf 1044936279962468488) (lf 140753998184566) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 15101272217) (lf 3309861) (lf 8855220874082240544808))) (node (node (node (lf 10134560903) (lf 16107044940) (lf 10134560903) (lf 10134560903)) (lf 35737953542185) (lf 7315693637) (lf 954852741669879836)) (node (node (lf 7822230218758660702340) (lf 16510050422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11953868503918561476612) (lf 131957302001836) (lf 1335372)) (node (node (lf 319523) (lf 118757188632596) (lf 319523) (lf 319523)) (lf 134704470319301) (lf 1144050111280365782) (lf 10469425180)) (node (node (lf 1062952877763674276) (lf 8707836089169320017990) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056403) (lf 3162439) (lf 131952670539816))) (node (node (node (lf 756688309476966532) (lf 2056328) (lf 756688309476966532) (lf 756688309476966532)) (lf 1548443) (lf 7047274535) (lf 954849988058832926)) (node (node (lf 963853893275631750) (lf 1130512371275055172) (lf 963853893275631750) (lf 963853893275631750)) (lf 14564253893) (lf 17114718383) (lf 1080987066810892384)) (node (node (lf 8412490009117514285188) (lf 101166210285606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 48934106488855) (lf 9445881521099197104318) (lf 8264898036627138740254)) (node (lf 4362461225) (lf 15101304989) (lf 3391835) (lf 1008901980485500974)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (lf 93091568025198314593337364) (lf 12987084341976450695256) (lf 3187075)) (node (node (lf 783713206178758790) (lf 138001058480184) (lf 783713206178758790) (lf 783713206178758790)) (lf 499741) (lf 1621353597059760168) (lf 11544059948)) (node (node (lf 972878684850667668) (lf 1147016) (lf 972878684850667668) (lf 972878684850667668)) (lf 14966907023) (lf 140753663541480) (lf 783709902341521432)) (node (node (lf 7046897705) (lf 134153707094086) (lf 7046897705) (lf 7046897705)) (lf 1549287205854937112) (lf 3375389) (lf 9371909846634584522782))) (node (node (node (lf 10000375941) (lf 139646433067072) (lf 10000375941) (lf 10000375941)) (lf 31339772698647) (lf 1892547) (lf 810737553325326360)) (node (node (lf 86321931657349) (lf 1130534358420930582) (lf 86321931657349) (lf 86321931657349)) (lf 4362592313) (lf 7584194637) (lf 548918)) (node (node (lf 990895282651873420) (lf 13288702022) (lf 990895282651873420) (lf 990895282651873420)) (lf 16309215443) (lf 134705476960436) (lf 8264852999531353325596)) (node (node (lf 15772000427) (lf 9445480653445977653284) (lf 15772000427) (lf 15772000427)) (lf 778323) (lf 3424565) (lf 11274731560))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 101716973658265) (lf 16443580645) (lf 963877533110681628)) (node (node (lf 47832447000599) (lf 1130511269750145062) (lf 47832447000599) (lf 47832447000599)) (lf 14295801989) (lf 13503584177088541573166) (lf 1080980469741125716)) (node (node (lf 1368227) (lf 7305658332095684329492) (lf 1368227) (lf 1368227)) (lf 119311307415701) (lf 1711438234930479164) (lf 10469507100)) (node (lf 1062952877763625100) (lf 9224371956932425629850) (lf 3342663) (lf 98967589650476))) (node (node (node (lf 13624270987) (lf 138004279656552) (lf 13624270987) (lf 13624270987)) (lf 1564827) (lf 7986798663) (lf 1080971123556745246)) (node (node (lf 31337759301653) (lf 1130537660042870852) (lf 31337759301653) (lf 31337759301653)) (lf 14564253833) (lf 7584211053) (lf 15033983072)) (node (node (lf 88859811084653856798556166) (lf 140748629475366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103367511432038939215151126) (lf 8658083937) (lf 94568603549726)) (node (lf 4362444841) (lf 8523620447) (lf 3408225) (lf 1080959575597252654)))) (node (node (node (node (lf 1597579) (lf 524342) (lf 1597579) (lf 1597579)) (lf 103916265447573) (lf 140752589668572) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 138004548141164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564735) (lf 16175145189) (lf 11678277678)) (node (node (lf 253979) (lf 828744803935518742) (lf 253979) (lf 253979)) (lf 130855441318030) (lf 16443662515) (lf 10200989720)) (node (node (lf 128104447402121) (lf 135254426697816) (lf 128104447402121) (lf 128104447402121)) (lf 14564384981) (lf 3522845) (lf 139648580960286))) (node (node (node (lf 13221666949) (lf 15033172032) (lf 13221666949) (lf 13221666949)) (lf 93696104730989123407855638) (lf 1990851) (lf 1080971123154092056)) (node (node (lf 117108257235077) (lf 16845684774) (lf 117108257235077) (lf 117108257235077)) (lf 581699) (lf 110016382146554406048989228) (lf 1335360)) (node (node (lf 10551960982613777399830) (lf 16509927542) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1744981) (lf 69826975031351) (lf 8855193845887406506012)) (node (node (lf 8633859947400709554314) (lf 8560118003799113007142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1810643) (lf 3375425) (lf 1080956277062467624))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 101716906541208) (lf 15906676933) (lf 10940022812)) (node (node (lf 87421443301511) (lf 1130533259983028262) (lf 87421443301511) (lf 87421443301511)) (lf 1468229558381068294) (lf 16175194343) (lf 14228676692)) (node (node (lf 88255274414891845003001860) (lf 107762206408726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 9003002018649834406084) (lf 2089087) (lf 117658213859356)) (node (lf 131403384938639) (lf 6510321693) (lf 3539285) (lf 11543248940))) (node (node (node (lf 85771370446980) (lf 1269900) (lf 85771370446980) (lf 85771370446980)) (lf 1400987) (lf 16577798375) (lf 954870334661230632)) (node (node (lf 10330573028832560988180) (lf 1130534361642156102) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 15638143113) (lf 7584194665) (lf 16107724912)) (node (node (lf 8486285992611741450374) (lf 129754720993336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 135804116066455) (lf 8657969217) (lf 95668115193886)) (node (lf 925741) (lf 8523603999) (lf 3195235) (lf 1144009971320061998))))) (node (node (node (node (node (lf 1106053) (lf 131953073193006) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 1827031) (lf 3309929)) (node (node (lf 96217938911371) (lf 138003205947480) (lf 96217938911371) (lf 96217938911371)) (lf 4362575917) (lf 16040911015) (lf 11275624488)) (node (node (lf 119309428007063) (lf 1130533264412213352) (lf 119309428007063) (lf 119309428007063)) (lf 127557845942408) (lf 132507192107241) (lf 6346391613663047041048)) (node (node (lf 31338833174565) (lf 118760409858116) (lf 31338833174565) (lf 31338833174565)) (lf 9076798002144061472918) (lf 17249059040) (lf 86866519392286))) (node (node (node (lf 2483200005) (lf 1080987063388209206) (lf 2483200005) (lf 2483200005)) (lf 134702322458773) (lf 106994141370981130044981282) (lf 3383707)) (node (node (lf 46732801187861) (lf 1130533258775068692) (lf 46732801187861) (lf 46732801187861)) (lf 4228309023) (lf 7449976939) (lf 12080930868)) (node (node (lf 1286173) (lf 17180983424) (lf 1286173) (lf 1286173)) (lf 794701) (lf 7852679253) (lf 116558433779736)) (node (node (lf 828755251310133384) (lf 135255903092846) (lf 828755251310133384) (lf 828755251310133384)) (lf 15101272277) (lf 3522847) (lf 94569274638376))) (node (node (node (lf 4764917767) (lf 14362001484) (lf 4764917767) (lf 4764917767)) (lf 35737953558569) (lf 7047258181) (lf 878288799225069596)) (node (node (lf 117110136283269) (lf 16845946950) (lf 117110136283269) (lf 117110136283269)) (lf 1663171) (lf 1080994218402152620) (lf 117653516156995)) (node (node (lf 999903581552459918) (lf 82473304375316) (lf 999903581552459918) (lf 999903581552459918)) (lf 102762089264516544363790356) (lf 139654554599638) (lf 810733698457960476)) (node (node (lf 130303739125901) (lf 9445831945212029468728) (lf 130303739125901) (lf 130303739125901)) (lf 2056415) (lf 3547567) (lf 117659019165736))) (node (node (node (lf 10268778629) (lf 16845471880) (lf 10268778629) (lf 10268778629)) (lf 1564861) (lf 1892455) (lf 89620801388574)) (node (node (lf 711652314142883974) (lf 1130522266074546232) (lf 711652314142883974) (lf 711652314142883974)) (lf 1630343) (lf 17114718443) (lf 14362632278)) (node (node (lf 125906229469349) (lf 108862657576996) (lf 125906229469349) (lf 125906229469349)) (lf 9003002018649834291348) (lf 9445881521099734106334) (lf 6346436652957855711262)) (node (lf 3154485289) (lf 6241755165) (lf 3277145) (lf 131952938975276)))) (node (node (node (node (lf 1597573) (lf 12080119860) (lf 1597573) (lf 1597573)) (lf 31339638464533) (lf 1826975) (lf 3309935)) (node (node (lf 10671480967) (lf 138005219213430) (lf 10671480967) (lf 10671480967)) (lf 499765) (lf 1908841) (lf 954857689941966892)) (node (node (lf 119309428007049) (lf 1130534364192292972) (lf 119309428007049) (lf 119309428007049)) (lf 5167996997) (lf 1153054011731837160) (lf 774702702415675416)) (node (node (lf 3825541157) (lf 118760544075846) (lf 3825541157) (lf 3825541157)) (lf 48934106603545) (lf 3514795) (lf 1144001175227039774))) (node (node (node (lf 10000343173) (lf 117653516156992) (lf 10000343173) (lf 10000343173)) (lf 9002839869819446395028) (lf 1876131) (lf 734172511369134104)) (node (node (lf 99516339626131) (lf 1130512368188047382) (lf 99516339626131) (lf 99516339626131)) (lf 12819226783) (lf 1941613) (lf 123158389325878)) (node (node (lf 846763051944411276) (lf 11141218342) (lf 846763051944411276) (lf 846763051944411276)) (lf 5839167571) (lf 134706416615636) (lf 131951596797976)) (node (node (lf 1044936279962452104) (lf 6789149506826970382372) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1008925627905638552) (lf 3162407) (lf 95668786282536))) (node (node (node (lf 11208302727) (lf 1144046255204073548) (lf 11208302727) (lf 11208302727)) (lf 35737953542169) (lf 7852564549) (lf 954848888547205148)) (node (node (lf 1237015) (lf 16846340214) (lf 1237015) (lf 1237015)) (lf 11953940561512599404548) (lf 1957999) (lf 622659)) (node (node (lf 352291) (lf 134150351650836) (lf 352291) (lf 352291)) (lf 117112149942421) (lf 2089211) (lf 85767007764508)) (node (node (lf 1062944631225090188) (lf 9445705852119044259910) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728667) (lf 3211591) (lf 139649252048936))) (node (node (node (lf 9597722763) (lf 137999850471462) (lf 9597722763) (lf 9597722763)) (lf 2056381) (lf 7986864231) (lf 963859941058854942)) (node (node (lf 963857191877664902) (lf 1130531062973005892) (lf 963857191877664902) (lf 963857191877664902)) (lf 15637995717) (lf 1974385) (lf 1080987068958376032)) (node (node (lf 8412526037914533249156) (lf 118758396592166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 65426915254295) (lf 9408965512754617893054) (lf 92369580261406)) (node (lf 385065) (lf 14832803997) (lf 3539291) (lf 11677384750)))) (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 101716973740197) (lf 141302345490649) (lf 3219847)) (node (node (lf 10134659219) (lf 138001863786564) (lf 10134659219) (lf 10134659219)) (lf 12685058221) (lf 1621357445551800360) (lf 1144008871808360492)) (node (node (lf 972878684850667656) (lf 1163400) (lf 972878684850667656) (lf 972878684850667656)) (lf 16040648847) (lf 140753663525096) (lf 95667712540696)) (node (node (lf 101716168335525) (lf 135253218738246) (lf 101716168335525) (lf 101716168335525)) (lf 1549291054346977304) (lf 3391773) (lf 8855446048566051340318))) (node (node (node (lf 11074117765) (lf 14227767360) (lf 11074117765) (lf 11074117765)) (lf 65424767508519) (lf 1892515) (lf 89620398653464)) (node (node (lf 99516339658901) (lf 1130537656955863062) (lf 99516339658901) (lf 99516339658901)) (lf 8657575993) (lf 7584194605) (lf 139648916504630)) (node (node (lf 8117414155484147122316) (lf 14496661592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14430134419) (lf 2023543) (lf 86871887822876)) (node (node (lf 11745452171) (lf 8560118002699601379364) (lf 11745452171) (lf 11745452171)) (lf 680011) (lf 3424567) (lf 1080956277062369320))) (node (node (node (lf 13355835527) (lf 131955623329876) (lf 13355835527) (lf 13355835527)) (lf 12416614568) (lf 15638241477) (lf 1008895937198424092)) (node (node (lf 47832447049751) (lf 1130512369261789222) (lf 47832447049751) (lf 47832447049751)) (lf 15369543813) (lf 13503584177088541540398) (lf 1080980471888609364)) (node (node (lf 1400995) (lf 9002839851673342902292) (lf 1400995) (lf 1400995)) (lf 134705007206597) (lf 1711438234930348092) (lf 1008892084881031196)) (node (lf 1433647) (lf 1810525) (lf 3293521) (lf 11543167020))) (node (node (node (lf 7453250302387237781643) (lf 138004548092012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2056383) (lf 7986798631) (lf 10940039198)) (node (node (lf 48929945346069) (lf 1130538759554515012) (lf 48929945346069) (lf 48929945346069)) (lf 15637995657) (lf 7584211049) (lf 1144037461594194016)) (node (node (lf 88859811120682653817520134) (lf 107764488110136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 119311441649815) (lf 8658083905) (lf 9371720695450234617886)) (node (lf 368681) (lf 6510338079) (lf 3490145) (lf 11677466670)))) (node (node (node (node (lf 1335443) (lf 123151745384502) (lf 1335443) (lf 1335443)) (lf 134702859493557) (lf 140752589668568) (lf 3441021)) (node (node (lf 1220629) (lf 138004682358894) (lf 1220629) (lf 1220629)) (lf 4362592311) (lf 132506789388457) (lf 1144009971319988270)) (node (node (lf 1286299) (lf 12349145144) (lf 1286299) (lf 1286299)) (lf 130856783528078) (lf 16577880275) (lf 10201071640)) (node (node (lf 101716168319113) (lf 140751984918616) (lf 101716168319113) (lf 101716168319113)) (lf 119311441764505) (lf 3359007) (lf 6420241649148895789096))) (node (node (node (lf 13221798021) (lf 16107044928) (lf 13221798021) (lf 13221798021)) (lf 1515577) (lf 1990819) (lf 10939990040)) (node (node (lf 117110136316053) (lf 16845832248) (lf 117110136316053) (lf 117110136316053)) (lf 614467) (lf 132507057873069) (lf 548928)) (node (node (lf 1288081174635470874) (lf 12349194296) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 64327403610181) (lf 140204310421719) (lf 92369446043676)) (node (node (lf 1417261) (lf 7305793449980110340134) (lf 1417261) (lf 1417261)) (lf 1810635) (lf 3408193) (lf 11274911784))) (node (node (node (lf 92919001325703) (lf 139652339056726) (lf 92919001325703) (lf 92919001325703)) (lf 516157) (lf 15906676901) (lf 10469531676)) (node (node (lf 118208171548823) (lf 1130534359494672422) (lf 118208171548823) (lf 118208171548823)) (lf 12027736550504384708614) (lf 132507192058031) (lf 1144030864524427348)) (node (node (lf 99517413531813) (lf 108861718052886) (lf 99517413531813) (lf 99517413531813)) (lf 8117540287063797563540) (lf 14093889002893308837950) (lf 8855446047466539712540)) (node (lf 1071961176664260774) (lf 6241820749) (lf 3408215) (lf 116559775957036))) (node (node (node (lf 94567463469188) (lf 137999850504230) (lf 94567463469188) (lf 94567463469188)) (lf 2056363) (lf 15638257863) (lf 1008898686447255592)) (node (node (lf 84122774184073) (lf 1130538759688732742) (lf 84122774184073) (lf 84122774184073)) (lf 127557845958852) (lf 7584194665) (lf 17046986878)) (node (node (lf 1035920284480454790) (lf 130854232637496) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9076798002144061571270) (lf 8657838145) (lf 9371729702649489375262)) (node (lf 532521) (lf 15101321431) (lf 3228003) (lf 8855392014166615818286))))))
set_option maxRecDepth 524288 in
private def p16480 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7a04cc097013117be08f89ec89f311b427c435782aa28b2166c2bd1505052e0a583568257046c095413f823a04fa0aec14b02b904b608d812c8253046c09442cb85760b2a0bac2bb059904f608e813c8277047409d414d829a05d20b9c14d02e5171e15789fc85c30af417045a78b8e169a2cec5c70b3917b62fc85f68bd317c42f445d38be2174a2dcc61d0b71099630e82648bd7189c2f544278bfe109a1dcc5ef077117ae2f583b88b7317b41dc42658b72099252dc11f14b52a6e1f68a6295330e6c53c49538a9e254a52bc04914ad083e0c9820e94630b0c51841db80aa076a2cdc11f0b350276091809c8a47154429141bd82ae06f22b3c54f0acd15ae2a7856a8adb153c2b6417d82aa05f2097c11f025d04c608f8130826f047c09b417182a605c20b7c15302dd05b60a9816c85b30b0c16c44ad8aa612b219dc2c90675050e0908142829304840a44141824205022e2c2950b89016602c8a2a8c13103430440858a9e021250ec05d1439179e06c802283ab0df42f341cf839e09ac0ea4a87877e0c7a529c4e50a2528d627884908c2f00a430b44f9831613e216fc3bf0635066e23582df146a29da0bfc19b009e0554243817e8b77083406645b38b7616ca2e6c56308650b7e15e85cd05be0da407644f9829a076427c8a52948f00a45238a130c2d28ae0aa8a2a8c2f0aec2238a8686b30af430b434f86b20d3a168c2bb05a105de0a68176830301640c04a9788b6286a546c08b0045185e1b682de8c230534546407180e20f52304c4ed14710d2e1a583d4862b0c541ea43218c2e182218ec31d078a0c82305c6110c152a562c184030839185614b82308bc7146c2a143958b9a18542f183949433055450c4a3782aa28da1b3c02f00d90d8e1b183bd06cd11d6024847494b70fbc09845b187960dfa23ac4750b6211de0a684768b6316c42e945fd8c2e17f42134a3382aa05fa23bc47714b504060808a329527165c2d04475857a11d41b582de95230acc20881448b6317c42d84a8f892a29343004a8d83b205d2545c4390a5d0e1e15d844f067e0b421c2c38507860e1a544c33107052a1e1a082d0950b0b8c1d74a8388ea0dc416f4a81805a152a107c14b041d29fe2978209099108ce00380e8845f08cc134822e94fb04741fa82ad0abe277c09e4a7b880e0b8c1bf4a7987d60ffc20d4a1980ba286250fc0b907de0d824bdc4010839254e20684e10acd03be1588a1e81d703bc00980ea849b093429a4213935625ac10989528a6b1c64129880e81eb14d44a6897b01ea258229ac535129203e44a3453581f603dc4ad4533812e0322266c3eb074e106a264c535085a14ca215c4cd0856132203ac321063201d404a4a7788d612521a7c34f07a929d628d853094e7146c230853094e302240114099813208c412c4a6f812e03a2536c3c70635299e03780948a9701bc03f45478a9e161a219c5470866152a04dc12101360f52058c0b114cd06060aa848b030129ae1dd861294d3100420d8613877e0c62210c2c307d60b6220fc4210776107a2dbc6130b6d299e1f789d894cb13842c341b3839a07540d9807c828f0abc0a34135823e04d2531c40508352986037807c94bf049408f807c94bb055c0d9802294b708dc0bb4a59802a110252bc47905bb0af416e4a5580962912529c49302ea16bc30045d78be2175a2edc6130bb5294622085510a3e0f5230dc4130b15163630d858d0bea1052527c28905710b3e15d82ce949b18542e6415b8296056a525c2bb088e0b3a524c4010835083e1078449004e0572523c447092929160d880730129021620882b30ad9020604080090109290e08e82a701a204f2520c2930976156251fc5f70bf2170a0a2c1210289088e0a9803108c6088c0cf816e947b158451dc6250be5164e309859294730ac42b743578892056a1a6c34d06ae0f5251bc48102fd076e03981db0129179e2448a2e800b001400085e6946b18543004a33812e03b22b7c54f0add28c622e82d88bcb17942d5c6170b5528be28d85488c1b00ec11380cc80ef049403b45e7888e125450982d08b3f18342f340bd817a167a516c54f0302121c245856e9457122c0bf4a2982aa0602513c09701cd166e1f6859a944b024c0f14133853604ca05ec6270be502b605680bd0045288e0498a218362078a099c3ef0265051e20781210126051a50fc54f081a13b42b64a1d82aa12340c04a1b8a3614ba2e4c6170b912866246817e8b97165c2fa45ad8b9617c42d64a178b92185c2f245b58b6a184c2cc45698a9e15a250ac0050002111c16784951427172430b8602942316d4309861e941f06c40ef4a0d88521512505c58f0c4128262418544940f055c0ac8282940b06c40e84a0393e60ae2500c5bf0b2f18742cb49ff82be0a5c0e549fd811a051a04dc09b028927ee16382c907a90dd6197837493f3027c292836093ef06c414b828293eb046c1f4812a93e727942df49f1853227be05b89d893db04d40988299019917161f485568b5f18542d745918b2217124f5c097004527a6090814693cf0cc41b049e58c3a186a4f1c5bd13c3189c2cf49df8c5616962fc85a48c4b189c31249dd852e07322cdc29b0269163e2c7859a8267047c05c813293b710e42188121028a037c2a449d9823e04ca4ebc11d07ee0a8c09e49d580d604624e9c3090631) (q (ReplayFast.packedGroup 6 0x291453389fe8f571eac507809114552cce270851501de2cca3f6c4e1081a2afc2a782b3167615bc28689e90ae20a5c257827d140e0224047809305160a5c11f814503021eac12a815f035601a401180990a4a15543118591057207c414f87ec94430ac45104b7384120a0a5b8c0bf04612dbe21684290a911e2e1d883e5027e1e2a10bc21709c2144c599c4a30f552afe1638abe95cb05f45214217852e153c15884e30362283c57281cd042e2ccc4fb83c90add2db601c82d89093006407647ab83fe07c43d547e3907a1f8c5b284af051608fc1018827053e0ae42df89e50ab20f9442447e396ce1f8a5b5c07303791f8e10181f90fc52da610b828296cf0a5c0f882030f92200c0af84da96cb15f44304b6388220acc2b747c983fe080c3e44b618b220ae25afc4a30a252d7614c82cc96b7035c1fd813c96b30a5c0af826904612bee25a8afa96af0fa458a45fd956a05b401883068a4f149c2fe44bb897624e226cc4d909ba11025aac29913b12d4e0358b3489bf0a5c0b584db836207321d9c4db09be11020f2c3b303c92c861458b20946b11a451a4b0d86622c3209dc3fb02752b4e1fe8ad295b70a6456d4ab780522ada5a5c291168d2ce61fe8b4a959b0aa45664acf852a2ce2147c3e1051d113e014844e859b0fbc5674047808e0b322e3c1210b8d2d162078b4482e3117c0b84aad88c22ab255ac03f15692b260d18ac896a30f9c5a7c2b9140204b2061c0c3026d2d364f0813e96970ab42af412987c2028c0944acd87f22b325a4c3fd13c2189411cc13d0472157a5a3c3e702592d16157809302912d0e2bc83f50829284614d8a1095ab05ec2208551041227da0bdc17b09be283a28ec0b704aa08bc114851d040e110426f8ad4968317cc20a49d78b1603ba068c0d113ad2216443888507a92cfe1fd80d3027928ee20a8a3b0abd2cf620882b30ad52cee270808484d309e4134815f03992b560ef81e300de2b5259cc3e902592cde18f8a6700ae0c622b4c2b109c615a259ac15f035d27f615989fc82e300dc0e481709667065c5154aad807a2ab251ac4431469297e026809701fe03b243ec0d301aa1e123d7c7af03e21ee2435c05301e116b622384f888a311442d6427d90d609f452f887c829b01240a645ad805616b20adc02b08a2056a594c0571651296600b8a58829b11e40a64b2f806e2cba571cae314552cc607f806c965f117c0e4816c84fb00b443e426d84fa09b408f812500fa020401b81cc965b0ff409f4b2b87d20a542ac417d93c60ae202ec05d02f916b60ad85ad059d2afe1628318945b28b455f4b2984fa09d40928121012a0c5c0ef4b278a0e130a592c3f701790c8e162832296470a8c15c413b81a604ea590c57f07b6280c2ac4b1f81c603940114b1d86620e741af4b1b8816037c0a14b198816037c0a245cb87ba2c542e58414817b04fc05e8414961b0e7c5864b178662101c171839d14fb29ec1c08537019e29f258ac29102590ede53f8228861f02dc11741e5876e0c3c1a341e183ca09cc0f04b138172296a57ec29915f9162627685889623160c587c4e316152c3605c835e96170ac42b64b0987da27c2583c52904292c160548b03866e027257aca190639187e57a861e96030ab41fe856095ff0c2c03b4afd816e04ba57dc3e50ab12be61f68a4895ef0fb44bd4a4187ca290257ac5db06912bce26084bf08812bc6152855e851f0a3c294855695df057c103822895db15c420f4aeb82be08a2508c3ed14212ba62c1841e9423166c4ec803500f202a401145b7851e28442ab45a38b6e168a573c3ed13b12b9627182b103be2b8e02a81e295c313940ef4adf866602722eec59d0bb92b7622f816e95b702dc1164ad986620e0256bc3a314912b5602a802295a70ab42af89df027d2b4629e885c9423284410a4acf818a2762566c53d0abd2b2e1f6813495931164563c03102d927ae02989ea957f11b42248abe889f0d1422741dd80aa077224ac46d0929016e02d82e301d9068601d81a082bb11440ae4ac58076118c113816e9587119401f82d89583065c50c461188a2056c0df854a862b0c4c18a44d788e618420d0c1a108b21356110816e884b135421284d682fb12340be4abf8a06124a11ac2cf1426124a0bbc045046a05da55ec3bb0705281614b8a049577036c04e4a37809e28da55cc45902d90f0e1e1841a956f0d041684ab588ca05b21cac35906da0e52559c04d020601b2558c02b0892124c30185ab02b616ee0df8a8082bb00ac168815d067a16ea243c479009207640a64175805205d20eec1dd090d0d4604980ea86730ce4290809c86970d441a54359808e0d62557c1b908812ab61ad82d8955710c42614aa98a06108a553c30f0b712a96397839110b92a8e1ae80cc95430fac5244a4b8622292a0bac34102e92a7e22984a4953b11142484a8f888613f42484a8387d60d7a516c601136f293452b49af88d60b742238a8e8bf310444f4444f889e0b422f1c2070139126623e85e2892f17e44db818b135d0ee62d383b888471264211849693fb10440a449ed881e050a4d9c5c902e9189e02680ec8c3b002c07645ff888e124a0a6c14d14ad17561e183cb063516ce185802282630fb4098414d8baa16cc0a645f9832a06244d945f7949210045434487890e05f22f8c40f056627a216fca490802) (ReplayFast.packedGroup 6 0xdc01a822897af20a44318bb78a7a216a5a4cbb70b7918765a4861d00fd2d26008800700fd0aa61548b490b292f561fe82ad02792cb61568b4893c70ab45964217842e278c3f24b8b971620f24f1c1f910791eee15c89e30f752f4e2c3898497a3116422a822e8bab101c2ea4b9781262e5a5e7c0af16052bd657a81e0886310e42188548979b122c2a446f78d7215dc37b4bcb82ae05540ef4bc9899e2c025b9c55116e52d965b2883c978f103459b89fd877e0c2c3c5405b93fa0c7404c805a978b128c28a4bc390c615dc41e46ef8a362834297440f881e27ec3774bc185c601d25dfc59301f92ef6114846304591cd6207873497770c2c03f4bb993c204ea514c1a9035e013c5144bb78c4a2ce25dac05301cd2ece059822c9763012c0364baf93e617122adc59d0ab52eb61e683c106bd104620889fa903f11ec40f4bab94020ae25d2c3e3174927b6533800714c11b26438802d0d91037606e89ec97530f8c1448ba5814604aa5d0c2d9158600e40e547b3852e05a43d94b9f801e008406543c5878a01de03c807697330a545a34b9789ca07825bcca7113d92d9e14a89f4968b0b9418e4a0595e628142204adb89da2b8c304455b8c46156a521c07d039528960a2805313d1277e14b80c100f604ba438c02d00d92186438819510e91f2614b87c8904f14bc115481f88fa15ba3f1ca4514ce07423e5c2e3080e0c62371c4070dc51f260b5845504550ece1fd82ad159a035c1d945b3881e29c40a4831f01ba16ca376c40f028a1bb44f44217842e20f23d9c02d03951b26008807c89bf06c439d42398982137a10bc80503620a5c3d9815f039a12bc14582391716085c1528577057216fc4f286c90ab11cee157873a8f8b01ec0e54375871e0dd23d9c23904b61eca3ddc3fd14851ece10b85770aba207a2eac5d507011eae14f824905711e5e04f87e28edb104415985f88ebf081c04b82288eaf09e4118474b8516155a39dc4e514491cd613882070ddf29c44f446ed81b229c20dcc1b914091b8e5bc83808d5f0b8c18046818c122ddc24581de8cff080c430467389c22e5a32bc289168d08e611c825503fe1f2a2e3c04b00a6044a083c107028915565b0862c8a3b0b8c18e423984721eaa1d9c9df027909ee05f8207173108e640282390aee15c4077886284db138c0424239900a0a2c10b823904da02dc10187c90dda1bbc2aa83b30f2e09ec413426d84720a2c3af4239842e20140ff8239016e0a940d88297051609b40af89ff0aaa0c3c0e6822900f61864311845b097e056413886250b22147415c86af16922b343398b190dc509b6145867f0d021ecc3dd83e507661db413d855704da14941388ada84f70a945d0426d816e1eec1f2867f0ab2155c257852509be2b6c13d820904d90ece14b82af15fa27bc03c807b07760f042e38b91004508e615281b1052e0a2c11c815f039a12bc25f84c104fa1d5c2ac86190c42188c2c78591159e1d2c15c86590cae2d2456a82af0e6908e6152828b0e761ecc5cf8b9d057218a42d08acd0f8a0ecc3b683fd04710ece06f8b4484db15543408ba5076612bc1364217841a085a3afc20316ce1d7c25783e90ab22e9e5058ace944713b45114ba58ab215541f287ba97470f5c4f84ba18c32188c5a48b608bcf03742f34b9f8b7e2e762cb8ace8aab0a5c0af8554903f161c40f8984973700dc03f4b9981b22b7a538c08f14e11556114822f04d214942578554972f10342b64b9585e20d7a50fc39f0662287a546c09115192e46091820713ed02361f48295172204aa043c08d010d2e4e0b480bb045d0ce614c8207015e02741168339066614ba5c8ca0b0b89207e3e5824710511d2e3a58b47103d2e360b48a60842f085c402c1f11009200e53380070a95183e5798b890881074e14b84c102d6074a2ebc12507a60c6418f82e701291096297822c865b02bc0608022842f200c10b881510c6153c15884e301de15c419686090562138c5c687aa865b075c277828b1716051c3c1897f057210942df860f13ca175c19683e50ab212bc13687aa971f14bc1174b8d8362283c2458b7716a7128c5a94b8b905209243964b89893a144a401cb89100517e61ab80550bf1200e0f8820310052e264eb8862810f021c0114b8782ce01ac0d74323858e0c8a04dc145013603b25c2cb7704f209ac5c1c22b045a00ec0b64b818dda1bbc220475787ca0fa43ab4a238562288a502c309095909b60d88297141e078c50281cd02aa01bc02a826d02be05a451989f7086a2dfe103802296fb0a5c4fb8a070412110210bc21710792dee14983e916ae282c2ac47e38a4a08c210bc863102a1f8c10b87aa96f30f2c18c4b7783be1e8c0f14b3389121522557c54f14720f54244851f06f615223c5c9d90f1604d23f6ca07155e0a0a3c1c2a3053e1e0a3d5c1f90fc91e8e02a8a328f1700d403f452383fe07e43d14101820208c210bc83d0a46085a364c3e51095148e26084bf095e08fc20684e1157e1e2c18f831d07960b943d58b33053a09c414585710aca0ae42df89e50aaa156429283e50a461b2422047ab84fa0a5c2a78a0715e6082414181c712551e2e3f68b33098212fc257828b047e15c428687ab053a0ae42de85bf13c227943c585588f5713842068abf04fa0a5c2a7856f140e1eac0af8ad516ea018c02a81aa96eb))) (q (q (ReplayFast.packedGroup 6 0xebe0fc877486f711045e58c0086f30f6c2188b6f0996144c251849b0f46152421f82090a3e146c1bc8239170a2ddc12d826b075e08c41bd838b0bae1d5a1d7c0ab01762a321bdcac315920c021bccb290629069610381a4837b0dec18a41a58156027204dc4e116c60acc090840d157e016c2a7841306f20a5c503809b05c6150429f89d30c1d026e159854f02420a5c50384e116c60fc42068abf08622dbc04d81a5037a041c3768a1b172506f6159854f02420a5c503840d09c22afc376816900ce0c14180850d0072073a0d2c31314a1026e5b7808f07e20ebc0a2809b01da0c4c0058207012e0b640de82ff0602069412d4379812613845b182b3081a1e7c17189d306f11d9e06f83a507010de60a283790ece1d3a3cfc09309c22d8c2188b6f0ef3132c2898767894608e22ebc0bd067707fc0fc876680271384206854f0026175c19d83d5062a0c2403a8c0100961274289845d06051d3e28982ff08ba132a166c74f16f61f6202dc299059a016a11cc79f04711dce4b783db0ed51d7e2068313155e2cda356c56f16e62cca309c4cb16bd0e0e5bf8282825f1dcc0f5877880b71034270812f0532016c54389ee854f0a8c4174239847207bc0f587a084731f440fb87a880b71384097805b054e17e411c89df0fd60a8c206832305320c7c18e83bf06162d5405782e7065a29740a9830f0ebe0732187c15302b20e0a11cc40d09c208e2153c4e1025e104c18e8a85128108e614c89fd063d04be11c829909c2103409785f9067227bc1718612825f08e409789df07b6153c2b88a7f164a0a9c3b5829d0d561ab45c88a8c847304bc02d811f0a9e0c3c1c587e3016e2bf42e3823914cd1f8e187812f13be1384206854f157e1f8c1588b9117962a323f1c38b025e277c3f1804b00ae0c14180849d05b11f8e02d812f0716277c14c8a450fc6299c5ba81cb0a1a01b440d430f87b615c405e8a7e84730ac42d189f70472057c1874a7f80b625ba187ca7f04aa0c3a3f5c70b07261e421abc35703551dae59280bd05560a9c3f547698ed607c40ff87688ed71de40f7876a92df0c9c3c6482797de122402b8a450fc62dcc5794383887e10bc413412f825e1594158829d00b60a64270840d0ae2104c1ed89fd10062bf409a87c5077a0c6450e8a8507062a5c4ce8961164a25bc11d8784952f17e44298a2583f21c4a417c28b0571206e56183068ee307e40f887708ebf08fc2578b20825f103427082990a9e047c503856f0ebe0244045812e8f171dac0fb8772825f0a643c583bf084a2afc104851b065a08c45cd812e8ebf1384206856f00b60a643af84e1081a10945e383bf02691d7e14c811f08722dac5b947578eae2c94153832710351d5e19387868bf31c7c1c98836884b1f2c599831886730ce4193882e86730e3441b41c3877a027205ec3f7054602f202dc05b0be106f6116851b0849016e0de8c0f00b6103415984e116c60a642a7811f140e0ce40e18abf14e1070e14c811f040e02bc3af8283038604ba19cc339157e289219ccb6f06723034538405b881a0acc2708b630532153c08f8a07179e0b3402d4269840e2b7a02dc40d0566288c2fc84e116c60a6412d815f04d2128c02d8a970a2509a60af82990a9e047c1598a0709c22d8c2068bbd0356207c2868757157e09a428f8a71015e146c04c809c977b0a642a7811f0566281c2708b63081a069455f851314e22a5c1038c08884b2ef42124c0f93be06f2605c3271065214e1c8839310a5302605782308f3f07e40f881ff0f3d2f3e6078144944b29c41038bce8eaf0a642a7811f0566281c270840d157e29c4057875693b707fc3d7475789c2127c28684410a5e0c243ab84ac8fa707c40fc87d290930e4441c4011802221220dec1bd056613845b1840d0be20514512808905321e2c604837d14d506f614c82b30be202243c5840d028a13845b18147023e037c4ed81bd16e6302c2a44c0f81be1bb4606c43d086a1522605c48914d51c4638881eb0e29302614c80ed0c3a02bc0974a9395262b6a586c3ef1619301e1f7813498032fbc600844090d7004c4354bb592da08ec4ad47c580262ed20b0c1610f8902d603d80b5025d301612c898482032c7c39a8a2f0201189e5ed8626980700c403640138032004c04a4c0194b2007404a4bff862e0bfa5fec06b034d2c2e2048b0a97f709540b28065034d2fe6102823d854e08f25fbc09103c1030e1f7829b00f6030a5fac52910a9085610282148cff19fc41e4bf38516156206eca7101ba008a528c48914a128a6214845f14512fc61d589d4842b0a3410a8be097df006c00a809496b712bc0e74b07852a2d6a2dac28d17c216d45834be5907a2f9441447bb855a1eea108c2110ac12ede5db882884171544105828297db006403e4beb93c2278a2dbc52907c202942db4b6185c60c12316cbe114160a3a108c2950c5218b41088b6097d3054c0aa81a8842b029c10a4be7805a01f25f2c241102911fe23f8440977f2efc2cc4211852a08425f1c45902dd27d609e836f0abd08462cb89e513ea08442e24b07814e2c1a5f0c28d07c6029c0954bdf8b7e2f7614f82b88b4706c42d14b5b9732282c57d4adb854e2d6a2d1cadb09da283a11ec0d707f608f42d1813c842b16d410a4bdb8016004c036455b87d20a542ad8ace97b3006c006807c806f) (ReplayFast.packedGroup 6 0x1a417a89d302d22f9c0e28297039606a452e80990a4a045c193893b125e07643f84117864e07c42ad8742817b09f42a78357035a02f40e240c78ee204ba020c0c702ca0102080c0b30d3207ac34640b383f207c4345409d800e004c04e8255017e275204ec05b0026001c27084a30a26040404e811700d22954059411782be0c1c0d582d503b602ce53089fe813b138402d8013000e128c2898101081a2afc0408037022e012c03481b3151a081c19980b3013a07544e9874e83ab0b8c07541b380ea0b8c49b87d310921c4208bc05b05c9040613e840d157e060c2a782b316c6024c044808f028a060408b829702be281c0d581a900d22f9c0808489127624bc2438934822f06041598037022e01a458f843102d32dbc265411784fa153c13d8357035a02f6255811681370fdc59280bd055610543f98715177217ca039c0370996008c29680b306c900de217843b099500261038aba800f001c00984e1081a0c7c18e83cb077e002402881d505ea2e52004c05b000e002403984e1063a004c5a283ab05ce28cc2708513081a0c7c185832303c208e414b825b12562f6403e8af3041200da039c4e105e60c72004c00700b6004c00484e1081a0c7c185830705aa074a004c4e1081a0c7c1df83cb063a1434177835f06ba031c113822505ce06cc0048238800f001c0b4801309c210342a78abf0136012c0ea835305621824045807305ea274c13e81c51456283c0ef84cb04f209ac1a7435380960bd403a409b89c2016c04d82b10c1202445158a0f05cb020448a409b800e05a42b8838b0ee5001e009800701220b940ea860902d21384039850d14560ac450781df04f209ac255809b069e132a0eac0bf018e01b2039c4e1056202442068513103e28cc158840d09c2144c40f81b9157e283c0ef8ac904f209ac24e807303aa0dea1a7c52d04610b960b480070c120ac427082e503b62b8a172c013000e024400484e10a260ac450781df095609ee183811385a6132a04dc45f0bf90026158840d0a1a207c51984e103720ac45e5840d103e2afc50781df04f209ac004809b0632044c220807303ab14ac5b84113877e0f2c296845706b9026e20684e1157e0ac440f8bcb0372283c00481df04d609e43048073017e044c0ea823080e7138415881df04d609e450781b91796103440f8abf093a110412d852b1705002622c8ab9156a1104063852b06c5001e0b4800717de10342708abf00260024025806d00ea025417280bf05e201cc1b1852d0a56281411c400989c2103413d856f04ea09cc133827102d2016c4f680090026153c04d81cb0471026e289800717de117c0b6834f017e026c2e38bc110d50d3e12d830506262afc18382e5069e2814295822c84f71384004827d0aca05a42068abf04720a5c4138304801305a4270840d04f6012c17b8074800f0024003809484f705a402d89ed122905a6159840d02d227a20e7c80103e220e20b4c4e1011e103455f8b630566004c0b4835314d6073c13d8b1900ce16cc21f84370a91073e03680c705aa2c740e74353957e0c4c17181cf04f6019c2d9843f0849073e313814482d30acc2068013028a023c0b4838906060c141a982d305aa0eac1ce835504b603b41178207039d0e260b48013081a138455f8b6305660c4c1c483ab060e109416a843f0dd90e261718313056610340098145011e13845b1842516de096c07682090a56002c059822f039f08b414b816c82d30acc206801309c2024c55f8b6309360e2418c89d314d60f2c0b48b19017e0eac517836082d31034270805b0936127415981210026153c12d8239052e073c503816908821cd4207852b17650e26159840d028a023c2708b6306260b8c17782f3084a14ac1b180bf016603b20e2c15308be071426543838b620c621bcc9e517e5071614b81c502d20e0a110c45d16d9086e14b83b6838f07e40ff87a680271384009805b038e2884040892a838f071c10d805b09c2004c206831f06160c74110892b17ce0b3650e81aa8443128c0e3c4e100b6004c206831d0be2086c1108239063e0c2c18483db157e15c45a281cf0a2624ac03e81c717ce00e41668307053a0e2c5928768839f0a5c286849d0366073c0e6800d006a09e413984410462146c2b7422189c22bd210dc4e10026103418f83090436057c0b38612843713840098af5081a1384009805b063e0c2c11c816903a701f4495411784362da204dc1130442045a02bc8530e560e34393401380260a5c04d840d09c22afc02d854f00ae0c644e983d30616074c2b28379140e150429f8af317120dea0e9c297147215bc4f6809504e6074c0258ba103a21434181437989c2103402b831907a6274c009829701362afc2a7856516de281c1bc8ad50b450de65b784e1081a0c6418583db0ae20254003804b05b20c0c18084a30711015e009805b0136104c1f883db09c215c402b82e3148a0b3413a82b10ebe2dd41bc838987161dac3b44379926e276c19c42cd85c60a5c270840d04fa1ab2009c05b0136104c1f882cd09c2103451c8379063201d41e58053071210e42168429002510e620684e11472274c3bc437989c20b8c1728013085a10e43bc42cd8aca016c04d841307e210342708abf0a9e15c41bc82e30a8214fc4e9837b093a144c3a784af07160b341ed851e859b0c9c166451f817a)) (q (ReplayFast.packedGroup 6 0x21c44f88a6082ef154c593404b920e2cbc44440058696001416d804502ee226c0ee88db031221d402588e882ef0d2c16d83d1078e0c6c00282db008a07740bb819510de012c469417783160012025c04b02ee300a140c89b0316224a023c2db0aa6011c477845905020d4c4784281869609f42578045008e23bc22c81530aa2154c23d8441001e05bc0b68a5904fe0f044398c0313e2044a13ec2db07a229b2023c89708d6001402281950316140c471887311aa00c4025822314560a4447b84910c0229340238ab3115905de08782fe800b230c022833b000900ee5258a13063d001601d82cf000901264818b2f1109001601d82db000a123c17f4005800a027c01d8bad05b601141ab83450cfa0c0417f827d06a100ee0028045007601240bb8357068a19f413e890706a20c0a13ec0450aa615440a98b2f08be2224220849b098505de002803b009209f4140835680931544024403b800a027c1e083cd06ca00ec1ce80450a9e05dc3e382378f9e14f43da4177808a0b44597888f0aa2153c24c82370a86236c241817685a3153c4838499134500ee19e8029088e0b442e4860304f900160228333158a0f341e0803b06ba0cec002431f88d613f42ff4005808a0d5419e831f165e22242358005069d0c7e18f890686af01144888b2f11190d561aa82fd06050d56022833b86221efa01dc04506662b1416d855306760c4401d845906060d441a9c4c30a0e031a1a8c459008a154c2a8815312220d44220848108f62374243890e86a319f417e833f12050c0e022810b90ce2cbc43b403b85b60bfc181810b0622011401d806d00860d3c59788ca869f26bc444427b8c0618042e48a4d04f50d2e16d80c686670ccc19dc0450f7d0cce02283110647229c597887a863f11ac00289ae862703e41ca42b7856e1ee2172c60314690b3e23182ce85bb00ec26a42cf808a15445628bad0a5d0aae25384f1097905ce0a9845902e50a06509844e836b154c2a882c503690116022886c846f15442a7848b0a8505de243890882e7154c2a882c508fd059e2bb882c8093118c2974045834601140b388f905ea01220b3c04503460b740cc89b711b5012602281a31136068c0cc819f008a0bc4162818305ba16bc47488db0aa609fc1e88281078e09dc1e08153062e077c484847303b205cc024823714a22432024c90911de24041e083cd08be118c483890b06ba0cfc27a85130ffd011616e8a4d0b5e067c0c18aa90c0617240b3831308da0aac024804502ee135c44a88eb11ce0d6418b88e4809315441e3854f079a22ac44888b105ca22e416788af070201242a684d7090622d2167c55307a20a041e383c102a60b142448a51059e117c23188ad11660b3445b42e5916208dc23a831e85570aac172431f82e622bc0ec831711690b9617a8a57115d0aae236817705ea295c47241678306066455486030b920b94233846d02ce0aaa172c2dd0aa2153c172831306460c7c52681830b5e135c2a8854f066615342418a5711f90cce1b482e1118d0c8e0c182dd0b5e135c0cf8323112a23ac18b89b711c90c8e0c182dd0b5e135c52684771146244c18b8a5711fd0c4e0cc88bc82cf066416280310aa615441e083cd02a60b3c22088d508c6059c470844f114a297c07f809706ee2a8a172c5510a9e0b94189831f89120df42a6431383320c4a172c19905ca0c4e463804911790b960cc819f05ca22f445f8237119d0b96162819903060b742d785530aa2054c17283131126076444f8485059e110444b845f142a0c4444e4313830605cc44942e58332060c16e85af05ca05cc45e42e5833222f40c181d905ea0f341788a7b062e297c48288f3148e22a216ec6010346060c55488c8859f154c2a881530586119422042cd88960cfc18882ca855711ac23688d68523111c22288f484fb111c53b427b8622113416e8001059d09e60518bbf174909ae0d18b2e84d30fac1cd89e6844f0a3c294861e837313a40dc419b8092066a112c02b0c21082e1448b4e8413048c10541e187ea1e720edc3f5147a10520eac407070502ae38983910fc10026055800883a70fd41fb83f30f2907361518b3e838b0a8c52741bb880e0e020dac48d088106ce1fb8b4d0b2906ae02c837e82d306ec2564165888206d4502412f86160c6a08bc019001601fa04dc1530135044e14b81cd171a0742063c3c707a20c6205ec29116a10276144812c8137055c0e6409386761e2a004c337001101ce5a5859d0c46290202dc45b1516132a02ac53d107101061fa8a3a8027001c2098586800f1034270800700aa004c02d8069063e0c2c0e9401380b6004c003805509c20c7417384a3081a0c7c1858309077e0f2c1918513008228840494041810209ec02082ed00e5026612a80bf17e1010616a80408127057c166408f8362072a02ac09d000e004c02d84e1081a153c2b884a3157e144c0478055009601a417c82f50632274c03a83cb077e0c2c1588bcb151a2e44039405589c2128c289827d081a2afc2a7809302be12fc26081ab00aa2dd4158817b16f9024e13e840d157e0e741d5838b0a9e020401b809301360d4404c409b93a6044c181409986260bb41a5804104d22a32049c3db0136031a047c4e1000e128c28984af04fa016c009809d0756103455f839d0a9e0acc5b180930112023c0a28181017a) (ReplayFast.packedGroup 6 0x1aec0fe868c872b0e5435086ab049e18da207c40f0d4d00860aa81530041104603e8686881f14a436c40a78c6a029c31743f1814219321f5c29b00fd0f7e21d842f0536130c04d43d983f2080c34843d3973a2f7a11ec53d04790f4615182a50cf50f1e1fc857715e22e743144205840a16d21ddc2a50aee063e14789f3031d0ede05180a50c910e561ca8245048218e21cac63504921a8a1c8c1eb0d310e260aa815717d2141c0ef43838afe1af21bec24117f10dee2a08354842b090410a417d89c615ba09ec17d02790dde1f3820a86e30f842dc412d851218a42cb812c86db115450d436b87221052137c5410a7e09ba1b2c3f507b215d42c6828e86c70b8c0dd435d836201e40458afe86af13b4510412b851204ac09d43558812159a1a9c59713ca2d9c4fc855686670f8c053833280df13ac273826e80c3019c0308022800b01bc01a800486a327a41338134869f0f6420a4005800a27aa0b2c00502c90cb6002832c81bb001406e434b800a179a1a4c00516f10d0600284d88633001454642c7800a29c2043c005010d0b1600287ec8587001450842ab800a2bca148c005163d02b600280ac84ff001452e426f800a1102011c0050045003e1ed83f5001d089e1f0822684cb09045ee42338f9e1dbc1d987b483cb09243dd41b385460a241ee81b30259078e38687b1049e1ee2005c00b0465076642885791065074605b8aea836b0dc44c7418f850a093c15c41738b0a25ea09dc28904fd01f624b818f032206144de400f8b1a1562002c26f0dea003c1f6807d000a15c420e400584de001437a407d84de100437a404b87c20cbc05282268077111c2358490801f003c01d83e90c9500ee1f2800f8d82003c13786f500760eb4321826f0cc21b441448b470b2a16642ed811b0dea00ec1c583a105221bac05183f9065e07942f540219376062c4da401d83821142007c00f036a1c0a00bc3111271003e18c800f03c61bd2007c3190692008400b82c302e6003c00e864b0c8e04741d683a7074218c4328804b01d2195409d83df12ba0fec1978aa70b41007600783190692007428281d8803b19d40b98021002e0eb41d383a1173e18f436b80e90dca028c132400f863205cc2a78349001e007409082c505560fac03e81d1058e2e7c1a083290da10d0636b863d014624b218cc3410dfa0c64002434980760d0637a832b064e1b2a19dca3f05710c860038672858f0c8459e42c582420cea0dac2c5058e10340da433b8a9e1042199cbe10bba0d22191c05d12990c8621a843d0a92151418fc2b316310c6e205876682572804095430385161eaa025c6310caa034c323403b80960c0c01d841e809729241f6841f0ae2012a0b9c11f07da05ca18cc5730e050c0e16282c305fd0b96063896085a30ffc1c042c987762762132c0d3128d012e0ec80050cb2196c192864a800b0764002804b07da074632583290cb5012e0ec81d1000a012c0b98584809723440e882c7059219841f68264800b076400283ed0cc100164bd81d903a2001415582c505860bfc01dc50b08022afa002c2c5058e0b0c1e380051186234446388bb063200ac28585091192012c01d88ca84cb10041ea41d1823e19820a8c1d116cd053e0a7815104c90b3e04f8b668557106420b89fa85231bd41d386dc850316642ed834684ff0a9415c41d9801e049c00e807d0da20764161893284fb2e742fa426f864e1b420f1c2c5058e1b44192840d036a1bf20ecc31102d907465058b2a836b138418c41898a4a027c04641738a9e100c4fd416d974e2caa085c293096e0f6c2ac40c7818e257c1b78996818f0db41b5896480bb01744a5833f129d01761a18341131501461f5841a8097064446440498892064453b4047852a280c5954045864e2132002c00502a6011c22c817311da011447d8311018e154c2a8847b0da21102022c00502e601145978882808f00144638045008e012c085804911960b1402285530aa2054c597845f088212144454049808a01244788b2f1101012623484f7008a111c17a84910c061724024861700a20d5c5628322809301141e883c707820f34024405188d213dc22384910c0617240228153070e00044658b2f08be06d42d6887e8097011c022804a808f011c02888c91186011450c831109fa12bc16280450aa615441e083cd02a60174242844108c605b447082f503a223620b6c18b02d905be0ec82cc82db11b427e844309260bd430185c9062e226416688a080bb237c289818b0f7901460238879062e21a2023c05110e60c4427984cf095e011413f8277008e144c3fc87bd03be2b04430405189e6133c25782c5008a09bc1e08153006201440c4851305220c4417a805d04fa05b4443846302de223202ec7bd099e09fc13b81e300ba0a02148c051058a09bc1e08881112e09f60378a6100da008c05489d882df05bc16641d98b9207620b6c881006201140b681bf08d2110c18882ab064207663018a8e831313cc25788ef062206220e8c35d067e21120c4c8ef099e0f041e6851305ea24040c4846312160d7419f88428313133c022827702a606d42fe88db141e07643fc4177809a2cc20b7c5c905c9011e0eb81d900ba21ba002c047008a154c2a881530696001422c847b14b211040078ab902de05dc13f826f03a2062418886d08313003c1e0827d10ee)))) (q (q (q (ReplayFast.packedGroup 6 0x25a4224814b14ee265a0c6c027031a2ab44d4418d8296265c235892505f226740c6896506b2174c3038503153906364928027007a013407f818d12e60664036418d924a009c04b80ff045226a4222804d0296265c0cd8183031a067c4c1422986b61832108c18512d1067e23282dc804f249417c802712d22b0c10989a1124a140c0a58997133a11ac0138969007e2544108819f044626a422284910c0229341ac8ab312c9084619e89a10a0626744c1819501f6108c30086050b3e0e6410883270f7d08460cc89b712e5052e1788924804f250c1098951004e24944d0814b0b56180c0c8844914ee08420a5c191029616ec49e421385f62492108c2f1132d06164928211132e0614178898c830b250c1088997044a250c4928211132e061423984fb127a2ac41094225862e269a109c2f7134108464928185042228b44d04211830a250c49e802d136e16a411282fb131900ee13d803a82fb0a941fa821082ef16844f2850117e5031625080c482cb00bc0bb4159856205f2085c57b02150046008861c82af0d040b2412788a628a2062c255170d02f6198839d06c5026e19d8414806f00dc1e386bc806f1af434a843b085e02f401b81270cba0a6c04d84af0986020c115861913c2031432289e304d218ca062c23f049e05640a986a7061e03141144127806e00340ab81530036049c10982971485084e353824f0c7d00de1188127001a055c0a9801b006e099c5214037846205540ab81df09ca00dc257816c806f055c0aa81df024e00dc006801f02a6277406486a7159e167431185c50a4a16241094231887610dc217815502ae10fc0ac865d023e0a6c04d84c30462077c162850911a108c621d842f0cba0a6c04d84c3010612bc15782b5051608c215ac6330cd2199418183e506f102f605e869483970ac414140bd83fe02f40e5865d05120ad411f83d304061ac215ac20302aa054c5fe86828397054c0ab8bd90396099c20c40bd851602f205fc255017d02f614d809b087610bc261829b013612bc0ff8083017a08c411f80bf08c508c6591821d0b7e1b4c4f28230817b020c25780bd0dfe0a9415a82b907620de61bc85be856b05540ab82a5057216f42df862513ca158426781df055e19a4118c3e517e502f604184af047e0ad4118837d017a18a44f2822a86fb020c11883f507f209a4338866f059f0fb456b426982ae1cea118c6890cf60abc1c440bd82aa055c2b084cf017a077a115cbf307ca1b3210ec44f1645085621886bc83db0eb420f402182aa00840c281911385048629b837c817b0abc33b408382aa055c04140a787422922046c0370d79020e1588438806f003400f8083011a02f41cd80cb006e029c1cd840f085e10fc297894e806f10bc04180bd087e0e6c297808d003e0034065822b006d02f60468083017a048454c842f001a007c21f815301962e3a090c0bd011a020c1ca842f001a007c21f8531019209a42078458817b0234041865d085e003400f843f15da07b4046863f0106085429b83ff017a0144046808307fe10bc006801f087e05640a980cb0a5e08c4133856b0b060f6205ec1210cba020c0468aed047e0a241e882b90b7e165c05e8441084a0f8c5b340bd8cba020c576823f024202f422a821d043e09a205ec65d0512110c046842f001a007c21f80cb0a5e19ac11580bc82431974041808d042a2bb431f8537059e1bfc090841107b10b3e11f82a50276110c2df8597047e11545ab8297043a087c134868e842b0234041865d085e003400f843f15da07b432e8083011a2bb4167829d042a0ffc21a854f0ad6160c1ec88cd140d10d614f82a50d6d10462c18b3c859f08fc14482b9084a16fc292859716ce027c134845f04560b3c094863e87c7149421a42cf8d8a01cc3474215842a2bb404680830cba10bc006801f087e07b411f828902b2054c1f183d9024210f415c84250b7e14942cb82cf04610f6614b83d887c708fc37f82a508aa0a5c10e821f082209a436a81fb0d1d085621b843f15d215120f6c531019209a422f41898aee1bfa046c08303121b6432e8083011a08541f1823f04aa07b4105829d163210f2208c3e3041507b62bb84310dfe1a1c20181ed0d3908560c4840f0db21a9c10a86b283130e8c53c408d811a10dc217815502a62ff42528410811b10bc21f81890a62020c32e847708f6023404f82690db218b4353447b810606241ff84cd081d11de2bb86ff08eb100c1e3c1f10d39062605f8297006d020e1e3865d0312160c21b843f0a92254a01bc695001a006c3668037010612ea0c4c18908621be423a829f0d6511d602384b50d990626218823f0df207ec34a818908c71a9c12086b283130a5c0c4445f881e029c0464459814e255a115c15902a618520c4c15902a608ac0c4822888ab0a94144815902a60fa42bb84250f2e04aa05fc15902a602fa1e3c65d0dfe1b9c359853d078d11462c18b3a8807100c588444f97d616f205fc229017e0c3a226c3a1083d098e0c782630b6d10965d782b882430484212444385122eac5d444418c8a2ea436f443d85460a7c332443989c6077a21ac09f04d102f659185bf0b2e2ea434782a3017a2ea4362434f87260d3a218c57d0df110962a782b3140d0fc62bf86f0876f160437c40a7876e029c31d43b7876e0fc4352441982aa055c570441787b2) (ReplayFast.packedGroup 6 0xca40fc81f10256160c34f84df0d2d04ae2c2869b14461a4a08dcaa1020a04e40b1812b0236052a03fc2e303761b8c2ea8335066e142c5ff807f05ae00da0a5c1050cf21ba40ae86408237046c16082bf07f217ac09ac595159d04ae09586bf020a04e41fc82c1057e046c1f485eb0b2a195c367412b8dd21afc2bb82a5025604d40a586da82c704141f483e10c9e2a6c336412b820a04ac1f4813882571afc082812b027319e454d865e825704e42bb82a5051604ac1f1842482bb298c06f8157877a0d8a094c3e905760b040518281025104fe09f8ad30b4a14dc3158bc902a70b8c0ea414b888604e612486b4822f02fc1b084611639041635f8117083e041409c814b022e29241df83bd0b0a1ba417187cb14f60b7c28584dd17fe0c140198421085a151209cc14b022e29241f683d7077e0ef42b8828b0b0604e42ab86210b1e054c3638b990ca5054e3e5856314f504e620084cd02aa18842c7813902a61b6a0aac28b02ad052e08b8a4907da0f5c20084cd0ae20a2c08e82c1057e0fec2f585950c321d2c0a581550b06055e37d8afb0d9d0556370866302a70d0c5b3414b857e047408b8a4907ae0b041fd85b90b4218a415189f4820b041409cc117026b29241f6865e820b0414374811715da0b8c20083e9022e047416082bd057e273c05383bd14d629ec1c08563019e1c041fe83b917a9041635a83fb023a0b0415e80d706e6177c08283e50d9d045e1d6864107420e9c08b86e907f61b6c08e82c1057e0dc208bc3a1022e0fec37441178bbe0e2c37482c1057a034c1b9410d978615fc5e185751081041e12681e2820b0afc16085b882030e4c14782270c420ed42f6834e81e303c41228249101d03c638c82410e3d039e5fa8814819700d45f680ca81bb08bc56481188193005406480cd00f2301a015c29b02690036006802a800b00340024061801a0182037c00d00dd02fe006826e816700340ab40ad801a0cb2046c00d01b9021e006834a810700341a4407f801a0d02027c00d063100de00682c6805300340434023801a0aaa010c00d0521007e00682c2802b008c006c6bd001a15c40b1400d802a003410a80ad08ea1af200dc3ed152900360068183086e10bc01b802103ea079c25280830d3100560068117006e07d435e400d801a005409c8413009e055401b81bf082e006c0f58b970d31006e09c84130035003600a8139001a1ae400dc04f02c50036343808d002a10141f68a9b083a15c401b81bf082e0034014826713b20434059400d811a00541f68405083a15c401b81bf001a007c00d84cd00fe17ba059c15502a6128c0d44029880a05540a9814514c6041c08281a6802b023400a802907da02cc54a83de8167105c0418100805302b40a58029010600dc0598390805310ec21784c50b16054c4d2896b038200da00ac687011a005405f8677022e1af431f86b300521bfa00ac08d0d6610dc21f8545000210bc298811702aa005400f80e702ca26ac0ae8587059e03c20b2c42f087e14c42078677143e1bfc1d986e682bb25c411d896281cf055400a801f072a039c12c8bb4811b19740b286bd011a05bc0ae803703d2161c041869c82bb054c0ae416f82ca02340a9858b02b9059635e808d07e105764b58037038205b20a5c1bf006d013e2b8815d009e2cec0a5416383f200da0aec6670afe19c20adc275079215b200bc0171265052e21d8437085e10fc0a586bd0afa2e020a5c3b70af61aea027c04f0ded045e0c486bc81f30eb452440bf853202fa056c38307e21ae2027c57f0aea1b0a024c16309b500ee07c8920805702b4513402985160792013c17917ed007650c81aa80030004492400385920512000c0011346000c4b9818512d224f44a181c91501000602489a1000625cc236803b004e263422384ff0926180c30089430b9226dc4cb8a4b000213e411240038076009c4c6804f0006119c01489a3062200744b48199146500a602489a1000611ac4cb850305ea267423489a70076009c4c684470952108c30185c90b562adc4a8893d022e25a4015815b070e06fc4d4845b02fe131c4c18509005226b403582b6822f066459740038092268428180030076009c4c680491342111c11a8311134624f44a18ab1150207244b4402982b606fc016811702b9000e013898d005624f44b48199165e268c188803b004e263402489a1088e24f4015896903322cbc4d184ff0926180c2e4802912a22b144d4800305760b2c29384a7134e07744a1403b809226840b2803b1346060c597893c807701244d0818b0322065427f892512e625a44c18223135201244d08027131a05fc4d384690076265c17a814a807701244d08469004e00ec4c64165832225a20a5c16f133901260a589730422249402482fd13390126492804905ee0e2c0ba8951034206340b2838482eb249417b8997029625cc013898d14ae173c2e481750622268c135893c831b260c0a58973124a012417b899708f2009c4c68ac513520cfc1898a5f12c90126492814b009225ca0a5c14b033a24920a5ca371249009e0138213134101260d18210804f052c4cb818d12d2009c2e986070091009e0cd892505f226740a5899708d6009c1ac816512c9066e0c68969124a0be44ce814b132e11ac013819b0c0229341ac8965128606144b98155000a24f20cdc183031a)) (q (ReplayFast.packedGroup 6 0x214587857f101e2cec0a48257012a037c3dc82431039037e49f89ed12610256003857108260434042814904ae13840ad895316761024587857f0a9e02541f7802b066201bc49f87c5037a0e740dd409589920584015806f130102262bf8088810b021400380898af620fa042c57f000f001c60540138026186a03fc2ff00660c1203dc48908fa0c12024c3270e45008610181f103fe1eb2003c07f00420a5c03d808900920214003408980f6001c0d982030f35021613e81b3064e0f743c783f5054a2d0c5ce838b02a501fe03d8007036607c43be407b808a137c03bc1f1064e1fea03ac38b0285001e0038071864e1d62012c0df010900860388095073a00840448025064e1e1c58b8834804b01c404a839d00420224209800706620d8c20382e306fe161c4cc80e5064e00940eb84e50a2a128c0ff8059029a25d2012c40700fe01d403b84cf0e6605f43c04021812a0e74198840705c60dfc1b18071067a137c18d818100f60964037896d00420c9c4bc8a57004a0b542e789b312ed0406270840703620564158853f0a822ddc0598023093e144a04ac007064e0254422402b874a00aa04ac8110c5a1d62044c4e10f960c2c1e5840705c6274c18e8a7b0dc614fc2a080bf00a6008c24e8a53012901fe03f81b303e21dfa03fc1f10e890086171840700fe0084044812e80e3186c09b8070810b0d8c19a82e3070a021450486e2810b0d8c19a83cf079a0f2c1de85f10202019c0424137826e062c0a5413780d6249a078c24104090396029894480e3104c03840c984aa2d4a04ec54f0362072a042c2e30f961abc0ba830480e3162c03d404389c229aa003c07108120a6c00383ef0186010c1cf8b0d0172287c169813700f203345448ad914ea0ba404e4043823e01c42a78409000e0cc41f783d50186157414d841306d22d7405889d90192010c18482eb00f6162c27784e104b201bc4bf897908e20b842e8860b09a2129c4be84c1017e0e741bf407b980a01be03d80f11039001e0388409053605941c58045000e0c7c02484e100570b8c0724007808a05941c580710536001c03780490056138417183630f8a0c72003c04500e213841908007010a0d541bd8271047e14fc01180b30f92143a0c5c1ff04061f320b7c20303e2201a0b2c071053601bc0b280490ee5059603880a58826052c4eb832b0149058e1fb878c829313844a9837b0a7e008c059849f0a21038e12c8980814b0c9c0f887f8808b0cac0224085800e13841908953130a0dec139853f04b6008c0cc407b81e21c74127880a80df01bc038831f064e204439180a5108901be0a48071063e01bc51181f10fde092438b406f80e2038c0a482b308260cac0b283210a7e162c4158085053e01bc03d816b16b62c820a4c071063e052438f880f014a20da0b0c80f0a5220da0a4c07105660c840a5407b80f201ec01b814882970cac193883082830a942f985fb165a16440b1409d853602dc004809c827f0ef455e4105963a29cc0b74101806e0cdc18a81ba814b029408040e183620a6c0b040db850a0992066c0e101b5027609b802980f200a2038c071011901de2038a7c80e301c41fb83db00ee2fac1c58b4080ef0ab41fb813e80570a6c1de83370056276403d80cc80e325bc0388076811b0c9c4284077820a023404e807704b2104c2c389850e320924405409d820a0234209820d04b208342c384c9130a26ac127809c820b21040828071853602c4061803700e104160828077101d041604685f906ca20da046c08d12dd01260d884090562138c0ac853f0a822ddc01180490165036e06d801481cb01d407086e2813b14a43934071818601c203bc0e313be020c01b80e5004209fc03b408d816a2c641388b1b01be0224046814b1605021e14d81d0805301ec00a401f805205fc0e78087003e20e40c8875d0f26100c0c7885f108e0274412401f839e05fc043801f020902a61f48577025a2ce2043c18b107100a60c6883880070abc0d8829b016a000c0a08029010e0f144f4400381b202a4001401f803e13940488af5004e007a0c1c3a900a102d614d80b482630ac4190410583061caa04bc519012d03b625c809789a6182c082401181da004404b81308333057c4ee4183839e20e40bf8199031e20e40c8817f039e06643c9818310bd0666201818a832b18242908bcd141d06460a381ce831f15dc42f4105820a109a0c6c1f90fc1062e101885c83130bcc28a4077861601da0c2c24915c9060e14581e5104905fe42d8327108d02761f382ad06ee0aa404e417588ae01ba0b2c40d02c9052620580210291054e31481438abe158429b84cf02a501c6205833107de047c0a189e906a2008413b807082df0fbc198839d06c105962b5856f09c2162a071c33701c602bc2f14105820a0c9c3674141855e00a40a041638af20ae2082c1050de505761b78b388237157408d4155886600020a5c0a9011904e62c2841e82570b8c16f412987da0a6c2cd800513b1046e219853d0001041608283a7023604a436d86bf0aee0a941d683a107160aec16082bd057e0f8437486410cbe0fe40c783ed0d522d5404f83470bb217ac46282ed118104a6380865f07da2a5437d83290d9d046e1d683a707161b6c0948640820b041433c810502721afc08d8aed0d9e195c095859d0c46055459d87008257) (ReplayFast.packedGroup 6 0x1dc0ad800f0006001c08d87848193013c03b815b001e000c077404f809e001c0ad8104809f056c0078071023a03a4027832703fe204c06487c0809f047400383f300e2056c142804f105903a6195832701d1047603883271069042e29e8784820b0ecc193882080af0fdc0ad805681df01c43ce40e980e2213a003c007003d0276074809c81af13b41588680800f056c003800e80e3035c003807700e2027420989d701d30ac4271819480e301dc06b8c0b00e20c9c0d98a230f19035e0ad800e808301043ae404d809a03a2062c0cd160a005204bc097108102ae19781908137050c2ca4099866e0392044c1990111025e1b48054809303cc024409387de0412011c29b004501ce1cf8118801f0c9c419807303f2003c3eb82a307ee026c06d400f83f2003a039c1f900e5015e31485a10bea015c20a4075819e04f2039c1bf0ee9015e0ae8bd4801f003c3ea404f8482025a020c7650a7a1d32007c077001e013c04c814700820ebc05580418082013c0988041082601d2020c05700e60e2c0078041016e06040274073801e010403980d701262e8c06240d787ee0f6c20a85f513ca042c41f40c5850e0fdc20a814103f620aa049c1fb10c901ce3ee83db0fd20a8c0ed87e70516067a020c0d700e6024c0208413018a03bc03ac58700e903be08e80ee818b0ac4190800f023a066c00f8041018a182405f842b0371047602b83db162a165403981b317d62102077c32b03f21d4a039c1470eea1cdc039878c81af03bc1fb809303f2035a077c14701de0fd408e812f00ae1ce2097c057034d047602b877681df03bc3ba40938e8206cc3ee404f838e302a020c093038e010400783390012019c03082e3080e013c09740ef8b961cda06bc7dd0b961d52055c1470f11004e00987b8814b0a8c153809b969a16f2049c093001e104c02b8587074a267a049c01f028e015c119809303fe20741d98840812f035c09e4057882604c44eb404180ae104c2c580ef0081015e09880418826161c493401383ee07fc3ee400f801e05ac0098077039204c4009800f02d602940e44013826a01dc209810d02620222007c077029204c40a6814900ee04c4009800f02c60104055872300e62d743824041802606fc0e9800f07b610542fa859716ba058c04d400f829201dc098814902c601dc0eb81bf09de004c02b83db0e16074c08e84150e6217d415689e503b6010423787130526003c2ab814f0966112c04b41a1826a004c0d581a28293058c0a483db037e06840de85f513ca17cc4f081d115b61c6c520870e83a31c2452087068343058c0098721064a06820dec3f3002606f20e7c1c90e55072e0fc87a483930da4219800102f305e4398409b81361c8a0e0c07f176103ee07d8380837f051c03b41bd882a2a94192872283571c6c1d987248353128c18241a783c2172a0d1c1350e41068609a8728833f13d4007419d900210cc00088090a7a1fba03bc0771815066e1c6875a829b01240a641998ae209b4086413b969204ea0c6c86308662edc0004185871e09e20c0c25513a905e629e871c82cb0b8c53580a680df1cb40b28185031a1c7c0378722815b12bc0cc406f89be1c2c1f2818100de07fc386406f8aee0a2c056806f043902b627280270aee06c40cc89ff095e2fcc0b686230e0a16441ae8029054e02b411f8178831b063438f41918a520cca0c7c29506a506360f887168317091c38e4185944a1c7a0c0c4030e6105fe2aa8af082fb0e843574107820e1c7a0bbc1470e11027608f829b0139059638f82030e5d058e09a815b864e15fc4194135864e104c009817f10420f6c0ad85fb0b220c0c419404987b60124193813502b617cc3128851159a20820adc3f306d505660fe87dc8287278456d881c826b004c00f405580aa2072093cacd0f0903464f0813480270c9c39183270026049c0688c0b064e0a2c3c6882107ee0a8c0c241278ae207642048b0f02b620ca068c1470025026e3898b4b0e0901d62728bc48093104c08640458546110a021c1e304a214d2009cc0b0afe0c9c391832718160a2c009812702b20ae41ed85c30bda16f4312885107ea01d45a1401398160c9c00981650092011400683db0286010a022c3db18160c9c00980490f1a2134410817701a1010e0ac828b02c6026a009c0130089003619884e1080e0b8c3e5851d0086274c006417b849e098a0bcc29715dd021e12a808682370da408d404b871e012a044c08916c905d61f680f882d7001c00f41698512109209ec2a30279003e2ba800e801b0c2c006416585420a8c3bd415b8b0221320acc2491041049e15082a50ff9045e1248126801b0b8c20380bd073a014c006811706fd004e0098b3a82a709243eb412785122f7206fc30d02d1004e009800700de096409380df100624c2093c2590826001c30d858705c6101c2708b6313a602fc24e8513024e08e2047c03305b1008e0bd81b1032e05e404784db00520824011414d8aea1cc2015c4070055052e4288b990ec903ee07d838481cb033407241498af61cba0a1c393108904de2168a0c81f70cd42a2402f806600bc1af40b39232247c07d8920812b10a455540858646266c1a28986800f001c04280950ae2104c08689530ce614fc2a08273004602cc0b589dc81cb0e941b140df80de096449f4095800e15c4209810d0812))) (q (q (ReplayFast.packedGroup 6 0x15c2518915006a05c40378056806b09640d74027801e023412c800f018a009c0778949009e00d4498404f801e023405c80ef018a009c4a4853312b601c4027801e80e302f4003405f809a034c4ad404f81a60322015c45d011d00a602f85f0800f023403d80c5005600a40388007009e03c404e407b81ce132407480f301c501de0958bff02c9009e013802880eb20dc2be885680cb0ffc50c801d05a101563e785770f7100fe01f8832804f02840a14013838e004a010c073001e0084063806480430154010800f003610cc045802700ea2452013c067004e018203ac43305c60ffc03d817d01f600e40664055801e008400d81ed025617342fb4021801e006c010812914f60212010c60900aa0082039c7af03fe07bc3fb404982ea003e0248057011a00ac00d8025001e01d400f800700e615c42b480710192048404e4075801e138c5858571000e01ce07780e500520ddc070400f81de023405a8077021a001c01480c9001e0ff403a807280370eb41d2801b00520eb40468071075a0eac1d2801f071602ac027401b8036007a032c0a5080608e202ac58312a500de12a803a804b02e401b814708a20094219819d000207c402a40378172051c0108025003e02cc54880d90eda17c4202803700ca2fec0c180b7013102ce1b480b28043008409d40b9828e012205bc0b704060582059c433000201541018134814b02940ff820103ee1f6a052c0a503fa080c3d040a583961eda042c01f0866000402a81ff046d011e035803b8166011c052813f023a040c0878109047e03440f680bf0ae204a40a28061007602140db8a83020a048c1e0879100ba14943778219043e000405c828300aa010414e8168824703e408e4105899201743c8403b821e047402380bf02060bc40a6801f086600ea042c0a501661da202ec05d0109011e052813f023a040c087823f083e15c409c8a910e6e1e243c28105053e011a068c12502460182052c13f023a08fc0a7801f07f605540f68571014a02fc3aa884101a2278a0aac157021e047409f8155083e15c44198159960e20fa0abc23f021e047409f8155054629241eb841f0ae2082a0aac75503fe080c39e414f823a040c0878157149105361ff82f102520e020a2c1a504ad04fe0ba811c816704240878103023a019c059413b827605340f987a8827705343db40b3880a05141388a490386020a039c10d0276071403985370b7e0cc4059411d811a095a059c13f016502e61d1811c81670fa40c7403f8aee214201dc0b905c9008e21080a6800b0bc448a8005143200fc01d80030a96008c530403b85e2245a002c14f05e2245c00282f1122900161768a19032e0bc4059803b0009053e50c819705e2247a002c005123504f609e891c829b07fc10081ef0fe9052608c80b30005049e0938838828702340384127871e20da08fc11f024e062c38f411f823e1c320a0c577054d035e06a82490309031e0d880d6816f205c294885680a72a4402985f0816b02dc0638289016902de142828d016d04f643e8178826b2194568882a82671f0c29487b0826329ac4bd412f821a2f4a012c02507460e7c18f8073004a0e8c0464073821a01ca094c3bd078501163c688330eb20114422410188ba040208fc11f0f71049e129824b1039047e12982490f6903de48c892101ee246a08ec13f15ad0446152817e812f0a6456580c30be20014548405580aa025c41d41058f3612d43c640738b0e01ca077c08d01dd03a607980e8820300f416c406f8a26299428b4003800601ba073c00301cd03be0018be481d3000c5c540e580061e0a070c0031095037e0018396818f000c40640c580061cb205bc0030ea102d60018748810f15f43b1405f82522a42014c0030ec1008e011801b04aa021c05b801f040e2bf405a80790052033402f811081870fb45aa40bf8b0607b205cc0c7036a0002049c56301be02fa015c01b003e0b3c01540898112056441f40738006132407389aa8057006c00f83a5005602e4198809314f500ae00180e7099201cc061801b003e01cc18f840900ae2c3c015407380e6008c00d801f023e151c2c3840901c2031450f8b13161a0b545dd834c81c301ac12b40c58006039c04cc4c9124500ae270802a80e7008c039806b0131030e08689aa80e7006c00f80c3017201ca061c0030992039c5f289808133001c0018522804f006404c402382ea000c0748587021a01240d8801b003e0d7402b84e517ca030c07384c9138e095c0708027018a09c401181de81870cc406180e481d3012400d801f0202275a024c049000d006e00d8b090119006e0ba801a8113080c0fc87e68037000c00d881480ef000c0c6401b800e006c02b808900ed027600188288113000c2b8810d011215a441481210f3101de001800700ee039c0fc81330fc901de003807703f203a203bc05700360da404e8587086601dc4e88133099103a600187e48193000c3cc408d8006085a038c0031029006e0ba801b0093000c402401b80e2001c1b4801b009101de0018bd680e305d402bc0030cfd013e0018854801f000c4314007907a000e03b8147000e056c0278003001e2e743148126801f003c001c15b00060f6c02780070766015c5ce874c809f01c40464049812e0552007c737000701c40248327000601dc038815b034205da001c04f0192) (ReplayFast.packedGroup 6 0x20ac0d8802b01b60d5c0898816800f00740538001000e215c1948844800f00bc00580490006002400680010b0a001c194878c800f01245488053000e0042006c00110ca20fc3cd809702f6205a004c55d0011002e00f800b01a60fec00683750a6e003c00085850c1205ba007c001004a20fa006c0010bbe17844f285a7039a2cfc41f883304be2bea005c0490005002600080b8800b0a2406b400180022074000800500361d340b3800903f21f5a004c0770046023c000800b1046028c0f887ef0c5a05440d880ad10150016007823f0002013c058882d000a1c7401488230776202c06180af053202ac005800d03f2002403c8015166a002a007c0770002013c058882d000a1c7401488230776202c06180af0182027c152828b00ae0e2c02f8571057217042c9807b01fa007c067808310f90006000801b1082046c007801e8003006c000800f80f60034171800e800301dc002801f003610cc08d81cf00020a2c12480d5002601040c2808f10b1004e03b801f000a006c0e780d50492046c027805f00ae15c41c583030b82164c07e808f013e2164061804b1031003e03f8020801b128c005c07309ca2bd403980910026137c005807b001a007c03980b3000a00c2006c073036200141b3806d0f66003412e800e8017005c00c8037000a00e417382e310e2002a00cc005000600dc0398017007200640d882e705c6002c5ed836700da1ecc026825d01e90066002800300ee005c01c8051126e0b8c00f8127071e1f0c0fa87de802f01cc2728077000a01bc28680170032020436481b1014200ec00280510196052200bc005023e0064002803700ee01bc28680030ae201cc272805101a2011417780168077044c12e400b80e6139403b80050a260c1c0018051001628c201cc07309ca001418281c1063900de0a380728063096c08f843301d600c200ac06900c6005201ac0870ea900ce2b880c6801700cc01e800b01ed00c609e8928805b00b400d803e805b21342be8832804b0ca4419400f800a003c4984023800a000a00ec08b0085006e052807109c20624064400982a61f72002c0bf000a01243aa8009173220ca004c0250f12026c0164005804a00b4024801b001200c403584a300460c1c002823f04aa007401a803704c20a24142823d0e8d00de1fd8577028204442df8b9d008100d600e882d1526052a00ec28b0f3a00741fc810b022100c60ff80250ede07fc02a87cf005a13bc018804903fe1cfa018c1ff03e20fa4054816d025a14ec29c87bf16021a1425880ec805b002400f402980ee023a011c01b00d606a200ec5770f39002600d8009003a04641718305060200f402d401d803601bc05f8067003a0b6c01a80208013011c00d8b610946002412b400d805a29840068a808043023402b80c505fe026409b837e803b01ac010801d091e00a2010c01d0042262401b8031004500de17b8085011a031400e809d00760dfc1c089c5137201641b680ff137e2724117818702650086042808d003a0084062809d06d203cc01482f706fe0db44c78993006e265201ac50b016d008e0048be2803b00cc00e8465004500761788967003a0bc401d8978803b0bec178899100ba0bec046808505e200ec1b480f30892064c01a811501be03142f4801d0c0e125401c4035810a0bc401a405d810a0bc402e8959006b03fc01a405d810a0bc417d89cb0326083c2d586030042273427e8422807327044aa89b1041e179406f4037859a285c06f400985c6002417d805b00722452004c08500ba00245e88037060100260468085018a0dfc03780090042019404980610601019604e808d010a03141bf836d08fa017401085450a420194180803b045e08b414b8ac680cb09545ac80dc80bb021404680bb018a0e0407f830100b7115c0114035818a06ea015c2a30cae080c1bb859510ca2cb44154005835a00140d74021810a01bc015807d013a008408086ae8057027401081010053021401a40218056116c0328029008e0274010821b00b50086015809d00ca016c0af8020805700a4042809d005612bc066806f0ae2027402e816d0eb50196014808500de019403ec50d012a01ac54f4065813a13240148047010a00ac062806700d6019456e807d00ba1f0a014c029013a088448a4029810a1aba003c029000d019603280068023004400340bf817e001a068ca69000d03361678006819304c400340238046001a063c44d000d03160948006812f025c00340c38186001a05ec1ed000d02e60b98006816f059400340b581f2001a053c0a7000d02ce201800680a3014400340b1952a001a055cacb000d02965748006814317dc003409d9532001a04cc421000d023e2668006811b0ffc003408b874e001a042c3a3000d01ee1d0800680ef100400340718b06001a037c41f000d017e20e800680af106c003404f87da001a021ca49000d00d603b8006805f25ec003402795ee001a00ccaf9000d003e0218106801b001c14d8ae6800f001c007808d04b1001e05c80ef00ae001c00c800d025d0066017803500c601a40278007004e003c05c80c501de007c069895b009a29bc00c80b107d6296a027c0b9019100be05c800701de003c062802707de00d4046825d01922f6c017805f003d00be198839d005e2ec449f4035801e0234077803504ba247a01ac00f011a)) (q (ReplayFast.packedGroup 2 0x403a400b800220aa004c001107d001e0008007009e002c4268763107e07c40b68807095e051c004400b8016080c003804f160e1d52003c001000e00343b182030ea90036000800d016a000c0ac86570b2e16fc0008117040620aa006c001109a002e10188328013000432b85970b7e080c0b780890f36) (ReplayFast.packedGroup 1 0xe15c405e80070ae2009c0038001005200340078003003e00b41948009000a002a007c033000d00060008034801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16480 : (runProg 6 (evenMask 217) (s16480,get4 s16480 0) p16480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h40 h60 h62 h80 h88 h91 h96 h100 h102 h103 h104 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u24 (R u8 Z363 8) 24) 40)
  have u6 := (R u40 (R u24 (R u8 Z369 8) 24) 40)
  have u4 := (R u40 (R u24 (R u8 Z372 8) 24) 40)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s16480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5574 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u24 (R u8 Z1220 8) 24),(R u109 (R u103 Z2410 103) 109),Z3793⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z6064 u6 6),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u93 Z1498 93),(R u113 Z2605 113),Z4296⟩,⟨⟨Z594,Z6632,Z594,Z594⟩,(R (R u100 Z1866 100) u104 104),(R u40 (R u24 Z2856 24) 40),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R Z988 u91 91),(R (R Z7441 u16 16) u80 80),(R Z988 u91 91),(R Z988 u91 91)⟩,Z2237,Z3284,(R Z5238 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1347,(R (R Z2487 u80 80) u104 104),Z3878⟩,⟨⟨Z471,(R Z6160 u7 7),Z471,Z471⟩,(R u29 Z1555 29),(R u100 Z2670 100),(R Z4422 u91 91)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z6786 u4 4) u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R u103 Z2028 103) u104 104),(R u113 Z2934 113),(R Z5023 u102 102)⟩,⟨⟨Z1030,(R (R Z7477 u16 16) u80 80),Z1030,Z1030⟩,(R u100 Z2273 100),Z3462,(R Z5316 u96 96)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5751 u60 60) u96 96) u124 124),Z87,Z87⟩,Z1414,(R u113 Z2521 113),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z502,(R (R Z6309 u16 16) u80 80),Z502,Z502⟩,(R u49 (R u1 Z1679 1) 49),Z2773,(R (R (R Z4544 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z7075 u7 7) u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2151,Z3042,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u24 Z1108 24),Z7599,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u109 Z2316 109),Z3616,(R Z5389 u102 102)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5863 u60 60) u124 124),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u29 Z1469 29),(R u113 Z2556 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z547,Z6440,Z547,Z547⟩,(R Z1791 u39 39),(R u103 Z2821 103),Z4671⟩,⟨⟨Z921,(R (R Z7300 u16 16) u80 80),Z921,Z921⟩,Z2185,(R Z3235 u61 61),(R (R Z5184 u60 60) u124 124)⟩,⟨(R Z1197 u88 88),(R u62 (R u45 Z2335 45) 62),Z3724,(R (R Z5496 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5585 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1287 93),(R u109 Z2420 109),Z3811⟩,⟨⟨(R u103 Z341 103),(R Z6080 u6 6),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u29 Z1503 29),(R u113 Z2615 113),Z4310⟩,⟨⟨Z605,Z6660,Z605,Z605⟩,(R u109 (R u103 Z1911 103) 109),Z2868,(R Z4928 u102 102)⟩,⟨⟨(R u24 Z994 24),(R (R Z7447 u16 16) u80 80),(R u24 Z994 24),(R u24 Z994 24)⟩,Z2241,(R (R Z3314 u96 96) u126 126),(R (R (R Z5265 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5699 u60 60) u91 91) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1354,(R u113 Z2506 113),Z3882⟩,⟨⟨Z486,Z6220,Z486,Z486⟩,(R u29 Z1566 29),(R u113 Z2708 113),(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z6837 u4 4),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,(R u40 (R u8 Z2046 8) 40),(R u62 Z2965 62),Z5043⟩,⟨⟨(R Z1037 u88 88),(R (R Z7486 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2281,Z3488,(R Z5329 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5807 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1419,(R u49 Z2526 49),Z4138⟩,⟨⟨Z506,(R (R Z6328 u16 16) u80 80),Z506,Z506⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2784 u102 102) u126 126),(R Z4602 u102 102)⟩,⟨⟨Z776,(R (R Z7191 u16 16) u80 80),Z776,Z776⟩,Z2159,(R (R Z3049 u91 91) u124 124),Z5122⟩,⟨⟨Z1140,Z7738,Z1140,Z1140⟩,(R u109 Z2321 109),Z3633,Z5408⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5960 u4 4) u7 7),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u93 Z1485 93),(R u49 Z2576 49),(R Z4218 u102 102)⟩,⟨⟨Z560,Z6512,Z560,Z560⟩,(R u100 Z1800 100),(R u103 Z2829 103),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z7409 u16 16) u80 80),Z926,Z926⟩,Z2189,Z3259,Z5194⟩,⟨(R u24 Z1203 24),(R u62 (R u45 Z2339 45) 62),Z3730,(R (R Z5507 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1323,(R u109 Z2424 109),Z3854⟩,⟨⟨(R u103 Z345 103),(R Z6108 u7 7),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u29 Z1508 29),(R (R Z2649 u36 36) u60 60),Z4354⟩,⟨⟨(R Z612 u80 80),Z6680,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u40 Z1936 40),(R Z2888 u88 88),(R Z4955 u96 96)⟩,⟨⟨(R u24 Z1002 24),(R (R Z7455 u16 16) u80 80),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2249,Z3339,(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5721 u96 96) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1358,(R u113 Z2511 113),Z4052⟩,⟨⟨Z492,Z6268,Z492,Z492⟩,(R u93 Z1594 93),(R u62 Z2742 62),(R Z4498 u91 91)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6935 u6 6) u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u109 Z2110 109),(R (R Z2994 u124 124) u126 126),(R (R Z5055 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),Z7492,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2297 45),Z3505,(R (R Z5349 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1427,(R u49 Z2532 49),Z4164⟩,⟨⟨Z518,(R (R Z6348 u16 16) u80 80),Z518,Z518⟩,(R Z1736 u36 36),(R Z2808 u39 39),(R (R (R Z4612 u60 60) u102 102) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7200 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2175,(R u109 (R u93 Z3150 93) 109),(R Z5143 u96 96)⟩,⟨⟨(R Z1145 u88 88),Z7852,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2325 109),Z3645,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5988 u4 4),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1489 93),(R u49 Z2587 49),Z4234⟩,⟨⟨(R Z564 u91 91),Z6552,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u100 Z1848 100),Z2841,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z934,(R (R Z7420 u16 16) u80 80),Z934,Z934⟩,Z2209,Z3264,Z5208⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z2381 u102 102) u126 126),Z3756,(R (R Z5533 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5651 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1337,Z2473,Z3873⟩,⟨⟨(R u65 Z446 65),(R Z6144 u7 7),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1532 93),(R (R Z2654 u36 36) u60 60),(R Z4378 u96 96)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z6749 u4 4) u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R u103 Z2024 103) u104 104),(R u49 Z2895 49),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨Z1018,(R (R Z7460 u16 16) u80 80),Z1018,Z1018⟩,(R (R Z2268 u36 36) u60 60),Z3454,(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1370,(R u113 Z2515 113),(R Z4078 u96 96)⟩,⟨⟨Z498,Z6288,Z498,Z498⟩,(R Z1629 u16 16),(R u62 Z2751 62),(R Z4534 u96 96)⟩,⟨⟨Z724,(R (R (R Z6941 u6 6) u16 16) u80 80),Z724,Z724⟩,(R u109 Z2128 109),Z3011,Z5072⟩,⟨⟨(R u93 Z1083 93),Z7522,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u45 Z2312 45) u61 61),Z3591,(R (R (R Z5370 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5851 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1462 u91 91) u96 96) u124 124),(R u113 Z2552 113),Z4172⟩,⟨⟨Z539,Z6424,Z539,Z539⟩,(R Z1763 u102 102),(R u103 Z2816 103),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7258,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2180,(R u62 (R Z3182 u61 61) 62),(R (R (R Z5162 u60 60) u102 102) u124 124)⟩,⟨(R u24 Z1155 24),(R u45 Z2330 45),Z3707,(R (R Z5455 u96 96) u102 102)⟩⟩,⟨⟨⟨Z281,(R Z6016 u4 4),Z281,Z281⟩,(R u93 Z1493 93),(R u49 Z2591 49),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z575,Z6580,Z575,Z575⟩,(R u100 Z1859 100),(R u24 Z2847 24),(R (R Z4710 u60 60) u124 124)⟩,⟨⟨Z968,(R (R Z7435 u16 16) u80 80),Z968,Z968⟩,Z2225,Z3274,(R Z5224 u96 96)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R u45 Z2394 45),Z3763,(R Z5555 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5577,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u24 (R u8 Z1221 8) 24),(R u109 Z2411 109),Z3794⟩,⟨⟨(R Z298 u102 102),(R Z6068 u6 6),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u93 Z1499 93),(R u113 Z2612 113),Z4298⟩,⟨⟨Z599,Z6636,Z599,Z599⟩,(R (R u100 Z1867 100) u104 104),(R u40 (R u24 Z2859 24) 40),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z989,(R (R Z7442 u16 16) u80 80),Z989,Z989⟩,Z2238,Z3298,(R Z5253 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5690 u60 60) u91 91) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1348,(R u49 Z2490 49),Z3879⟩,⟨⟨Z472,(R Z6164 u7 7),Z472,Z472⟩,(R u29 Z1556 29),(R u100 Z2673 100),(R Z4426 u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6790 u4 4) u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 Z2029 103),Z2942,(R (R (R Z5026 u60 60) u102 102) u124 124)⟩,⟨⟨Z1031,(R (R Z7481 u16 16) u80 80),Z1031,Z1031⟩,Z2275,Z3463,Z5322⟩⟩,⟨⟨⟨Z88,(R Z5798 u102 102),Z88,Z88⟩,Z1415,(R u49 Z2523 49),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z503,(R (R Z6312 u16 16) u80 80),Z503,Z503⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2781 u102 102) u126 126),(R Z4550 u96 96)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z7080 u7 7) u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2152,(R Z3046 u124 124),(R Z5106 u102 102)⟩,⟨⟨Z1127,Z7622,Z1127,Z1127⟩,(R u109 Z2318 109),Z3618,(R (R Z5400 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5867 u60 60) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u29 Z1473 29),(R u113 Z2557 113),Z4187⟩,⟨⟨Z551,Z6496,Z551,Z551⟩,(R u103 (R u100 Z1796 100) 103),Z2822,Z4676⟩,⟨⟨Z922,(R (R Z7304 u16 16) u80 80),Z922,Z922⟩,Z2186,Z3242,(R (R Z5187 u60 60) u124 124)⟩,⟨(R Z1198 u88 88),(R u45 Z2336 45),Z3725,Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5595 u60 60) u91 91) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1299 93),(R u109 Z2421 109),Z3821⟩,⟨⟨(R u103 Z342 103),(R Z6088 u6 6),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2616 113),Z4314⟩,⟨⟨Z606,Z6664,Z606,Z606⟩,(R u109 (R u103 Z1912 103) 109),Z2871,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R u24 Z996 24),(R (R Z7450 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,Z2242,(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z5280 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1355,(R u113 Z2507 113),Z3885⟩,⟨⟨Z488,Z6252,Z488,Z488⟩,(R u29 Z1567 29),(R u113 Z2714 113),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z6886 u6 6) u7 7) u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u40 (R u8 Z2050 8) 40),Z2982,(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7487 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u100 Z2283 100),Z3489,Z5335⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1421,(R u49 Z2527 49),(R Z4156 u102 102)⟩,⟨⟨Z507,(R (R Z6332 u16 16) u80 80),Z507,Z507⟩,(R Z1733 u36 36),(R (R Z2785 u102 102) u126 126),(R Z4608 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7192 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2166,(R (R Z3050 u91 91) u124 124),(R Z5133 u91 91)⟩,⟨⟨(R Z1142 u88 88),Z7776,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2322 109),Z3639,(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u93 Z1486 93),(R u49 Z2578 49),Z4226⟩,⟨⟨(R Z561 u91 91),Z6520,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u103 Z1809 103),(R u103 Z2830 103),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z927,(R (R Z7410 u16 16) u80 80),Z927,Z927⟩,Z2197,Z3260,(R Z5197 u96 96)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R u109 Z2356 109),Z3733,(R (R Z5521 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5624 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1327,Z2435,Z3861⟩,⟨⟨(R u103 Z346 103),(R Z6120 u7 7),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u62 (R u29 Z1509 29) 62),(R Z2651 u36 36),Z4355⟩,⟨⟨(R Z613 u80 80),Z6696,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u103 Z2016 103),(R (R Z2889 u88 88) u104 104),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨Z1004,(R (R Z7456 u16 16) u80 80),Z1004,Z1004⟩,Z2255,Z3434,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5722 u60 60) u96 96) u102 102) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1359,(R u113 Z2512 113),Z4054⟩,⟨⟨Z495,Z6276,Z495,Z495⟩,(R u93 Z1595 93),(R u62 Z2743 62),(R (R (R Z4502 u60 60) u91 91) u124 124)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z6936 u6 6) u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u109 Z2116 109),(R (R Z2995 u124 124) u126 126),(R Z5064 u102 102)⟩,⟨⟨(R u93 Z1076 93),Z7495,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2299 45),Z3506,(R Z5358 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5840 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1430,(R u113 Z2549 113),Z4167⟩,⟨⟨Z519,Z6408,Z519,Z519⟩,(R u100 Z1752 100),(R Z2810 u39 39),(R Z4618 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7201 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2176,(R u109 (R u93 Z3151 93) 109),(R Z5144 u96 96)⟩,⟨Z1146,(R u109 Z2326 109),Z3649,(R (R Z5428 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5992 u4 4),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1490 93),(R u49 Z2588 49),Z4236⟩,⟨⟨Z565,Z6556,Z565,Z565⟩,(R u100 Z1852 100),(R u40 Z2843 40),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z958,(R (R Z7421 u16 16) u80 80),Z958,Z958⟩,Z2211,(R u62 Z3266 62),(R Z5211 u96 96)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R u45 Z2383 45),Z3758,(R Z5536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5654 u91 91) u96 96) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1344,(R (R Z2483 u80 80) u104 104),Z3874⟩,⟨⟨(R u65 Z447 65),(R Z6148 u7 7),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1534 93),(R u100 Z2660 100),Z4407⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z6764 u4 4) u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R u103 Z2025 103) u104 104),(R u113 Z2921 113),(R (R Z4993 u91 91) u102 102)⟩,⟨⟨Z1023,(R (R Z7471 u16 16) u80 80),Z1023,Z1023⟩,Z2269,Z3456,(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5742 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1380,(R u113 Z2517 113),Z4094⟩,⟨⟨Z499,(R (R Z6296 u16 16) u80 80),Z499,Z499⟩,(R u49 (R u1 Z1669 1) 49),(R u62 Z2754 62),(R Z4538 u96 96)⟩,⟨⟨(R (R Z746 u7 7) u16 16),(R (R (R Z6942 u6 6) u16 16) u80 80),(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,Z2133,Z3016,Z5083⟩,⟨⟨(R u93 Z1088 93),Z7556,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u109 Z2313 109),Z3613,(R Z5385 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5854 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1464 u91 91) u96 96) u124 124),(R u113 Z2553 113),Z4176⟩,⟨⟨Z542,Z6428,Z542,Z542⟩,Z1765,Z2817,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨Z906,(R (R Z7296 u16 16) u80 80),Z906,Z906⟩,Z2182,(R u62 (R Z3183 u61 61) 62),(R (R Z5175 u60 60) u124 124)⟩,⟨Z1186,(R u62 (R u45 Z2332 45) 62),Z3710,(R Z5460 u96 96)⟩⟩,⟨⟨⟨Z290,(R Z6036 u6 6),Z290,Z290⟩,(R u93 Z1495 93),(R u113 Z2602 113),Z4250⟩,⟨⟨Z581,Z6584,Z581,Z581⟩,(R u100 Z1860 100),(R u40 (R u24 Z2850 24) 40),(R (R Z4711 u60 60) u124 124)⟩,⟨⟨Z969,(R (R Z7437 u16 16) u80 80),Z969,Z969⟩,Z2229,(R u62 Z3278 62),(R Z5226 u102 102)⟩,⟨(R u24 Z1216 24),(R u45 Z2395 45),Z3764,(R (R (R Z5556 u60 60) u102 102) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5578 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1255 29),(R u109 Z2412 109),Z3797⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z6074 u6 6),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u29 Z1501 29),(R u113 Z2613 113),(R (R Z4301 u60 60) u124 124)⟩,⟨⟨Z600,Z6640,Z600,Z600⟩,(R (R u100 Z1869 100) u104 104),(R u40 (R u24 Z2860 24) 40),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨(R u24 Z990 24),(R (R Z7443 u16 16) u80 80),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2239,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z5255 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5695 u60 60) u91 91) u124 124),Z35,Z35⟩,Z1352,(R u49 Z2495 49),Z3880⟩,⟨⟨Z475,Z6184,Z475,Z475⟩,(R u29 Z1557 29),(R Z2676 u124 124),Z4442⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6791 u4 4) u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u40 Z2044 40),Z2946,(R Z5028 u102 102)⟩,⟨⟨Z1035,(R (R Z7482 u16 16) u80 80),Z1035,Z1035⟩,(R u100 Z2277 100),Z3465,Z5323⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1416,(R u49 Z2524 49),Z4118⟩,⟨⟨Z504,(R (R Z6313 u16 16) u80 80),Z504,Z504⟩,(R u113 (R u65 Z1701 65) 113),(R Z2782 u126 126),(R Z4594 u102 102)⟩,⟨⟨(R Z773 u80 80),(R (R (R Z7081 u7 7) u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2156,(R (R Z3047 u91 91) u124 124),Z5114⟩,⟨⟨Z1128,Z7688,Z1128,Z1128⟩,(R u109 Z2319 109),Z3619,Z5403⟩⟩,⟨⟨⟨Z181,(R (R Z5870 u60 60) u124 124),Z181,Z181⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2558 113),(R Z4206 u91 91)⟩,⟨⟨Z556,Z6500,Z556,Z556⟩,(R u103 (R u100 Z1797 100) 103),(R u103 Z2823 103),Z4680⟩,⟨⟨Z923,(R (R Z7305 u16 16) u80 80),Z923,Z923⟩,Z2187,Z3244,(R (R Z5191 u60 60) u124 124)⟩,⟨(R Z1199 u88 88),(R u62 (R u45 Z2337 45) 62),Z3726,(R (R Z5500 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5603 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1307,(R u109 (R u103 Z2422 103) 109),Z3823⟩,⟨⟨Z343,(R Z6092 u6 6),Z343,Z343⟩,(R u29 Z1506 29),(R u113 Z2617 113),(R Z4326 u96 96)⟩,⟨⟨Z607,Z6668,Z607,Z607⟩,(R u109 Z1917 109),Z2877,(R (R Z4949 u60 60) u124 124)⟩,⟨⟨Z998,(R (R Z7451 u16 16) u80 80),Z998,Z998⟩,Z2243,Z3331,(R (R (R Z5282 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5706 u60 60) u91 91) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1356,(R u113 Z2508 113),Z3886⟩,⟨⟨Z489,Z6256,Z489,Z489⟩,(R u29 Z1569 29),Z2731,(R (R Z4472 u91 91) u96 96)⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R (R Z6902 u6 6) u16 16) u80 80),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,(R u40 (R (R Z2051 u36 36) u39 39) 40),Z2992,(R (R Z5048 u60 60) u124 124)⟩,⟨⟨(R Z1040 u88 88),(R (R Z7488 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u100 Z2286 100),Z3495,Z5336⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1424,(R u49 Z2528 49),Z4162⟩,⟨⟨Z509,(R (R Z6342 u16 16) u80 80),Z509,Z509⟩,(R Z1734 u36 36),(R (R Z2786 u102 102) u126 126),(R (R (R Z4610 u60 60) u102 102) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7195 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2170,(R Z3051 u91 91),(R (R (R Z5135 u60 60) u91 91) u124 124)⟩,⟨⟨(R Z1143 u88 88),Z7777,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2323 109),Z3642,(R (R Z5412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z5972 u4 4) u16 16) u80 80),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u93 Z1487 93),(R u49 Z2579 49),Z4227⟩,⟨⟨(R Z562 u91 91),Z6536,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u100 Z1846 100),(R u103 Z2833 103),Z4694⟩,⟨⟨Z932,(R (R Z7412 u16 16) u80 80),Z932,Z932⟩,Z2198,Z3261,Z5203⟩,⟨(R u24 Z1206 24),(R u109 Z2359 109),Z3735,(R Z5527 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5644 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1330,(R Z2458 u16 16),Z3866⟩,⟨⟨(R Z347 u72 72),(R Z6128 u7 7),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u62 (R u29 Z1510 29) 62),(R (R Z2652 u36 36) u60 60),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u103 Z2021 103),(R (R Z2891 u88 88) u104 104),(R Z4968 u96 96)⟩,⟨⟨(R u24 Z1007 24),(R (R Z7458 u16 16) u80 80),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R (R Z2266 u36 36) u60 60),Z3451,Z5302⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5724 u96 96) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1368,(R u113 Z2513 113),Z4070⟩,⟨⟨Z496,Z6280,Z496,Z496⟩,(R u24 Z1611 24),(R u62 Z2748 62),(R (R (R Z4503 u60 60) u91 91) u124 124)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z6937 u6 6) u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u109 Z2121 109),(R (R Z2998 u124 124) u126 126),Z5068⟩,⟨⟨(R u93 Z1077 93),Z7500,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2302 45),Z3566,(R (R (R Z5360 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5844 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1453,(R u113 Z2550 113),Z4168⟩,⟨⟨Z522,Z6412,Z522,Z522⟩,(R u100 Z1753 100),(R Z2811 u39 39),Z4658⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7218,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2177,(R u62 (R Z3180 u61 61) 62),(R (R (R Z5145 u60 60) u96 96) u124 124)⟩,⟨(R Z1147 u88 88),(R u109 Z2328 109),Z3651,(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6008 u4 4),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1491 93),(R u49 Z2589 49),Z4240⟩,⟨⟨Z568,Z6560,Z568,Z568⟩,(R u100 Z1853 100),(R u24 Z2844 24),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z959,(R (R Z7422 u16 16) u80 80),Z959,Z959⟩,Z2212,(R u62 Z3267 62),(R (R Z5219 u60 60) u124 124)⟩,⟨(R u24 Z1212 24),(R u45 Z2385 45),Z3759,(R Z5538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5660 u60 60) u91 91) u96 96) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1345,(R (R Z2485 u80 80) u104 104),Z3875⟩,⟨⟨Z455,(R Z6152 u7 7),Z455,Z455⟩,Z1553,(R u100 Z2666 100),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6768 u4 4),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R u103 Z2026 103) u104 104),(R u113 Z2928 113),(R (R (R Z4999 u60 60) u91 91) u124 124)⟩,⟨⟨Z1025,(R (R Z7472 u16 16) u80 80),Z1025,Z1025⟩,(R u100 Z2270 100),Z3458,(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1383,(R u113 Z2518 113),Z4108⟩,⟨⟨Z500,(R (R Z6300 u16 16) u80 80),Z500,Z500⟩,(R u49 (R u1 Z1675 1) 49),Z2757,(R (R (R Z4542 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6944 u6 6) u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2136,Z3018,Z5084⟩,⟨⟨Z1091,Z7582,Z1091,Z1091⟩,(R u109 Z2314 109),Z3614,(R Z5386 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5857 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1465 u96 96) u124 124),(R u113 Z2554 113),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z543,Z6432,Z543,Z543⟩,(R (R Z1788 u36 36) u39 39),(R u103 Z2819 103),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z907,(R (R Z7297 u16 16) u80 80),Z907,Z907⟩,Z2183,Z3211,(R (R Z5180 u60 60) u124 124)⟩,⟨Z1193,(R u45 Z2333 45),Z3715,(R (R (R Z5461 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z6042 u6 6) u16 16) u80 80),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u93 Z1496 93),(R u113 Z2603 113),Z4288⟩,⟨⟨(R Z588 u16 16),Z6588,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u100 Z1864 100),(R u40 Z2852 40),(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z985,(R (R Z7439 u16 16) u80 80),Z985,Z985⟩,Z2235,(R u62 Z3279 62),(R (R Z5232 u60 60) u124 124)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R u45 Z2398 45),Z3767,(R Z5558 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5581 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1286 93),(R u109 (R u103 Z2419 103) 109),Z3799⟩,⟨⟨Z340,(R Z6076 u6 6),Z340,Z340⟩,(R u29 Z1502 29),(R u113 Z2614 113),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z601,Z6656,Z601,Z601⟩,(R (R u100 Z1870 100) u104 104),Z2867,Z4922⟩,⟨⟨Z991,(R (R Z7446 u16 16) u80 80),Z991,Z991⟩,Z2240,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z5259 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5698 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1353,(R u49 Z2505 49),Z3881⟩,⟨⟨Z478,Z6216,Z478,Z478⟩,(R u29 Z1565 29),(R u49 Z2682 49),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z671,(R (R (R Z6792 u4 4) u16 16) u80 80),Z671,Z671⟩,(R u40 (R u8 Z2045 8) 40),(R u62 Z2952 62),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7484 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u100 Z2279 100),Z3467,(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1418,(R u49 Z2525 49),Z4124⟩,⟨⟨Z505,(R (R Z6316 u16 16) u80 80),Z505,Z505⟩,(R u113 (R u65 Z1704 65) 113),(R Z2783 u102 102),(R Z4599 u102 102)⟩,⟨⟨(R Z774 u80 80),(R (R Z7173 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2158,(R (R Z3048 u91 91) u124 124),(R Z5115 u91 91)⟩,⟨⟨Z1131,Z7731,Z1131,Z1131⟩,(R u109 Z2320 109),Z3620,(R (R Z5405 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5956 u4 4) u6 6),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u93 Z1484 93),Z2575,(R Z4210 u96 96)⟩,⟨⟨(R Z559 u91 91),Z6508,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u103 (R u100 Z1798 100) 103),(R u103 Z2827 103),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z924,(R (R Z7402 u16 16) u80 80),Z924,Z924⟩,Z2188,Z3258,Z5193⟩,⟨(R u24 Z1202 24),(R u45 Z2338 45),Z3729,(R (R Z5503 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1321,(R u109 (R u103 Z2423 103) 109),Z3824⟩,⟨⟨(R u103 Z344 103),(R Z6096 u6 6),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u62 (R u29 Z1507 29) 62),Z2628,Z4342⟩,⟨⟨Z611,Z6676,Z611,Z611⟩,(R u40 Z1925 40),(R Z2887 u104 104),(R Z4954 u91 91)⟩,⟨⟨(R u24 Z1000 24),(R (R Z7454 u16 16) u80 80),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2246,Z3337,(R Z5284 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5719 u96 96) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1357,(R u113 Z2510 113),Z4050⟩,⟨⟨Z491,Z6260,Z491,Z491⟩,(R u93 Z1593 93),Z2734,(R Z4496 u91 91)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6933 u6 6) u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u45 Z2084 45),(R (R Z2993 u124 124) u126 126),(R (R Z5051 u60 60) u124 124)⟩,⟨⟨(R Z1041 u88 88),Z7490,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2291 u124 124),Z3498,(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5813 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1425,(R u49 Z2530 49),Z4163⟩,⟨⟨Z512,(R (R Z6344 u16 16) u80 80),Z512,Z512⟩,(R Z1735 u36 36),Z2787,(R (R (R Z4611 u60 60) u102 102) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7199 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2171,(R u109 (R u93 Z3147 93) 109),(R (R Z5139 u96 96) u102 102)⟩,⟨⟨(R Z1144 u88 88),Z7781,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2324 109),Z3644,(R (R Z5416 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5980 u4 4),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1488 93),(R u49 Z2586 49),Z4230⟩,⟨⟨(R Z563 u91 91),Z6548,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u100 Z1847 100),Z2840,Z4696⟩,⟨⟨Z933,(R (R Z7416 u16 16) u80 80),Z933,Z933⟩,Z2199,Z3263,(R (R Z5205 u60 60) u124 124)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R u109 Z2362 109),Z3741,(R (R (R Z5529 u60 60) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5647 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1335,Z2467,Z3868⟩,⟨⟨(R u65 Z434 65),(R Z6132 u7 7),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1531 93),(R (R Z2653 u36 36) u60 60),Z4367⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z6733 u4 4) u7 7) u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u103 Z2022 103),(R (R Z2892 u88 88) u104 104),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨Z1017,(R (R Z7459 u16 16) u80 80),Z1017,Z1017⟩,(R (R Z2267 u36 36) u60 60),Z3452,Z5303⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1369,(R u113 Z2514 113),(R Z4074 u91 91)⟩,⟨⟨Z497,Z6284,Z497,Z497⟩,(R u24 Z1624 24),(R u62 Z2749 62),(R Z4510 u91 91)⟩,⟨⟨Z722,(R (R (R Z6939 u6 6) u16 16) u80 80),Z722,Z722⟩,(R u109 Z2122 109),Z2999,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u93 Z1082 93),Z7516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2306 45),Z3575,(R Z5369 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5847 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1461 u91 91) u96 96) u124 124),(R u113 Z2551 113),Z4170⟩,⟨⟨Z531,Z6416,Z531,Z531⟩,(R u100 Z1754 100),(R Z2812 u39 39),Z4660⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7245,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2179,(R u62 (R Z3181 u61 61) 62),(R Z5160 u102 102)⟩,⟨Z1148,Z2329,Z3694,(R (R (R Z5451 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨Z244,(R Z6012 u4 4),Z244,Z244⟩,(R u93 Z1492 93),(R u49 Z2590 49),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z569,Z6564,Z569,Z569⟩,(R u100 Z1854 100),(R u40 Z2846 40),Z4706⟩,⟨⟨Z960,(R (R Z7434 u16 16) u80 80),Z960,Z960⟩,Z2224,(R u62 Z3268 62),Z5221⟩,⟨(R u24 (R u8 Z1213 8) 24),(R u45 Z2386 45),Z3762,(R (R (R Z5539 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5675 u91 91) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1346,(R (R Z2486 u80 80) u104 104),Z3876⟩,⟨⟨Z459,(R Z6156 u7 7),Z459,Z459⟩,(R u29 Z1554 29),Z2667,Z4419⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z6782 u4 4) u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R u103 Z2027 103) u104 104),(R u113 Z2933 113),(R (R (R Z5009 u60 60) u96 96) u124 124)⟩,⟨⟨Z1029,(R (R Z7473 u16 16) u80 80),Z1029,Z1029⟩,Z2272,Z3460,Z5313⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1413,(R u113 Z2519 113),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨Z501,(R (R Z6308 u16 16) u80 80),Z501,Z501⟩,(R u49 (R u1 Z1678 1) 49),Z2764,(R (R (R Z4543 u60 60) u96 96) u124 124)⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R (R (R Z7071 u7 7) u16 16) u80 80),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,Z2150,Z3037,(R (R Z5085 u60 60) u124 124)⟩,⟨⟨Z1095,Z7588,Z1095,Z1095⟩,(R u109 Z2315 109),Z3615,(R (R (R Z5387 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5861 u60 60) u124 124),Z175,Z175⟩,(R u29 Z1468 29),(R u113 Z2555 113),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z545,Z6436,Z545,Z545⟩,(R Z1789 u36 36),Z2820,Z4670⟩,⟨⟨Z920,(R (R Z7298 u16 16) u80 80),Z920,Z920⟩,Z2184,(R Z3234 u61 61),Z5183⟩,⟨(R Z1196 u88 88),(R u45 Z2334 45),Z3718,(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z6052 u6 6),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u93 Z1497 93),(R u113 Z2604 113),Z4294⟩,⟨⟨Z593,Z6596,Z593,Z593⟩,(R (R u100 Z1865 100) u104 104),(R u24 Z2853 24),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R Z986 u91 91),(R (R Z7440 u16 16) u80 80),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2236,(R u62 Z3280 62),Z5234⟩,⟨(R u24 (R u8 Z1218 8) 24),(R u109 Z2409 109),Z3769,Z5568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16480 ok16480)
