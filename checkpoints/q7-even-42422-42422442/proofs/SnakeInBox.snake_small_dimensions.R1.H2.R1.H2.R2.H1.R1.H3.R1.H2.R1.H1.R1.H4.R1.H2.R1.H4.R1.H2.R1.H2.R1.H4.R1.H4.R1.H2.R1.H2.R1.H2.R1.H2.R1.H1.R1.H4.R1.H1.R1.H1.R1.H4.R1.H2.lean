import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s19777 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131948912115728) (lf 155655) (lf 155655)) (node (lf 1548349) (lf 1107993268728021060) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 9002983993249698086980) (lf 6778560549) (lf 6778560549)) (lf 3244363)) (node (node (lf 1237015) (lf 112155823800350) (lf 1237015) (lf 1237015)) (node (lf 15503909063) (lf 7969885229540465754124) (lf 15503909063) (lf 15503909063)) (lf 110621361578709332567834670) (lf 107213926793232)) (node (node (lf 11611234443) (lf 9298167918430513791028) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 8560172038198548529174) (lf 64327403610181) (lf 64327403610181)) (lf 7986913337) (lf 1008901984982138926)) (node (node (lf 64325255864341) (lf 1071941932995690510) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 1107994367903711280) (lf 1810525) (lf 1810525)) (lf 3482023) (lf 1144046257687216240))) (node (node (node (lf 1138699) (lf 1144031961552699408) (lf 1138699) (lf 1138699)) (node (lf 8523358271) (lf 127553751547984) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 140750776565830) (lf 7986798631) (lf 7986798631)) (lf 3490135)) (node (node (lf 118759605059732) (lf 1135039055815114782) (lf 118759605059732) (lf 118759605059732)) (node (lf 13758980235) (lf 675618012652552206) (lf 13758980235) (lf 13758980235)) (lf 62129856716849) (lf 138551552344080)) (node (node (lf 1062952877763674276) (lf 8265060184905422045248) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103366625961301253300994070) (lf 1098968476816900132) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2089211) (lf 1144014371850010678)) (node (node (lf 65424633159703) (lf 1044925283906158628) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 1108019656671526960) (lf 6510338135) (lf 6510338135)) (lf 3178789) (lf 783720896249823248))) (node (node (node (lf 13691363466) (lf 864786790262095902) (lf 13691363466) (lf 13691363466)) (node (lf 11806208975238779568176) (lf 1130534363923857512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282160193960349040712) (lf 1098997064119550032) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3285391)) (node (node (lf 319523) (lf 918828887621337132) (lf 319523) (lf 319523)) (node (lf 1062962225558880396) (lf 891790796914212878) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662515) (lf 112163272884254)) (node (node (lf 1071961176664260774) (lf 8855401037858544992332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 9003074047650059616292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529118) (lf 1144019866924638272)) (node (node (lf 4362543159) (lf 107762541953072) (lf 4362543159) (lf 4362543159)) (node (lf 141302345490649) (lf 1071957873766563896) (lf 141302345490649) (lf 141302345490649)) (lf 3211569) (lf 1008901980485435408))) (node (node (node (lf 3288473613) (lf 1144014369366392862) (lf 3288473613) (lf 3288473613)) (node (lf 1728707) (lf 9002749775282748817420) (lf 1728707) (lf 1728707)) (node (lf 139104396091597) (lf 9003074076237361938520) (lf 139104396091597) (lf 139104396091597)) (lf 3391869)) (node (node (lf 10847144907794593103878) (lf 8855355985369596788782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 8560172037099036901396) (lf 62128917192781) (lf 62128917192781)) (lf 2023543) (lf 819749701120606252)) (node (node (lf 11216124826914795126800) (lf 882790748511567884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765696389844770111562) (lf 9076897053841562697766) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304358772929) (lf 123151745450051)) (node (node (lf 417835) (lf 1130533261190987832) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 8560181070686570725444) (lf 1925351) (lf 1925351)) (lf 3522875) (lf 963870381587218448)))) (node (node (node (node (lf 1597579) (lf 1008918473160097808) (lf 1597579) (lf 1597579)) (node (lf 499765) (lf 138001997496390) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 9003056050843736145988) (lf 15638241445) (lf 15638241445)) (lf 3490125)) (node (node (lf 10256777044238822162438) (lf 117653516222494) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259987013) (lf 1071933684510752780) (lf 57729259987013) (lf 57729259987013)) (lf 16175194343) (lf 100066497314832)) (node (node (lf 26941055131685) (lf 9298023804341949300790) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762089264516544363790356) (lf 972859988790345750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852597337) (lf 98966985932852)) (node (node (lf 99517816152213) (lf 1130531059885998102) (lf 99517816152213) (lf 99517816152213)) (node (lf 794717) (lf 130849266335792) (lf 794717) (lf 794717)) (lf 3244303) (lf 95660598870032))) (node (node (node (lf 13624254603) (lf 1135039055815114768) (lf 13624254603) (lf 13624254603)) (node (lf 4228243487) (lf 135250333057104) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 9002983994349209714758) (lf 15638257863) (lf 15638257863)) (lf 3490139)) (node (node (lf 1279072875734794252) (lf 9297942734051098345516) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 44535388921925) (lf 747675606690611214) (lf 44535388921925) (lf 44535388921925)) (lf 13577312605488510795824) (lf 107213926793246)) (node (node (lf 1062952877763625100) (lf 1135012667535818816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122610110881991) (lf 882795692287361060) (lf 122610110881991) (lf 122610110881991)) (lf 14020088513050675347516) (lf 918839882200670272)) (node (node (lf 135802102669463) (lf 91269867372582) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054815) (lf 882806687403638840) (lf 6376054815) (lf 6376054815)) (lf 3326245) (lf 94562832187408))) (node (node (node (lf 25840603766799) (lf 1008901980485435422) (lf 25840603766799) (lf 25840603766799)) (node (lf 1153027620231151800) (lf 140754334580840) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 1099005860212703312) (lf 7449976939) (lf 7449976939)) (lf 3408241)) (node (node (lf 1466531) (lf 1080958476085788716) (lf 1466531) (lf 1466531)) (node (lf 13624729743) (lf 1071934784022380558) (lf 13624729743) (lf 13624729743)) (lf 9224480056519836713138) (lf 123151745310750)) (node (node (lf 35737416622125) (lf 9372081008709192351820) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401685) (lf 91264834207782) (lf 5973401685) (lf 5973401685)) (lf 115457101795695841518534718) (lf 117653516124227)) (node (node (lf 12416639157) (lf 138003205521456) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564942040) (lf 8560262128882793775160) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797) (lf 864790088797028368))) (node (node (node (lf 1204243) (lf 963875879145439262) (lf 1204243) (lf 1204243)) (node (lf 46734412128261) (lf 972854491231944716) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307497500845) (lf 9003074085033454960744) (lf 130307497500845) (lf 130307497500845)) (lf 3506557)) (node (node (lf 1035927981531652258) (lf 9298023803242437673012) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750363153) (lf 1062930883168305172) (lf 53331750363153) (lf 53331750363153)) (lf 7986667575) (lf 94568939421740)) (node (node (lf 3691421747) (lf 1130531059214909452) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 1044936275599491120) (lf 2056413) (lf 2056413)) (lf 141303419248833) (lf 138546787287107)) (node (node (lf 1548459) (lf 140754334187576) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 9076689904751377694788) (lf 1990891) (lf 1990891)) (lf 3195205) (lf 1144014369366392848)))) (node (node (node (node (lf 2483200005) (lf 117653516222480) (lf 2483200005) (lf 2483200005)) (node (lf 1024061) (lf 1130531063107223622) (lf 1024061) (lf 1024061)) (node (lf 16443547845) (lf 1153055658179723332) (lf 16443547845) (lf 16443547845)) (lf 3375445)) (node (node (lf 14429905047) (lf 139646433132574) (lf 14429905047) (lf 14429905047)) (node (lf 48933703852101) (lf 8707836057283482812428) (lf 48933703852101) (lf 48933703852101)) (lf 16175194287) (lf 112163272884240)) (node (node (lf 59926403915789) (lf 1080963973643829302) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 1107967979624726550) (lf 1761367) (lf 1761367)) (lf 1693418338862825560) (lf 1080971125033140276)) (node (node (lf 9002839869819446395028) (lf 137999715532836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 1044953867785797680) (lf 8389369933) (lf 8389369933)) (lf 3375389) (lf 4832083984))) (node (node (node (lf 1155085) (lf 864785690750451742) (lf 1155085) (lf 1155085)) (node (lf 12953575599) (lf 1130531064315183192) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 9003056051943247773766) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 532511) (lf 9297969755648862617644) (lf 532511) (lf 532511)) (node (lf 59928551661581) (lf 1098956382188994574) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363565) (lf 100066497314846)) (node (node (lf 61026184060967) (lf 131948912214088) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164807) (lf 972867685371740196) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719085) (lf 963875879145463872)) (node (node (lf 135801968320663) (lf 137999850012710) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603743) (lf 9076680890955053170744) (lf 17114603743) (lf 17114603743)) (lf 3260711) (lf 1080958476085461008))) (node (node (node (lf 9961448981879765196806) (lf 963869282075574302) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 140750441906360) (lf 1130538762775740532) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930637) (lf 1108015258624950352) (lf 68727060930637) (lf 68727060930637)) (lf 3252619)) (node (node (lf 10773348927598900822020) (lf 7084369475098456277038) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130856783528134) (lf 9076770939857856561166) (lf 130856783528134) (lf 130856783528134)) (lf 8389566517) (lf 138549404860446)) (node (node (lf 62126769446959) (lf 9372081028500401651824) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288981) (lf 7969876236634862157862) (lf 6510288981) (lf 6510288981)) (lf 9445881521099734106334) (lf 112155823800387)) (node (node (lf 1515703) (lf 134150821412912) (lf 1515703) (lf 1515703)) (node (lf 843877) (lf 9076843020541638803512) (lf 843877) (lf 843877)) (lf 3408183) (lf 963869282075574288))) (node (node (node (lf 1220629) (lf 1144019866924613662) (lf 1220629) (lf 1220629)) (node (lf 13691822274) (lf 7231952416195958210572) (lf 13691822274) (lf 13691822274)) (node (lf 8855504637150434525356) (lf 1153056760107286632) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408255)) (node (node (lf 1515685) (lf 9298077846437966217268) (lf 1515685) (lf 1515685)) (node (lf 12396716473473078722576) (lf 747680004737122326) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1144050111280365782) (lf 1135001675037114412)) (node (node (lf 12282388627) (lf 747682759824424974) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 1107986671322202160) (lf 2056415) (lf 2056415)) (lf 9482770506746634698944) (lf 1135024762163740739)) (node (node (lf 1564843) (lf 138001863278660) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 1062957271447371844) (lf 1990819) (lf 1990819)) (lf 3162439) (lf 963875879145439248)))) (node (node (node (node (lf 2617368583) (lf 139646433132560) (lf 2617368583) (lf 2617368583)) (node (lf 12685058221) (lf 140750777180230) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 1062958370958999622) (lf 7047274567) (lf 7047274567)) (lf 3539285)) (node (node (lf 1777815) (lf 1144031961552699422) (lf 1777815) (lf 1777815)) (node (lf 99135754527527676485877828) (lf 9076861010750892507148) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9372026984762366017710) (lf 123158389325840)) (node (node (lf 90673421238057828838834188) (lf 8265105215404137693238) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834326425623) (lf 9076861016248450646038) (lf 47834326425623) (lf 47834326425623)) (lf 1024123) (lf 100066497462326)) (node (node (lf 31339772698647) (lf 1130512369127571492) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 1108013059601662000) (lf 16980386013) (lf 16980386013)) (lf 3522845) (lf 123151745007632))) (node (node (node (lf 42334217707533) (lf 963864884028997662) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325167) (lf 1130538760896692312) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1153055658313941062) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 532497) (lf 8855301941074556616748) (lf 532497) (lf 532497)) (node (lf 130306960629957) (lf 9002839848374808018958) (lf 130306960629957) (lf 130306960629957)) (lf 140753663541480) (lf 107215269134366)) (node (node (lf 91277957943850287122169894) (lf 1144037459110920264) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 1098968476817162276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124) (lf 1080969471201927232)) (node (node (lf 9076626847213796245654) (lf 1071947981182058534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 9076689898154307928120) (lf 1843297) (lf 1843297)) (lf 3457325) (lf 864786790262095888))) (node (node (node (lf 26939175854093) (lf 100060390408222) (lf 26939175854093) (lf 26939175854093)) (node (lf 680003) (lf 639588118269378572) (lf 680003) (lf 680003)) (node (lf 110016824868412175078228012) (lf 140753863868496) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3449251)) (node (node (lf 1026919682631049378) (lf 8855301942174068244526) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130856783495310) (lf 738671708118220820) (lf 130856783495310) (lf 130856783495310)) (lf 1135041812513980596) (lf 139646432993310)) (node (node (lf 62125695672337) (lf 747682759690207244) (lf 62125695672337) (lf 62125695672337)) (node (lf 778333) (lf 1062940778772955174) (lf 778333) (lf 778333)) (lf 141304359002337) (lf 1135019264605519939)) (node (node (lf 1581241) (lf 1130512370469748792) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 1153055657374416952) (lf 1925349) (lf 1925349)) (lf 3277113) (lf 864791188308672528))) (node (node (node (lf 5704687637) (lf 123151745351710) (lf 5704687637) (lf 5704687637)) (node (lf 1630279) (lf 7305793435686459179020) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 9076897093423981297774) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 1400875) (lf 1135006070466052148) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 972859988790083606) (lf 16309215443) (lf 16309215443)) (lf 1144050110474928310) (lf 819750800632234030)) (node (node (lf 31339638579237) (lf 1130522263255973902) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728667) (lf 1044942872669356080) (lf 1728667) (lf 1728667)) (lf 3227907) (lf 1144037461594194016)) (node (node (lf 2056371) (lf 1130531062973005892) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 140750642348100) (lf 7047258181) (lf 7047258181)) (lf 3342663) (lf 1144019866924613648))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138546787188752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362575925) (lf 1130538759554515012) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 9076770969544670511172) (lf 15906709733) (lf 15906709733)) (lf 3391821)) (node (node (lf 30238650327047) (lf 963882476215304222) (lf 30238650327047) (lf 30238650327047)) (node (lf 126458200121538) (lf 972854491232206860) (lf 126458200121538) (lf 126458200121538)) (lf 13503521126143666995246) (lf 95668450738192)) (node (node (lf 15772000427) (lf 9298239976024551850036) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 9076680872263355498518) (lf 48933972254741) (lf 48933972254741)) (lf 7986815065) (lf 1080959579020197934)) (node (node (lf 64324987297813) (lf 1130534357884059662) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 118753162035248) (lf 6510321749) (lf 6510321749)) (lf 3514795) (lf 1144046255204073539))) (node (node (node (lf 1006739467) (lf 1080987063388209168) (lf 1006739467) (lf 1006739467)) (node (lf 4228309039) (lf 138004279394384) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 8560262136579375169606) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 1269907) (lf 7084333445201925619756) (lf 1269907) (lf 1269907)) (node (lf 1925323) (lf 675618014800035854) (lf 1925323) (lf 1925323)) (lf 62129722695729) (lf 139648916504592)) (node (node (lf 1062944631225090188) (lf 8855355995265201438784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 828752496758816804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056435) (lf 1144014369366499382)) (node (node (lf 93696104730989123407855654) (lf 1130531060825522212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620447) (lf 140753863868464) (lf 8523620447) (lf 8523620447)) (lf 3195173) (lf 810742494416699408))) (node (node (node (lf 112161729912970) (lf 95662343831582) (lf 112161729912970) (lf 112161729912970)) (node (lf 141300197744825) (lf 1130537662458789992) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175145191) (lf 1108004263508508752) (lf 16175145191) (lf 16175145191)) (lf 3309935)) (node (node (lf 1351843) (lf 8265060173910305767468) (lf 1351843) (lf 1351843)) (node (lf 1062970472097464460) (lf 972855590743834638) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880275) (lf 5637693470)) (node (node (lf 1071952929991475342) (lf 8855446073854818779212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 9076861023945032040484) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086) (lf 1144021520621748288)) (node (node (lf 4362543157) (lf 138001863180336) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474265) (lf 1098979471933440056) (lf 141302345474265) (lf 141302345474265)) (lf 3244337) (lf 1080959575597105168))) (node (node (node (lf 5435957261) (lf 105557948629022) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 747674509326467084) (lf 1613893) (lf 1613893)) (node (lf 139104396091565) (lf 9076861052532334362712) (lf 139104396091565) (lf 139104396091565)) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 8855256909476329340980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395921) (lf 891794095449096212) (lf 53331750395921) (lf 53331750395921)) (lf 7986896951) (lf 878307491996762156)) (node (node (lf 11216124835161333678096) (lf 891797947766325260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1827037) (lf 1153055656166457382) (lf 1827037) (lf 1827037)) (lf 141304224686305) (lf 131948912214083)) (node (node (lf 11585104751533025017898) (lf 1130534360702631992) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990887) (lf 8707755023276515573828) (lf 1990887) (lf 1990887)) (lf 3350935) (lf 1008906378532012048)))) (node (node (node (node (lf 106663500726410) (lf 1080976068271767568) (lf 106663500726410) (lf 106663500726410)) (node (lf 8389107765) (lf 972886381565771846) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 9076843027138708570180) (lf 16443613413) (lf 16443613413)) (lf 3211601)) (node (node (lf 10256777044239291965446) (lf 123151745450014) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 48933703852103) (lf 1098955282677628940) (lf 48933703852103) (lf 48933703852103)) (lf 132507192058031) (lf 105564055535632)) (node (node (lf 26941055082509) (lf 9371810780636921724982) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1044917583902015510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852597305) (lf 963869282075697204)) (node (node (lf 6936804533563976614036) (lf 140754333909014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820749) (lf 134148203872304) (lf 6241820749) (lf 6241820749)) (lf 3293455) (lf 98959536406544))) (node (node (node (lf 11476787339) (lf 1144046255204073488) (lf 11476787339) (lf 11476787339)) (node (lf 8523341871) (lf 138005219033168) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 9076770970644182138950) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 2080563215) (lf 7084360466799689891884) (lf 2080563215) (lf 2080563215)) (node (lf 59928820162629) (lf 747675608838094862) (lf 59928820162629) (lf 59928820162629)) (lf 13577312605488242360368) (lf 95668450738206)) (node (node (lf 1433647) (lf 9371909865326282195008) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 7969876235535350530084) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675216444) (lf 918841539252813888)) (node (node (lf 135801968418983) (lf 137999849750566) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523603999) (lf 7969876246530466807864) (lf 8523603999) (lf 8523603999)) (lf 3162407) (lf 918828887084204048))) (node (node (node (lf 25840603750411) (lf 864790088797028382) (lf 25840603750411) (lf 25840603750411)) (node (lf 1153027620231151800) (lf 1071986464089030764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 1108013059601662032) (lf 16040960235) (lf 16040960235)) (lf 3457393)) (node (node (lf 1351717) (lf 1135001672419541036) (lf 1351717) (lf 1351717)) (node (lf 16040681615) (lf 1107963581578215438) (lf 16040681615) (lf 16040681615)) (lf 2007157) (lf 123158389325854)) (node (node (lf 26941189365777) (lf 1135030259721961556) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510288983) (lf 1098969576328527910) (lf 6510288983) (lf 6510288983)) (lf 141304358953199) (lf 131948912115779)) (node (node (lf 12416639157) (lf 127553751547952) (lf 12416639157) (lf 12416639157)) (node (lf 140752589668572) (lf 9002983986652628320312) (lf 140752589668572) (lf 140752589668572)) (lf 3424565) (lf 98960878764048))) (node (node (node (lf 1543675923) (lf 1008911876090232862) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 1044912086343614476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127393965) (lf 9076861061328427384936) (lf 139104127393965) (lf 139104127393965)) (lf 3539325)) (node (node (lf 1368229) (lf 1008905279020531764) (lf 1368229) (lf 1368229)) (node (lf 62127843385361) (lf 1098959680724140052) (lf 62127843385361) (lf 62127843385361)) (lf 69826975031351) (lf 1008900885470511148)) (node (node (lf 7717969971) (lf 1062934733606715404) (lf 7717969971) (lf 7717969971)) (node (lf 1810587) (lf 1062950674377408560) (lf 1810587) (lf 1810587)) (lf 1157564759124345056) (lf 139648916504660)) (node (node (lf 1548443) (lf 891820488761327684) (lf 1548443) (lf 1548443)) (node (lf 1925315) (lf 1153030369411907652) (lf 1925315) (lf 1925315)) (lf 3227973) (lf 105557948629008)))) (node (node (node (node (lf 4630683653) (lf 123151745450000) (lf 4630683653) (lf 4630683653)) (node (lf 12953559221) (lf 1062958374113345606) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 1153056757691367492) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 117659959222418) (lf 1008923970718318622) (lf 117659959222418) (lf 117659959222418)) (node (lf 57729796874309) (lf 9002983962463372509196) (lf 57729796874309) (lf 57729796874309)) (lf 16040943791) (lf 13086916624)) (node (node (lf 90671650296583557193433100) (lf 8855355989767643299894) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 65426915254343) (lf 8560262110191096102934) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862825528) (lf 1135006073083625524)) (node (node (lf 9002857885867424645268) (lf 1130504672546062372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761933) (lf 1062968266563715120) (lf 761933) (lf 761933)) (lf 3391773) (lf 112155286552592))) (node (node (node (lf 3020005387) (lf 94562832187422) (lf 3020005387) (lf 3020005387)) (node (lf 17114341567) (lf 1130533263338471512) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 9076843028238220197958) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 794655) (lf 819749695819005996) (lf 794655) (lf 794655)) (node (lf 100344827939109294114947140) (lf 1107963581577953294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419363561) (lf 100060054863902)) (node (node (lf 61026184060943) (lf 1008923970718318664) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804653068487) (lf 1044925280483409956) (lf 135804653068487) (lf 135804653068487)) (lf 141304224653533) (lf 963877535526600768)) (node (node (lf 7010591510958326464662) (lf 1044926383417786406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 891813886658396216) (lf 1827031) (lf 1827031)) (lf 3309863) (lf 1135001672419213328))) (node (node (node (lf 11745222795) (lf 1008905279020367902) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 140754334679156) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 140753326932048) (lf 68727060930605) (lf 68727060930605)) (lf 3375481)) (node (node (lf 12148121765) (lf 819750794525327406) (lf 12148121765) (lf 12148121765)) (node (lf 122059348295822) (lf 9003056021156922195982) (lf 122059348295822) (lf 122059348295822)) (lf 7852433461) (lf 138546787147806)) (node (node (lf 62125695688721) (lf 698136016963354636) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973385289) (lf 891803991053746214) (lf 5973385289) (lf 5973385289)) (lf 9445881521099733975230) (lf 963882476215304259)) (node (node (lf 12953526453) (lf 17181138992) (lf 12953526453) (lf 12953526453)) (node (lf 876645) (lf 1153049060304551992) (lf 876645) (lf 876645)) (lf 3424567) (lf 1008905279020367888))) (node (node (node (lf 3556941843) (lf 112155286896670) (lf 3556941843) (lf 3556941843)) (node (lf 125358017388738) (lf 828739302619283468) (lf 125358017388738) (lf 125358017388738)) (node (lf 9298240007368015970476) (lf 9076870070726705397868) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3441023)) (node (node (lf 1908901) (lf 963869282075836468) (lf 1908901) (lf 1908901)) (node (lf 101553901350691461164236816) (lf 828744798566744086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1144050111280365750) (lf 1135014320024813612)) (node (node (lf 16308920467) (lf 1130504671069667342) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 891820483057057840) (lf 1826971) (lf 1826971)) (lf 1157564758318907584) (lf 1144031961552699459)) (node (node (lf 1564827) (lf 972885282054144068) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1071964470836330564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591) (lf 1008911876090232848)))) (node (node (node (node (lf 2617434119) (lf 1008923970718318608) (lf 2617434119) (lf 2617434119)) (node (lf 16980091061) (lf 140754334302278) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 1071965570347958342) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 1515669) (lf 1080987063388209182) (lf 1515669) (lf 1515669)) (node (lf 12101532535098593321028) (lf 1153051256375050252) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1974385) (lf 131948911812624)) (node (node (lf 90673421238059478307602444) (lf 9371954895824997842998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 747687703466000420) (lf 52232641372183) (lf 52232641372183)) (lf 1040507) (lf 100066497560630)) (node (node (lf 65424767508519) (lf 90170356006948) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353229) (lf 1099008059235991600) (lf 16980353229) (lf 16980353229)) (lf 3359007) (lf 131948911771664))) (node (node (node (lf 5167751181) (lf 1008900880973791262) (lf 5167751181) (lf 5167751181)) (node (lf 1144019871287656622) (lf 140754334449752) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047274569) (lf 1044953867785797712) (lf 7047274569) (lf 7047274569)) (lf 3309929)) (node (node (lf 794641) (lf 918828887084433452) (lf 794641) (lf 794641)) (node (lf 130305886822541) (lf 9076626824669780443150) (lf 130305886822541) (lf 130305886822541)) (lf 140753663525096) (lf 4832124958)) (node (node (lf 91277957943850287122169870) (lf 1135039055815114824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 1107975676206120996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212) (lf 1080971125838446656)) (node (node (lf 9076653869361651826838) (lf 140754334040102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338137) (lf 972878680488017976) (lf 6510338137) (lf 6510338137)) (lf 3359023) (lf 95662343831568))) (node (node (node (lf 3288473615) (lf 100061195714590) (lf 3288473615) (lf 3288473615)) (node (lf 1614019) (lf 675616915288408076) (lf 1614019) (lf 1614019)) (node (lf 132507057873069) (lf 8707908156658962727000) (lf 132507057873069) (lf 132507057873069)) (lf 3187075)) (node (node (lf 1368103) (lf 963865983540854830) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 828743700665794580) (lf 53331750395977) (lf 53331750395977)) (lf 138554908754100) (lf 783720904101576748)) (node (node (lf 62126769446929) (lf 85221546786828) (lf 62126769446929) (lf 62126769446929)) (node (lf 778323) (lf 1071947978161913894) (lf 778323) (lf 778323)) (lf 141304359002305) (lf 1135019269370642508)) (node (node (lf 516157) (lf 138001057972280) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1153056756886061112) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 100060390408208))) (node (node (node (lf 10182981059645083369476) (lf 131948912115742) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12027736542807803314182) (lf 882782498147827724) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826572574767) (lf 1153056760912593012) (lf 69826572574767) (lf 69826572574767)) (lf 10938990608)) (node (node (lf 3154485291) (lf 1144013269855010868) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 1107967979624464406) (lf 14430134419) (lf 14430134419)) (lf 9372058511608756486326) (lf 918829992434565166)) (node (node (lf 31339638579221) (lf 1044920335231418382) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056395) (lf 1107993268392067120) (lf 2056395) (lf 2056395)) (lf 3293443) (lf 1144037459110920259)) (node (node (lf 1400987) (lf 1062957274601717828) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 8560262135479863541828) (lf 7047258149) (lf 7047258149)) (lf 3408201) (lf 112155286896656))))) (node (node (node (node (node (lf 1204363) (lf 139646433034256) (lf 1204363) (lf 1204363)) (node (lf 8389140541) (lf 140754334285892) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 1153040265016705092) (lf 16443580645) (lf 16443580645)) (lf 3440973)) (node (node (lf 47832447049751) (lf 1080976068271767582) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120453701) (lf 1044912086343876620) (lf 44535120453701) (lf 44535120453701)) (lf 13503584177088541540398) (lf 107214061027344)) (node (node (lf 11745452171) (lf 9372026952319524274228) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 891795194960723990) (lf 64327135043605) (lf 64327135043605)) (lf 7986815033) (lf 1135002774548742190)) (node (node (lf 93091568025198314593337380) (lf 891797948303196180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321741) (lf 127550328799280) (lf 6510321741) (lf 6510321741)) (lf 3547567) (lf 1144052852273938499))) (node (node (node (lf 9597722763) (lf 1135030259721961488) (lf 9597722763) (lf 9597722763)) (node (lf 4228309023) (lf 129752774836304) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 8707836089169320017990) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 1269899) (lf 7527055302971760164908) (lf 1269899) (lf 1269899)) (node (lf 1663115) (lf 738668407435853838) (lf 1663115) (lf 1663115)) (lf 62129454063665) (lf 139651063988240)) (node (node (lf 1062952877763674252) (lf 963875879145603136) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311441748167) (lf 8707691955289546227748) (lf 119311441748167) (lf 119311441748167)) (lf 2056427) (lf 105557948653632)) (node (node (lf 93696104730989123407855638) (lf 1062939682415673380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 140753998102576) (lf 6510338079) (lf 6510338079)) (lf 3227941) (lf 819749693805658128))) (node (node (node (lf 13691617421) (lf 95663149137950) (lf 13691617421) (lf 13691617421)) (node (lf 141300197728441) (lf 1108013062084804712) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145189) (lf 140751984590928) (lf 16175145189) (lf 16175145189)) (lf 3342703)) (node (node (lf 1368227) (lf 9298077842039919706156) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 1044913185855504398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880243) (lf 117653516083230)) (node (node (lf 1071961176664260750) (lf 9298239989218691383372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348821) (lf 1153055656032239652) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902398014) (lf 112163272884296)) (node (node (lf 1405158271937331252) (lf 138001997414448) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1153045214564942040) (lf 1107986671322398776) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309873) (lf 1144009971319816208))) (node (node (node (lf 44533509398541) (lf 918839882200645662) (lf 44533509398541) (lf 44533509398541)) (node (lf 46734412161093) (lf 828739301008605196) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057627309) (lf 9076870059731589120088) (lf 132507057627309) (lf 132507057627309)) (lf 3441021)) (node (node (lf 12282355879) (lf 864790090139303988) (lf 12282355879) (lf 12282355879)) (node (lf 62127843418129) (lf 8560181044298291658772) (lf 62127843418129) (lf 62127843418129)) (lf 8523800663) (lf 918828892922937388)) (node (node (lf 11216124835161333661712) (lf 85221547048972) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1810643) (lf 101160438923312) (lf 1810643) (lf 1810643)) (lf 141304224686273) (lf 131954482479188)) (node (node (lf 1564861) (lf 1130537659237564472) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 8781541999571487998020) (lf 1892547) (lf 1892547)) (lf 3522881) (lf 1080963973643681808)))) (node (node (node (node (lf 2483134469) (lf 1135019264605519888) (lf 2483134469) (lf 2483134469)) (node (lf 499757) (lf 1130522267014070342) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 9076861041537218084932) (lf 15906676933) (lf 15906676933)) (lf 3244369)) (node (node (lf 12282159251) (lf 131948912214046) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874311) (lf 1107962482066587660) (lf 57729796874311) (lf 57729796874311)) (lf 17114734831) (lf 107215269134352)) (node (node (lf 59926672416805) (lf 963870381587365942) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726246480931749908) (lf 1062931982679932950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852466233) (lf 1008905283517022260)) (node (node (lf 9002857885867424759972) (lf 747687708499165220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369941) (lf 135247849717808) (lf 8389369941) (lf 8389369941)) (lf 3195157) (lf 100059182252048))) (node (node (node (lf 13624270987) (lf 783720896249823262) (lf 13624270987) (lf 13624270987)) (node (lf 8523341855) (lf 17181925456) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 1153040265150922822) (lf 16577847527) (lf 16577847527)) (lf 3375457)) (node (node (lf 10551960982613777367054) (lf 7527082324569524437036) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535388872717) (lf 828740400520232974) (lf 44535388872717) (lf 44535388872717)) (lf 13577312604388730732592) (lf 95662008287262)) (node (node (lf 26941189349415) (lf 1080976068271767624) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441649815) (lf 891802891542118436) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050138345532) (lf 105558753960000)) (node (node (lf 135802505322663) (lf 882796796832153638) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321431) (lf 8560172056890246201400) (lf 15101321431) (lf 15101321431)) (lf 3211559) (lf 94563637493776))) (node (node (node (lf 25840603750407) (lf 98960878764062) (lf 25840603750407) (lf 25840603750407)) (node (lf 140750441922748) (lf 140754334613612) (lf 140750441922748) (lf 140750441922748)) (node (lf 9224444023324234301610) (lf 140753058463824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023)) (node (node (lf 10773348927599370608674) (lf 9372026947921477763116) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16040648847) (lf 8560262105793049591822) (lf 16040648847) (lf 16040648847)) (lf 7852679253) (lf 131948912074782)) (node (node (lf 62125695688749) (lf 1135039055815114836) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401673) (lf 1107976775717486630) (lf 5973401673) (lf 5973401673)) (lf 141304358887647) (lf 138546787188803)) (node (node (lf 12953526455) (lf 138004279394352) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668568) (lf 9076770962947600744504) (lf 140752589668568) (lf 140752589668568)) (lf 3522869) (lf 918833285130780688))) (node (node (node (lf 14161436819) (lf 1080969471201902622) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115941660810297348) (lf 1062926485121531916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9298240007368016167116) (lf 9076897090125446414440) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359103)) (node (node (lf 1515687) (lf 1080962874132201524) (lf 1515687) (lf 1515687)) (node (lf 62128917192721) (lf 9076861015148939018260) (lf 62128917192721) (lf 62128917192721)) (lf 140204310192311) (lf 1080958479508570156)) (node (node (lf 12282405043) (lf 1071941932861472780) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 1071957873766367280) (lf 1827027) (lf 1827027)) (lf 1157564759124345024) (lf 139646433132611)) (node (node (lf 2056381) (lf 1130512371275055172) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 972885277557784644) (lf 1925283) (lf 1925283)) (lf 3293509) (lf 918839882200645648)))) (node (node (node (node (lf 4630814725) (lf 131948912214032) (lf 4630814725) (lf 4630814725)) (node (lf 12953559213) (lf 1130537660177088582) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 972886377069412422) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 1237141) (lf 1080981565829988382) (lf 1237141) (lf 1237141)) (node (lf 57730333745221) (lf 9076770938758344933388) (lf 57730333745221) (lf 57730333745221)) (lf 16040911023) (lf 117660831105040)) (node (node (lf 90673421184014633310388236) (lf 1080963973643927606) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48934106488855) (lf 9076770944255903072278) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862694456) (lf 1135006070465912884)) (node (node (lf 1499191) (lf 882795697320525860) (lf 1499191) (lf 1499191)) (node (lf 1024093) (lf 1098997064119550000) (lf 1024093) (lf 1024093)) (lf 3473693) (lf 5637390352))) (node (node (node (lf 3020038157) (lf 918828887084204062) (lf 3020038157) (lf 3020038157)) (node (lf 12819292335) (lf 1130534362850115672) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 9076861042636729712710) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 4362330129) (lf 7527136367765052981292) (lf 4362330129) (lf 4362330129)) (node (lf 100344237589254090412032012) (lf 7969822180245194080270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419347177) (lf 105564055535646)) (node (node (lf 61026049810471) (lf 1080987063388209224) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 1062939679261327396) (lf 135804116066455) (lf 135804116066455)) (lf 141304224653501) (lf 1008911876090257472)) (node (node (lf 9076653869361651925158) (lf 1130531060959739942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 7969885253729721565240) (lf 17114587351) (lf 17114587351)) (lf 3326247) (lf 1144008871808172048))) (node (node (node (lf 11678113930) (lf 1080962874132037662) (lf 11678113930) (lf 11678113930)) (node (lf 581699) (lf 140754334695542) (lf 581699) (lf 581699)) (node (lf 62129722466349) (lf 1099009158747635792) (lf 62129722466349) (lf 62129722466349)) (lf 3408249)) (node (node (lf 15369347237) (lf 864786790799114286) (lf 15369347237) (lf 15369347237)) (node (lf 130855441318030) (lf 9076861011850404134926) (lf 130855441318030) (lf 130855441318030)) (lf 68727329169461) (lf 138551552344094)) (node (node (lf 35737416605713) (lf 698139315498287116) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288969) (lf 7969885243834116915238) (lf 6510288969) (lf 6510288969)) (lf 9445881521099197104318) (lf 1080976068271767619)) (node (node (lf 12953526453) (lf 17181925424) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 9076861034940148318264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506487) (lf 1135006070465789968))) (node (node (node (lf 5704425491) (lf 5637734430) (lf 5704425491) (lf 5704425491)) (node (lf 15302435010) (lf 7969822179145682452492) (lf 15302435010) (lf 15302435010)) (node (lf 9298226494919463764140) (lf 9076897092324469669996) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473791)) (node (node (lf 1908921) (lf 1008905279020630068) (lf 1908921) (lf 1908921)) (node (lf 5839167571) (lf 891795194289455126) (lf 5839167571) (lf 5839167571)) (lf 1144050111280234678) (lf 1144008874291871788)) (node (node (lf 8929043885775664726162) (lf 882790748645785614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728715) (lf 107757508788272) (lf 1728715) (lf 1728715)) (lf 1157563658807279808) (lf 1135030262339436640)) (node (node (lf 2056383) (lf 1130522266879852612) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 1098986069003206724) (lf 1876069) (lf 1876069)) (lf 3260743) (lf 1080969471201902608)))) (node (node (node (node (lf 4764917767) (lf 1080981565829988368) (lf 4764917767) (lf 4764917767)) (node (lf 16980091053) (lf 118757658394704) (lf 16980091053) (lf 16980091053)) (node (lf 7449927719) (lf 1098987168514834502) (lf 7449927719) (lf 7449927719)) (lf 3408215)) (node (node (lf 1777813) (lf 1135030259721961502) (lf 1777813) (lf 1777813)) (node (lf 12175328511995280900106) (lf 1153056753933271052) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 62129856946225) (lf 131954482479120)) (node (node (lf 130303739076749) (lf 9372080996614564446262) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 90165322580004) (lf 65426780905495) (lf 65426780905495)) (lf 1007731) (lf 1008906383028650038)) (node (node (lf 65424767508503) (lf 137999715794980) (lf 65424767508503) (lf 65424767508503)) (node (lf 138553499295948) (lf 1108015258624950320) (lf 138553499295948) (lf 138553499295948)) (lf 3408159) (lf 138546786844688))) (node (node (node (lf 112711552835723) (lf 1080958476085461022) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581121) (lf 1062977065811017832) (lf 1581121) (lf 1581121)) (node (lf 7584161893) (lf 1062968266563715152) (lf 7584161893) (lf 7584161893)) (lf 3244397)) (node (node (lf 794689) (lf 1008900880974020652) (lf 794689) (lf 794689)) (node (lf 1062970472097464516) (lf 882783597659455502) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 111830139851395719213236274) (lf 4832387102)) (node (node (lf 131403384938639) (lf 1144046255204073544) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 140748494864420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700) (lf 1135012667535679552)) (node (node (lf 1515577) (lf 101165472088112) (lf 1515577) (lf 1515577)) (node (lf 6510288977) (lf 1044936275599687736) (lf 6510288977) (lf 6510288977)) (lf 3457327) (lf 918829986595848208))) (node (node (node (lf 5435957263) (lf 963870381587218462) (lf 5435957263) (lf 5435957263)) (node (lf 1630403) (lf 738667310071709708) (lf 1630403) (lf 1630403)) (node (lf 139104127639725) (lf 9003056061838852423768) (lf 139104127639725) (lf 139104127639725)) (lf 3219847)) (node (node (lf 30239724199943) (lf 1008901980485648430) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843418185) (lf 7305793440084505690132) (lf 62127843418185) (lf 62127843418185)) (lf 134706416615604) (lf 878297596391964716)) (node (node (lf 11215908654132681342992) (lf 828747552983023628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 778315) (lf 1098969576328790054) (lf 778315) (lf 778315)) (lf 141304358904033) (lf 1144026463994478659)) (node (node (lf 499755) (lf 1130522266074546232) (lf 499755) (lf 499755)) (node (lf 1876163) (lf 891820483728162884) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 918834384642424848))) (node (node (node (lf 12147925139) (lf 138546787188766) (lf 12147925139) (lf 12147925139)) (node (lf 98531217821732469624815622) (lf 7969876222341210996748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826438324271) (lf 13086474256)) (node (node (lf 3154468875) (lf 8855401024664405458996) (lf 3154468875) (lf 3154468875)) (node (lf 16309182611) (lf 7305793441184017317910) (lf 16309182611) (lf 16309182611)) (lf 7986913385) (lf 918841538044854318)) (node (node (lf 31339638464533) (lf 1130531059349127182) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 108857020432432) (lf 1663131) (lf 1663131)) (lf 3350935) (lf 1135039055815114819)) (node (node (lf 2056363) (lf 1130537660042870852) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 8707836088069808390212) (lf 7315693605) (lf 7315693605)) (lf 3424585) (lf 117653516124176))))) (node (node (node (node (node (lf 1335435) (lf 112155823800336) (lf 1335435) (lf 1335435)) (node (lf 4094074925) (lf 108862053679174) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 8707908145663846449220) (lf 15638241477) (lf 15638241477)) (lf 3457357)) (node (node (lf 10256777031044682629126) (lf 1135019264605519902) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933166964805) (lf 1062926485121794060) (lf 48933166964805) (lf 48933166964805)) (lf 16175194347) (lf 98966985670672)) (node (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 8560181045397803286550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986683961) (lf 1144009973803499566)) (node (node (lf 93091568025198314593337364) (lf 1130531059751780372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402717) (lf 129749620490288) (lf 8389402717) (lf 8389402717)) (lf 3162383) (lf 94560953024528))) (node (node (node (lf 11476770955) (lf 1144037459110920208) (lf 11476770955) (lf 11476770955)) (node (lf 8523341879) (lf 130852286480464) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 8781623065464292442182) (lf 16577798375) (lf 16577798375)) (lf 3440987)) (node (node (lf 172045) (lf 8855220876281263800364) (lf 172045) (lf 172045)) (node (lf 1679437) (lf 738668409583337486) (lf 1679437) (lf 1679437)) (lf 13577312605488510992432) (lf 94568939094046)) (node (node (lf 8707709974640019669132) (lf 1080969471202066496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804250415315) (lf 7305793448880598712356) (lf 135804250415315) (lf 135804250415315)) (lf 2072701) (lf 107215269199936)) (node (node (lf 135802102669479) (lf 140754334023716) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604055) (lf 7305793459875714990136) (lf 8523604055) (lf 8523604055)) (lf 3309861) (lf 864785690750451728))) (node (node (node (lf 1171471) (lf 963865983540641822) (lf 1171471) (lf 1171471)) (node (lf 106115624304824) (lf 1130538761970434152) (lf 106115624304824) (lf 106115624304824)) (node (lf 131957033582820) (lf 1062977062656868432) (lf 131957033582820) (lf 131957033582820)) (lf 3375473)) (node (node (lf 1400995) (lf 9371864818334892130348) (lf 1400995) (lf 1400995)) (node (lf 1062970472097415308) (lf 1062927584633421838) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16309182643) (lf 123156241842206)) (node (node (lf 1071961176664227982) (lf 9372026965513663807564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106603593) (lf 828753594659766310) (lf 48934106603593) (lf 48934106603593)) (lf 14093884496544365527102) (lf 5637734467)) (node (node (lf 106115288719541) (lf 10402529328) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095064) (lf 140749837041720) (lf 123709958095064) (lf 123709958095064)) (lf 3375413) (lf 819754091852234768))) (node (node (node (lf 5436219409) (lf 105558753935390) (lf 5436219409) (lf 5436219409)) (node (lf 55531042086981) (lf 76971183046668) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104127590573) (lf 9076897081329353392216) (lf 139104127590573) (lf 139104127590573)) (lf 3473789)) (node (node (lf 15503581351) (lf 8855301945472603127860) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192777) (lf 1044916484390387732) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631) (lf 918841537910636588)) (node (node (lf 1466419) (lf 1044920335097200652) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 972878680487821360) (lf 1810635) (lf 1810635)) (lf 141304224555201) (lf 138549404860500)) (node (node (lf 1548467) (lf 1130538758749208632) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 9002902928456405270596) (lf 1892515) (lf 1892515)) (lf 3547567) (lf 1135007169977434128)))) (node (node (node (node (lf 4630618117) (lf 1144026463994478608) (lf 4630618117) (lf 4630618117)) (node (lf 8389107757) (lf 1044943975603830854) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 9076897070334237114436) (lf 15906676901) (lf 15906676901)) (lf 3293521)) (node (node (lf 14429642899) (lf 138546787287070) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745223) (lf 140746884251660) (lf 57730333745223) (lf 57730333745223)) (lf 140203907735727) (lf 13086818320)) (node (node (lf 59926672416781) (lf 1008906378532159542) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400518164) (lf 1098960780235767830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7047159865) (lf 1008905279020490804)) (node (node (lf 9002857885867424759956) (lf 90170355744804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761941) (lf 17180524592) (lf 761941) (lf 761941)) (lf 3277079) (lf 105557411479568))) (node (node (node (lf 7453250302387237781643) (lf 810742494416699422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953575607) (lf 1044953871208480856) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 8707908146763358076998) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 253969) (lf 8855247897879028072492) (lf 253969) (lf 253969)) (node (lf 59928820162573) (lf 78070694674446) (lf 59928820162573) (lf 59928820162573)) (lf 132507192107241) (lf 98960543219742)) (node (node (lf 26941189316623) (lf 123151745450056) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 7969885242734605287460) (lf 135804250415255) (lf 135804250415255)) (lf 114852565098911132447113276) (lf 107215269298240)) (node (node (lf 135802505322647) (lf 91269867634726) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843423) (lf 8707746009480191049784) (lf 1843423) (lf 1843423)) (lf 3227943) (lf 1008900880973791248))) (node (node (node (lf 9961448974183116652550) (lf 98961684070430) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 140750441922744) (lf 140754334629998) (lf 140750441922744) (lf 140750441922744)) (node (lf 1941613) (lf 1099008059235991632) (lf 1941613) (lf 1941613)) (lf 3506547)) (node (node (lf 10773348923200854310916) (lf 9372080991117006307372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040845455) (lf 9002983963562884136974) (lf 16040845455) (lf 16040845455)) (lf 8389566549) (lf 131954482479134)) (node (node (lf 35737416622097) (lf 9371954913417183887446) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332287332425) (lf 882796791798988838) (lf 53332287332425) (lf 53332287332425)) (lf 141304358887615) (lf 139646433034307)) (node (node (lf 12953526455) (lf 129752774836272) (lf 12953526455) (lf 12953526455)) (node (lf 140752589652184) (lf 9003056044246666379320) (lf 140752589652184) (lf 140752589652184)) (lf 3359031) (lf 98961684070416))) (node (node (node (lf 7748434236364146507923) (lf 1135012667535654942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115943859833552900) (lf 1098955282677366796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9298240007368016167084) (lf 1153055660595642472) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3383707)) (node (node (lf 1908903) (lf 8855355988668131672116) (lf 1908903) (lf 1908903)) (node (lf 12396716465226405969936) (lf 738672807629848598) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 135805189939383) (lf 1080971124496269356)) (node (node (lf 12148170899) (lf 738675560569667598) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 1098979471933243440) (lf 1827019) (lf 1827019)) (lf 1157564759124213952) (lf 1080981565829988419)) (node (node (lf 1564851) (lf 107762542051396) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 1044942872669454404) (lf 1990851) (lf 1990851)) (lf 3342661) (lf 105558753935376)))) (node (node (node (node (lf 1543626759) (lf 138546787287056) (lf 1543626759) (lf 1543626759)) (node (lf 16980123837) (lf 1130538759688732742) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 1044943972181082182) (lf 7449944167) (lf 7449944167)) (lf 3473749)) (node (node (lf 1515671) (lf 1135024762163740702) (lf 1515671) (lf 1515671)) (node (lf 57730333810761) (lf 9003074034455920082956) (lf 57730333810761) (lf 57730333810761)) (lf 17114718383) (lf 123156241842192)) (node (node (lf 90673421238059478307651596) (lf 1135007169977679926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426915254295) (lf 9076843001849941131286) (lf 65426915254295) (lf 65426915254295)) (lf 1693417238545760312) (lf 1144013272338382900)) (node (node (lf 31339772796967) (lf 891802896575283236) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305037) (lf 1108004263508508720) (lf 15101305037) (lf 15101305037)) (lf 3490077) (lf 117653515780112))) (node (node (node (lf 5167521805) (lf 94563637493790) (lf 5167521805) (lf 5167521805)) (node (lf 17114325175) (lf 1130537661385048152) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 9076897071433748742214) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 6509813777) (lf 864785692092792876) (lf 6509813777) (lf 6509813777)) (node (lf 100344827939109294114947084) (lf 8560117990604973473806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507124990184) (lf 105557613084702)) (node (node (lf 61026049777679) (lf 1135030259721961544) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 1071946878650286116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131228) (lf 1008913531800387648)) (node (node (lf 9076653869361651925142) (lf 1062940781927301158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 8560181064089500958776) (lf 2089183) (lf 2089183)) (lf 3391789) (lf 819750793317302288))) (node (node (node (lf 1140973581) (lf 1135006070465789982) (lf 1140973581) (lf 1140973581)) (node (lf 614467) (lf 639588116121894924) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 1108019656671526992) (lf 68726792233005) (lf 68726792233005)) (lf 3424633)) (node (node (lf 125906229502117) (lf 7896071250339426730030) (lf 125906229502117) (lf 125906229502117)) (node (lf 130856783528078) (lf 9076897040647423164430) (lf 130856783528078) (lf 130856783528078)) (lf 138554908754148) (lf 139648916504606)) (node (node (lf 62126769446957) (lf 738675560435449868) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272279) (lf 972868784883367974) (lf 15101272279) (lf 15101272279)) (lf 9408965512754617893054) (lf 1080976073842098252)) (node (node (lf 1515701) (lf 1130511270958104632) (lf 1515701) (lf 1515701)) (node (lf 1892581) (lf 9076897063737167347768) (lf 1892581) (lf 1892581)) (lf 3178809) (lf 1144013269854748688))) (node (node (node (lf 5704425477) (lf 117653516124190) (lf 5704425477) (lf 5704425477)) (node (lf 125358017388738) (lf 8707691942095406694412) (lf 125358017388738) (lf 125358017388738)) (node (lf 9298240007367613317292) (lf 1153056760375722092) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506559)) (node (node (lf 127555698213028) (lf 1080962874132299828) (lf 127555698213028) (lf 127555698213028)) (node (lf 7718215763) (lf 82468741185558) (lf 7718215763) (lf 7718215763)) (lf 1112522164304265398) (lf 810743601377476654)) (node (node (lf 1482805) (lf 85221681266702) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 972885277557686320) (lf 2056403) (lf 2056403)) (lf 3162371) (lf 1135030259721961539)) (node (node (lf 1466539) (lf 1044942876092203076) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 1107993268392165444) (lf 7315726437) (lf 7315726437)) (lf 3293511) (lf 1135012667535654928)))) (node (node (node (node (lf 4765048839) (lf 1135024762163740688) (lf 4765048839) (lf 4765048839)) (node (lf 1564735) (lf 138003205521488) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 1107994367903793222) (lf 7986798663) (lf 7986798663)) (lf 3424599)) (node (node (lf 1777849) (lf 1144037459110920222) (lf 1777849) (lf 1777849)) (node (lf 1679563) (lf 666610813397794830) (lf 1679563) (lf 1679563)) (lf 62129856913457) (lf 138549404860432)) (node (node (lf 846771849111306380) (lf 963875879145504832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151174) (lf 972867685371478052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827) (lf 1008906378532118582)) (node (node (lf 30239992635415) (lf 1130522264732368932) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1108016358136594480) (lf 1826911) (lf 1826911)) (lf 3440927) (lf 139646432690192))) (node (node (node (lf 11543879818) (lf 1135001672419213342) (lf 11543879818) (lf 11543879818)) (node (lf 4362543153) (lf 1130533264412213352) (lf 4362543153) (lf 4362543153)) (node (lf 7584161865) (lf 1071975465952673872) (lf 7584161865) (lf 7584161865)) (lf 3244399)) (node (node (lf 303139) (lf 1080958476085690412) (lf 303139) (lf 303139)) (node (lf 990904631520952460) (lf 8560172033800502018062) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577896691) (lf 112155286855710)) (node (node (lf 855780147877691534) (lf 1080976068271833164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 8707836070477622345764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087) (lf 1135014321366990912)) (node (node (lf 3825655861) (lf 138001057775664) (lf 3825655861) (lf 3825655861)) (node (lf 12986944728738600517712) (lf 1062950674377605176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801) (lf 963865983540641808))) (node (node (node (lf 44533509398543) (lf 1008906378532012062) (lf 44533509398543) (lf 44533509398543)) (node (lf 1663171) (lf 7969732107153134878732) (lf 1663171) (lf 1663171)) (node (lf 132507057823917) (lf 9076843038133824847960) (lf 132507057823917) (lf 132507057823917)) (lf 3375485)) (node (node (lf 10846928735012479320070) (lf 1080959575597318190) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388905489) (lf 882786896194338836) (lf 44535388905489) (lf 44535388905489)) (lf 138554908639412) (lf 810742501865848876)) (node (node (lf 11216124835161333678124) (lf 1130504670935449612) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 680011) (lf 9076861025044543668262) (lf 680011) (lf 680011)) (lf 141304358904001) (lf 117653516222531)) (node (node (lf 516139) (lf 1130531062167699512) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 7969885260326791331908) (lf 1876131) (lf 1876131)) (lf 3473723) (lf 100061195714576))) (node (node (node (lf 12080816274) (lf 139646433034270) (lf 12080816274) (lf 12080816274)) (node (lf 12027736550504384708614) (lf 891789697402585100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 69826438291503) (lf 94568939094032)) (node (node (lf 11745468587) (lf 8855446060660679245876) (lf 11745468587) (lf 11745468587)) (node (lf 1089988771729391762) (lf 882787995705966614) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986913369) (lf 95668451049518)) (node (node (lf 64325255864357) (lf 1062934733740933134) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956932425629850) (lf 972886377069330480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3449251) (lf 1135039060579942512)) (node (node (lf 9224227824150015983770) (lf 1107993270875504708) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 8781623064364780814404) (lf 7852564517) (lf 7852564517)) (lf 3457353) (lf 123151745351696))))))
set_option maxRecDepth 524288 in
private def p19777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bc58d8b1d003e108c20f806100b62cec52e8aa7084e00946a081951ada101425f844709ee13cc24d83110a7e09f402a85f7092204ac3158b370c8612126b6c33f1645350600f8d411a8d35ae591801d01de2c6c0608423033235040714d5f866a2cec6ad8d5e9a6f16d459b85e3083a04c469b441f803e107a6a0cd410b69358e59980f51ac535566aa8ad89acf353c59a45f3884e354a045c6410156163c04545e98bd2197400f85f29ac703bc6b18d6715dd35a607081630b7f16fc2d54d67963a2c8c11f809916621fac283850d049e2cec59c8427080a12fc223855f09e602442784d6583d204fa6b1cb1b164606640408b1d047e1fac3ed8d61845e06cc0f382469abf141c5984d459a8a2cda139c25b04e5107e20f82bb1a1d357614f82d69a1f03046874d4d833606646a68b3a9ab710a4196c25d065934ee1f283e700150aee69d85f684e70aec1394d59880e111a6abc42304aa06540d48d4715de16d418a85e30bf209f266cc25d084e33620d6c39919dd06ae0d581ad03fd35560538a5c8be717cc6334d0f8842343a6a9c50716753546699846c9a9f12fc29884d69a9b0cd45774d4b818210a4071841d166e35262598446838b08fc0e24d478182108c0714d4589662cf26a1c12f01c135062f185f918cd107e12a841f062609f269fc5a9167134f627a84f7085a339269dc62b0b6534e61f484989a6f19142414d3582620382699c3e909ad0cfe2868b3884eb097413a433d867a0db419f4303897e10441f9426d860609b2643c25b190d021e12a827d010e17d60c985f4837710cc14141b9837207bc0dd4d31802e02ac0434ced817e33b2697c23318f916263288588865b0cb41414d2d8836006c0714d2b818201ac0cc80e3011234a62d881938c82163a0c8c19303ce0642663c3af079515461db848d0aa1137e11c8cc689b70a7c169447789be0f6c26d447388ee0f6423940398a320e4401c8ce708ae045c693c6670b7319342dc4d2589a2134c4944d2385b20b440168054836306c40d480f69a43009401f4d1f897e1362566c23503652ade52b805d159a2ada569c3d707b2126255bcab5156e142455c4acd959a143c2858ace959b2b342868ad294b30dc41694a5794ae312461d850d1779033e05f800d0222033a52bca571882142c5dd4a578a1e14245e1405794ae015c52c8061155d347601280548087009402144f98a42147c2b744f589ea0f8c27c4d1b872e33ba1e7c36306ce0b421e6c3cf06c60f3233cc6790bc3078c2f385e09a33069433985d38cb2174a68bc42d0a9613ca68ac4f309e206c419c4d138462126202bc05b00ae299a688c025008133f6052804099c333f45c24a5780ba018c0338a5699bf337c6704101818e04040054d0f8336038a686c12f0f71342e118824698cf108c13dc25504f52f36633850b0a122f32633cbd70a1e319a13bc25b04ed2f2628084ff179134261d782d28fab34243ea84cf0f9d342626884d3102d170e32885c29a0f110407085e50c6d183e315860e8b7f196c2df4d0580ce0184545466d8cda19bc3084d03860e340633286158cb2185267fc88d015e205267ecb8b09fa2e3267dc25b04e933e63fa889b81621e6a32bc823015e226a260c4c109ad15fe2bf865684d7094c13545f18cb617c267bc36b06fa0afa67ac0bf019d14a628c852899e710942234cf184a60fe4149826a99df0ebc1e34ced82fa0fec00880d099d703fc015805499d314841da84ed0aa5150628d84e50a81339e10784570a5933961d88ce499070e442288c8299cb14842b08ce3846615522cfccbb0b3d14ee1cd853a84a3147c29c853b097e102c1f9424f84a20794127462d98fe18b2670cb9116d2141c5cc4cdf99be2d9c2828b9699bf143c2818b7099bb08e42ab4cdb836e05b403f4cd986560a0a66bc433097e06a427b4cd599aa2eec5de85031789335666a8c3b0a0e312a66ac50f0a0a310a2abc5210aad176632085d899a7096c668c0c300150ae620682b904ed260e32e858c9303260c4c0837e8bdb18ac2f645a38cba168a2d4c4bf09ed15f62be85a8805f02940174ccf872e333614f82be81d303140744ccb87d21362664c1d9193d331e29083b7092e1552662c0c5086e03a2661c2170499248649085610aba248a490c9430abe248231ec6510c79173625f84d68b0b16142e64cc18a3e14ea65fc65d0bd116de33185b6997b1984317461b8c3619bc32f46218c66188265dc57f0c3d32e62f6862b0b4d32de2f4865d0c7132d6268820b0a5532ce225846e8c97192c2544cb18cda19bc2e34caf81fe0502656c427088d32ae20284d907c6111a654c3d709e5329e21684f28c9719b433786468b0316043254c8f841a323a652cc7f0cbd328e33886611931328640280af10fd327e10a82469933082464c4c9d83b2091a64dc0c7019207fa644c5191911326628c839509a214aa2c9c6630b25325e0698219023d172633185c8992b097c130837e99270d2417a830a895b32042564c9188a6045a647c39508a614b2646c0b901621e42645c169034932261ca852a990f104413a4c858b42179632d85aa848319e412085850bc904ee09d86750b7b19342de45bb8cde16ea641c4a90a5a320632486618cc619822cdc66f0b3531fe337866c98fb074c10982468b2f086409041df83be045a2c1c5830b2d) (ReplayFast.packedGroup 6 0x19662da84230bf304bc0d4c5f903520382321ccef075e190a328c651165e0a14595465185220a2c593464f875e136a326c437050519162148282890333bc1d784808c6b02bc3ed4633886a3452043c01d010d18c628c8c828c57106c599441f87ee107a314c42d1a9d00e610780388c4f083c648430384b60c0a2c7c01f0b1d150627e8bc88a5f1464673426f874e1502066c5190a5d02fe05f80cc81a302fc06840df84a609ba060c0c101bd09f612a827c81c3030407045438a36150a2a4c51b0a91151628d85448c4b146464745e78a3232d2295c5190a5509fe12a827e8a5b146429645478a36151a136c29504d916662f385988bbf18cc2ef46238c6618c2304c6330c1115ee315857a8bef18ac2fb458b8c56162a303c64d0c0d17fe32685fe8bfb19642fe45cb8cb2172a2eec6630bb915e633185788c07198c30146018cde18022e7c66f0b9d0a76328829c8c1b194430645778cb615da25ec64f09790f5631a83d486c3189c1b046018c460d822efc62906c117763128360853b180414e41e38bbe078a2bcc5dd03c5000e2bc80028aef15dc001457b8af6000a2f1c3e908dd0ff600f8d46837709740dd40cf87fa033a2a8c5210aa116d600f8c668a77147c29d45558462327a2a9c52119c50ae612d82b880df028c03744c98a46132229ec5210aa514e6290855481b3030c06c427184b609c2226c525089914de28f853885ff147c29b428384ba0a0a0bac0c902e9098613082fe8843147c29e43338422322216cc3b7084106c621982d8830308dc674412983ee07c40da40e783022cb4073801f163604a407681b116450606094818101322cc20c0c1290302143c281850916462cec59c833519ad04a61998b2315de06042f1801d0b6a2cb2091c12303d204a2321c36705ad178e0738333164606042dac5b50c862cc22dac3331a55128e2088274867f01c4050433381da2bbc58d84a3013e2cc400d80e704ba060420d80c11336267459e809b15b201ac58e8d17154e0cfc0d08b3b03760ccc19882c9059a0dfc59b849f026203842da85e30c8a120c1e9844916662cd414a82b916510cfe00d80c1067e34a46964d17803603040978d311a520382251c1811646345c2514b3d84ba2cf268bcaef16362c8c0c0801b01ce190e4868642967b0c4418b81bb167509b6009826c921b097419581ba8beb112c23641b18302143c0d88b3089030d9c1694273881a09ca073cb2d0302039c598828f0a1e140c2848b2316762ce459e80ed097e2c6c6ab848081cf027407341a98bc616d2073c181165a2b64073890d1636353414785030a122cec59c8b3d097e12040c0828f083209540ca81a915de0c5419f85f504f912060c08d17166e2c74060841904aa127c0988b3301c20f4c2da85e30bf2191413e8d4b09013536073809f1661352e1888d4a9a7f0a7c1614d07885a3532599c0c10262127c683490d81da039e0738d528947143c59840e79646060459680e705122ca46438b3281cf039c04c8aee8363190c0c08439065e06c421a8d3e81cf02045918181165a106412a8439163a03dc6aa890d01ce3474188813d04fa2cdc2fb849f0c5618ec1d982d109460dd41a0490d954e016c24240e79ace34740738d3f1676067418e890c9acf039468e4d63853e0b42309c6630c2509b612983f904d934d612a8d349aa734ac5984d4f9a7213c2071c0c101c535362a584f09a9714fc27a4d3f8302142c69f4d458816353a695cd2b030134de029800a9a6b0c5413e4d2b8a1e2c8a66ec0c11a692cce2858b3894bb0c7c30fc3610c3e1964313465d8836350a321c505167518fe1fc8417093e1102251c1810882142c1fa83f71672359c59e4421892e337220fc4a308810cfe03580888303107c0c042d984ba0cd4141418188422cc4591833f08422cc45918d531666101459e8d6d16360604599842904ba0a0c19a8aef00362c74223849b164635346a584b305b234da210cb330302356c2108aee85b312cc25a8d6285ab0b541b782d883032ccc07a81808b0f196c2c345f38ca218fa20fc0f516650606596818116462cc459985f3083e2ccc59882871652101c223849b1ada2c6c58e8423003e190c0308a5d04e62cd46a285d78846007c06081310bad190e5918b1d047e126c32081311a8919060608d688303060459645d78892038424185b50bc619120c0c099030116ae2ae858d87620f2a028c0ab00a106066b68b1b003e2c8c577858f0b6a178c2fc842304aa060459d831d04fd06066b68b1b003e2c8c58e8aef0b1e16ac32d85d70332027456c858d1652321c59c81810389163604e8b33084e35b458d801f16462bbc2c785ad0cba16342118ad91a56004c03583110c82190a2edc66f0bb6078a6b6c0ef166535662148d589ad708cc2af824c9ac72cdc2248b349a8703046a14d5f897e13c266cc403089612bc238464396720604182807a8c83101425f84dd09ae13dc0b6821b0315163e0cc8d46890b02ac3c8441f9666358c20f80f5085209741418b231abe2c8c214825d05060c440778b1b163a35345778b1b0036030412e806100b629745538025059a2cdc098841d01c216c4320858f011201a40058d1d01922b3438c4421964610a412e82830622336459d809d15b203bc58d801b084234aa20fcd63166603d45968d6b15de02645988b2304aa)) (q (ReplayFast.packedGroup 6 0x1f2e05787cb01661ffa647c0d3190614c40904c8381a6063263bc2150b5d23ae05988ea98eb02cc49a4c73875616243388661016632644754c6b8166243a46dc0d30241234e0ec865a8f97120c0ec85690ace0eac10a87cb1276091c11789110b1219c43308333099e24c23e5c555075608b43e585470a8a11ec27084e509ce0ebc46d88d318cf02441ab833b181b0d9467747cb8ace1f2c401c0af10051f2e33886610f9608441ca852d089e335a3e5c0310ce219842c98215048e07bc10880af066632641ca80a9099630343e54c6386ae33ba628c39108a230d6108852c981b01c40c74bd583b215525cec47b0c952d7e1728630968704b40d1446388c63302311c6690c460efa598c38d0bcd192e3258546856f180c15b4b298ad2331a58cc5bd02712bb6115822d10852b5633886610bcd2a660fb81209307091c0f88120923f08cc2b0824c8e330e34267852a8c1f133c1994609994a14aa2fcc5150be715fc33945e9994a16222e2c615060d16be118824c8b5b13ac2a24589844e161e27385448947081c1c5803b090b01e4054448383b2093a21dcca50a890ffe310867687a7182433443d18816136419ec3e908d90ca611680ad0a8a0204192c4e1036d0bc6072813e858f08bc0e7824a84ff1004006427d8c220c320b1c2e502c509b618881950909064e1f484dc82c717a4135415d8c3a0c7a071c3fb001903061fd8417093e005c006408f882a33ea045c329064a0dfa043c41d19b901760bf805c80d31014223405d87fe0342009c16d036d00060008013013e2f52028c4a5051a1102009c001010e026458c8069010e03cc5a18401000203bc5af805100d616b42d1801300b902261178c7c810f31ac6288087168602240758b5e81132e74000850b18ea321c6068051052612944ce86370bca01ac04c8b18810f01445ce80010a1631d46438c0d052612944ce86390b4633b402ec09d15d90146000805118d610ec20b841918e630d4166809915aa2c6402e8c5080a331440008b9d00a203bc5af8423083a30d46398d5b059a2c6456a801b033204bc06040518b5e16246748001173a108c20e8c3518e6356c1668b1915aa04bc02f8050801b00340858cf48027004c0be80d080f70c4413f406b80360664071402386c60cea010c08f00dd005e2d18639088100066318001186a00840118c6b002e0a1c034c2a11819005e6318017000230d40108b4300d210041ff8c0d190e31d2034c02318d62d0c034802318d62d0c5ce8177012a025c57681910022101406885a10bca31dc0778d1516be31cc00f842319b901a65ce80690f96019c628406981ea02545ea817d15d9008e5a182c707f60a3c20c8b9d01da2d7c62884a516521102010cce718c5000600b8c6300422b540118b5f173a025404b8aed17aa08fc6478c6b01e62d0c62882cd02fa00441de806718e604c420e84a102c619042e085c50002260c307807b06a60bc2011cb9d01de314463582cd094a0a5c25b80671001008600b8c63012e2f546488b9d012e2f5411f805b012a2bb4077842901e62d7c5a18019025e05f400880691a860f4406885a10b4a161c2e1804f0042008c54c402182ba041c0278021007d01a62d685af0b46170c068816307ea126c2234017973a2c640348ad5002e01ac61a808718d603bc3228b5f062203d40978bd50332030404585b0810f318c044841b010e2d7a044c06b186a2c640348ad5002e064c136808916bd09b61888ad518c62e7409780e1133616bc63985f3093e120c1e9834d0c55064e58c806915aa005c6318b9d01122d7c09780e10b5a16c465f819304da303413e809b190e2f32136c26d190502260438c6280d72c640348ad518c601ac00b8b9d084617e4044427d96622bb2044c27d18a1021e07682c680d72d7c07680ef196d01a66318b1919c62a646738b43173a01a45ea80ed01ea076404d8b5f18d62bb400d841b07f601ac0448c35067a0a3c18a87fd123e02d40434089811218ac6334089852e3142034c02516322e740de850f0a1a31ac63a8c7701de10145af81b90036066467885b10b66064c2fb8d1518e61074628827d186a097432283110112128c0348c0d001632d438c427d862a0a2c13e4d15884a3522678c0c107fa04c46338c3499d303bc5af4ce398c6338c673c0f101e632da671cce300622e745a1812302161ea465a8c0d19ce2f5404d80a715d9339e643850d18e9338e0308b9c99af085412381f1024932de1638c6a9907320c5764cb585223142648c50f18d5323e04b82c6991300541fd84410c7232fc2d1826b19ea0a9c08380429907143c04d8bd498cf0b3463942c78a1e2f52160c2c106ce0b1a5e4c13d086203a2553caa70cdd2cf617e84c500dd007600e8d349677073c1234b39845e09220f1c5b903c52cde1b9837d05a5120e0998482966b0f842364051802e0142599c23304992cc60358d30965b0aac6784b2b846e07fa17fc39905fd2ca631b85f18be216d2593c397057919be007866e890b038c15d827c80bb01742424b2385ae0a7c58ec02900812c6e3f2808510392bbe062800a95b30dbc1e342a1880e33ea017c2a1005d26664cb899906fd2a9e65b899c8cbb006432e499d87f211024cdc42f05051f6e14183d719f519be1568cf0835306a42da4663881a09da1b6c36d06ea0b4a32dc569049d) (ReplayFast.packedGroup 6 0x27ec14483f90c7617dc13d463b884618ec0288a2492230df4051836b014a0314005825b058a24444b5893101d62692498c10b0dce24be01b868092230dac1be825b058a243c1b5837d04b60b1408686e71222258415589649223096c488490f84b6243c08786e712230ac415789ee921f03ac4ab43f792da25ac1fb81eb03f604944ad80a303e602944ac814102621b7408689570186334c005896104ba258c00f82890c551b7605180a50dba1b6c00548ed821a255a0eec3a30a360e242ee411b84b6097c15e41158236077408a48eb817602cc3c745e987ae0f8423a84b6864f0c9c1bf41478982062a0a1c40b199611ba06ec497028e07c40a14011802217a406e48058aba123c40248dd89c206d243ec4ed10f922fe0408047015904a60728129028120ce272864a900b08e429c4803875a319a3f5c6610c1d18d61cc8d488aef0e642bb45e9815e02c43f5401181ba004431a85e88fff08cc2b08aec8ffb15a41e647cb873220ca3d4c47901b608c40a045e983b217a445f865b0f9517a60ec87a90bd21ff42d7824f0abe1ffc10988ea8fff076407e8247043e08344028c6b01660eac27389370a8a19c43308719125d00e607d814b00711ff663a85e983b2196c47681d9042624c43fe8483075602242b38911127617a430747a98f52120c2b480af10011ff6431893c8f5302cc3d447bb85f601ba3d4c17703b224d42d7824f126e157c49c822d07561ea40f381e518e63264635865f18fe151427084e5036e024449947a9840e210c07e88dd121e03ec2dd463581ba1ffc59986348b53158410b83990a6e33a443983570b5118d665080dd00221ea431a8803039e02bc06e83ab045a189432f8c7f10f6151423d84e109ca1eec3fe8091191b03940dc4803900621ce10b8567058d18d606e863501ba0eac00887a910e617a4312487381ba21cc1cc880290e703744398802973b085c66047a9815e1ea2599c56109052bb610981d5049522f60a680fb08aa00ec08b445f88be199243fc47b10f521f604881b690f708b41d5854690c708cc12348598466156c125484383b2342a3e5c0b31179128e10684a309aa166433587ca8327159c29b8cc10816064c23848338ace330233cc3e31a7117ce1c8852c8b77146c27381690cf215122c6c14d1739145628a85f30a8910f62b0858c83bf0e5c66340dd81ba21ec646886311a610f20c2c48d19c90376646886303b2037443e8011106632344318185048e08c4117823310b221fc0ef86710cc218920efc4e710850616599887f002220cc06e887d0c4a199c2dc865f0b7631fc0f481e503ce114c107818510b232dc0da84e11086050423c87910a86056401a81de9087210c5768d5388f6150a65bc0db01ca210c57680fb029a354a426c0e502810616599887f191a218c008883301ba21f431286650afe172c32f85cf042621341078169044e13440df84e7030a144c0d180cb0872036c07b4b33991a218c1278561087921e60f481e503ce03940a0854b036903760088833041a0372439c567198d16be2b2824e81bb323443180dd0ace10f22c3c38306a20efa06ecc8d10c6085c06e8b3310fd03766468863042e0b1c42c80dd191a218c10b822702d2161c2d788428b0f004441980fb10e621e42c38c8d10c6085c29d846110f6146c1d1887588f619e42a348738b0e0e6c6634587991a21cc2c388791676218a2dbc399198d161e2db862f0ce232344318217070a21d465b887f07460d441df82e110f615942d7824d15da08bc2c388589aa711ec09c4cb7991a218c65ac2170ab62cca2c3c3a30b0d16de0088833007632d464688630aca21ec22a85b7196e210c2c98875191a218c11880111066128c63e884c996f03ec0a68116996b323424188629677159c24147cb88ae0e44066452f872214ba35dc29f057904260f081090309192e17a8349064515de2b18cc688bf18541854011991a004222dc45f08b60fca231c3a7196d00463e58011087b21e405d879081fb08bc59d40118f96192c43f8863042a32d443e856708c60e6443d8537099600441638858802331dc421847b15da146c35e86bb020e139c2a186710ce6174c2bf801101bb2134039c1d3049d00462e4820902d206fc2bc8185030e068c28980fd002201cc06e843d0aee168467a4d4f8cd6183a673c4d119cd32d63e5864b10fe218c65a88d310f532d610a81d90aaa091c4218aed045e11ec42c84e70a8619c4330860f10e9192e3e58863042a192c48f88788c971f2c4318233042a0e24126824718fa156c0de81cf109a21f442c84d102d232d403c8874856f192c254835d056e19226a6c169037e32d2318c47b0c61352e1d185888cdb0bd41a484e5061619b42a24d49876215641e54d47875208b4272843b8876183a6a1c21d08c50cfe040833e9a6b034c0c54d3188f6151a154c2a9060d338e2708ce29a5b103467d4619830e16162c286189a5705a4694c4d519691f2e05887ca9a2f0eac2c443d387a60aca678c55d079933a61d8855907911f2e3e580af0fd5339e0b48cb5841632d2231c39908c5338e048833a88c7158c2314cdd8ac60f3265bc4e50a89324632f85e68b53339411983b10a7a10b42d447cb8f96324410a891f0f96328265ac1870b963276332852a9923085440282331939201649c80b710091ffe05980af0ffd))) (q (q (ReplayFast.packedGroup 6 0x33d206cc26301b225ac0fd81eb04f70484052803e84c703644b5837d01460dac0528cd3057a33f2071c0a3014a334206cc03101b1013e071804e82c30e5461a40e3817a02c43cc406584c6058202cc0150802038c13f404f91d61fca00cc2950021003e00c800f05120a54505401993d627dc14789f2801f003c507401787ba0f7c005400f850e28ba006c019001e00340778a20801b0064062892f001e27bc1fc896501b20164225837d06d60afc13d81fb014607ac05280eb023e039c00685a30c72002c12e83dd140e11c4144841909362672007c019018a24bc13d80a3014a019407780eb009e005c4fb89a1141e0ab4007810b080233d414280e3997209aa00bc37d06e60dac1bc84a501c2005c3378aa70bde10642be80e31331005e4f589950832038c1fd801681c30a3414989ea80cb0064062892f12c209ec07780ed01d6259c4ae8957002a0fe405180a5001609744b1841900a218e42d180d119da05dc03f895480b300641be837305a2031405180a5009f0974005403384ba0b4200cc1fb03e6029400c803302820152019c01901b209ec02c868103d607ec08f89110b820df41b9836b06f20b344b18999141e042c07184a50b4e17b433789eb143224bc25886ec803307ac0fd8681023e016413d80d90d0600643a28033009e042c07080e30b4e17b4032866f12690196032867f125d03864bd812f1365013e4c6812f12dd00ce1be837319b212bc67b8d5905a5006602c827b0d0601940f981fb027e24440f58681023e03641be837301c21b6c085803b0066265c4c6896f0df6006467b82d7009e162c2d987b9131a19744d040e181c224be05180a504b6002a070c05912220df4051836b014a0afc070800a8d07244405180a512c60974005805903e607ec09f827b12b2254c02f812f0d05244613c805901b2106c2e08d2d00220a34487c28513ed170606c84030b8212bc2234685814a0152340c37d01460dcc05280c3001609741698059014a028c669837d06d60afc061800b01c209ec340896112b20a14211801f014a015409581a88d03029405180c300160974669837d06e60194340805505a2124434e84a501e627da340c065055a1a42070c25d03d607cc4b189eb055a1b0405380b1130a1cac04d824680b30384503896504f61a044bb80590d091a060fd81f3014a0154166814081c3259413d806101c116d6144801081c326bc05180a50d0a0154095868119a627bc211801f01c216cc07985f714420a242da468192ca09ec0fd80a303d6029408f80e7021619fc340800a8d0b26bc13d81fb014607cc052813f12ee04bc3428683001523b620184af19e51ee62578d588dfb07ac0f982468dcb1b940a887a7029a1fd20a8c14902a21ec2372c7a10f86055c3dc46e3880611c41f084468dbb3214070465980761e82306c13d131917ae1f4847488370df41b982d085e7007c315427b84f6272c06c81fb014607ac05282f30016030c06283df07da047c4d4841b19f6271c4ad837d06d6270415f8293154e126c23842f3938e09ec4e5895b01b20df40fd81eb06d6096c1ee83eb13820afc15686c105e6126c238846d13a6047c29889d101e2142c4de42f38cde17ac30682ad0526018c05982f284f718ec06c840304f518ee05180a51a7517061be8373084a10a416843f7850a0042162c3e108e909ee22384b513a5098e2d185c081b307ac0fd812506fa028c1b580a504c609ec06180cb19a618ec00582c501b21964087890f07ee24da32cc36b06fa0b140fd81f312d6292c0758141136e04c401d86fc81b307ac0fd812504f6029405180c300160f7406c81f30d5231f405886e284f7098c0f581fb024a028c0f980a50cb224c447686e50dba0504062800b04b609ec476892f12d51b7647686e5014a1b744888933149604cc02a897e92671b74372837d01460dcc05282af144e0b44098825d15de26ba488c6dd014602944b5896d02622564062800b04b609ea476c91111da25aa488c10b021e26923a2c745026604bc4dc474586fa0dcc1b5837912e204c44c0465983d607ec092837d06d6273c32c895a84c707ac0fd812506fa0dac13189cf12b618ec32cc2c3131e044437282af138d18ee4ad89cf03d607ec092837d01460dac05280c319a6002c16289c105621b9c01a869084c707ac0fd812506fa028c0f9836b014a24441318745027e18ec0618cd300160b1412e893312b2254c4b0896300321964144893781e6259a499c10f126e1b7231dc1f303d607ec09289110e8a04fc131837d01460dac0528933021e18ec36e800b04b60b1449bc6e5056224d64d6812f12e924ce4ac895312ae04bc08686dc8c77098c08781eb03f6049413183df06fa0dac16186e50c7609ea3a2c26303d607ec092837d06d60b0c05180a50e8a043c4994745814602943a28957021a24ce372827b04b6002c1ef82768e8b0b344b18965014602940618cd30016258413d82850e891b9605180a50dca1b9c005427b84f60abc155896084f7259415889ee84c7028c052827b0016098c4fd83df0c7524c61be836b058518ee1be836b058609da131c1eb03f6049406189a512d6042c1be836b04c60b1431d86e484f707ac0fd8125122225ac1be836b04b60b144fd827b134a042c373863b855a289213dc27b01e628f213dc9b704ba284c00f842304b6) (ReplayFast.packedGroup 6 0x118610b856508c1110e22184b68483070c120499d845a118a4b6c55b030121d628d80fb10e9117e59884d508bd02b611680ac86470ea4191496b844a26720f0c1d103c105ce0b9896c86530eac19441938732064a336c3a70cd916ee11385ba8cbb086464740a3814625aa15dc405057501f61dc865c804301f4010465d8cba02f435c43a587460e943cf49cb86e20dec16b42a3886e0fca081c3f302060a8a4e3c21b084127060f781e503190bee06182fa937b084c68549b995ce029c542441d8262107217dc0c70241008617d8020925f024449749b7821a042c54347b98f721e1a320c40b1a6611d220ec41d0c8126ce2748b148bd70f6c2f5416f87be0fb423a402182de0082162c3d7058921f643e8bbe828f08640a349af8fde133c3fb49ad80761e4a418c52102da2caa0a4c14910610dce1b981d70a3901be0b7807d00dd20c6418884102961e3a416c3e3029f0f5c26b4149829220b40a78786829305240aa8788935329a40888b1e934b0a0c16847b98a5e1e7225fc87706a6222208bc18f097e045c3dc49a187420c7a4cec3a9010a02b2120c2210482118a4ccc3ef07ba137224ac4950ce9265e652852c929708cc5764901887e0042209c41309b123d647a894b120123d626888f4932b001402a44c3992a130c1bf498f888e03da4c6c0af113d1216104838f090925fe4bf8c90930b00441328bf89303120c43541e1811a0782435c0b9015e21aa1fcc0af109105ee04283f882f305e40bd80a892ff082c09a497b83b216ba2bcc0fb040e15e24bbc3d7081e03a24baccb30896258a035c21d00d525c610e81fe92df035407b494b89a6252a47ac4cf11e925b617e84c892d7148c0b981fe92cf0014020413582d204d24b2c0c3018a03da4b1c3d7093125860b881b6826b146c27381348b2b12fc27941e380f2134c0c3417b82fa05ec0f1811282f3081c0bc459190f2091a275c14103a207dc2c541e182e2162a0bcc5910b2a176c2dc817882872dbc0a18b6a82f307840bc811287f3089c2758d1907f1257623c826e92b73264652846292b310240914957872a01e4694495589c20cea4a9c3d709b1253e1ca8ad51a2d24f620284d8923708c41244919927a246448d493d89ce13a44a7493b84620de22fcc4e70bf1129e004803e819b114c06644958b02129a249c493092a0fca1f0c3e108dd24e625f8ca909ad0ffe1ff831e822f062c209818e819b083c08b8d2701990d66183835f056503a607480f6856f0e4c01b82b684470d642964135844631fc2e781350bb524c61198930926f08cc2af8aec8a8f1594125413b88f608ac09d857c86b30d642a34935886613ca191c4e905ea0d240428322926708a4115889e9263157c29c42b785ca054c115847b056d14ee111853a886310c424c42a388b60a8c1f9491989ca2462497c16d03651a5e34b811e81af086406b840503192446038818a921f109c27945998b32353a255c2eb087e12aa33bc6770b5923b6115846291d710b433c84f28577035c15d4163880200540b148db89ce150a102c2050a5514ee2738d52826b04d42a14539891a14e2230c4610a7521f61588ba890b311946884539876e14e209ac1e1026a068a3e5c0cb03151ee626b818e8be7104c26b444d83ee07a40c642a38546113227bc3db07ae13da019c25f0065130e26183f2895b114417284ad031311442f941278312049a243c48709120fca3a2c0ff02411636115858c82c70bac0b1401d88460072084c207021115f61158d3082a3053c0a840e181c215f239bc23710f9147610c8c82897b147425e429d84ae0a722d6c3ab0b590fe611383f88dbb0ebc6ae437d875e0df2341c3971a7d17061dc85c08d03085c42c4637873233a2315cbcd09fa14142818bca8c1b085c3e545ad845a15122c5c0e515990fe61d385ac866310cc198828286fb0e5c1e243798aca330a178c23505e10dce0fb81e711b50096012800a8577086454c818c84ff081438c41a983e207942328124814b347416b406b88d614ea00ec01d057601aa028c40b1aa1005e1fc82950c55003e006863b01b2029413981a9002e028c1b9836b06fa003c12e827f001603dc0ec83c706f1003e67e80d9014a00fc08382a703521b7400b800f0d0601444d089f708021a021beccfd01b2029401f846906f90de62e0858a802f03641bc825d04fe005c31d800d01c61b74223841a8be30a4c008441b813e03da1bec6dd088d0de61bc80d9001a09cc00880e181c2281c14489ee86f3106c06c800d04e615f400841a9814a047401f4051814a0104153803f020e0df4051837306d60de40d4800b0e8a0fe4340899901ce106402884a50c6e1a7439b8d1d0be21834168474586fa0dcc4f589ef132a106425283fb08821a7431b87450be234744d6813d05a106a60628b371a3a04ac3dc83fb0d0227ac0d489ac8f730df41b9836b06f226644c681a9803e06a2340c0150d011a0e4c789c1002a1a0a20dc0d911da106a3a2c9ef00be25d239bc0e700be25ba37dc015080233d236ec0a5007e1a5e23280408d0703640528041007e0a9c083811d131e1004340c26b197233d20d4c423035115f62be8a208cdf024405045ef8bde197605880b30e6d17be35c80bd0d95170605d804e8b171a5c05786c68afb243c50740178146029400b427f8146029457742638dba)) (q (ReplayFast.packedGroup 6 0x139c0004801871e134c64946e7821602a2365cca510f51a660e38b388d1b139465185ac8ca31a6405786ca8c5b18b41df45d799fa00322dfc0d91929128605786ce877b0ef43ab84570ddd0ef622884530dcd0196032801082bf27645bf4087842a260a032c06504ba057c0438287052a0a4460b415f80ca097412d83bd050e0a4407980f50ca22324200801502be01740688c1d02ee26620afc0650bae0ef4143829101e6194412e8b7d04b603bc5a983e507ba16942e18447100227cc24d84b518363064098810d02bd0ef612e825b0b7e2f742eb806501ea2dcc50683bd00ce2f9434686990942196c34e4a0d84b609745b98bdd07ba019c3468d15049d16fe12e825b1002096c032828b13ee12d45f884b317e6126c5ba85d701e603bc3288b4f021a16fa2ebc065141a0a2c2eb808704b6097407a88c9047e2dd2506c25b0bae0974032808716e603d411f8ba68baf0194143829104ba175c11f8b7c8baf01941488295050e097460b80f517650a1605c80b10cf9021e12e825b010e2f8414b8bdc810f0a3c1458bee80cb097412d8065141e03bc50a808716a20a14400849b141e12cc25a8a0d0bae2ff250cc399075a0f1250bc0f5049d0a16032825b13ee283a043c25b00ca283c1f283dd088e01941428087187a096c507825d096a2002043c06504b6283c077828516ae007c07a8a1901e6194450a83e507de285c2d085e5010e0ff46878c3f032a310c4fb848d09e528665d582851775285e08686fa93d71cac132872e80cb097412d8bdf00ca2d540778a1680cb097412d8bdf00ca2ed407a8a1680cb289c12e8a1916fe06f412e8b2f01b603dc03280671829019612e825b17be100400a8c2d093612cc25a8c27184a04c4086806513d5289e12e825b17be0f941ee8c150526111c6114a25938231f250cc25d04b62f7c0798a1798460a4c60a4a1597060a145bb465184ba096c32880e6942708546b54a1182162a42507ca0f17da0a2461d4a0f851a0a145fd4a0d987e0a145ff45f98bf21622505c397023500ce1d7803293fb0ebc1bf49f787ca0f7422349f384ba096c5ee8295182e0d0c40083dd1a2927be10c8d34925f072c49743d3872a0f4c0b049d1899e27424f6c3c3078232524f3c521076232524eccb97063a2be24e9c8850162248a296c20f08a60e1c29649b5881614c468f4059855a01624c4c24f048e085c2b549638896258c23649358732274a181c4330605243e4f4850f149124261b8836913f513be2778a4891af0dec52c41a78a46148421a81a709e5234652484fd14a51a8635084510d2117de50885f393f20a14511427584ea279428489dc85471494291825d054516ce29185210b6517662918521126916ce219832b09e116c619784f084db108c00f85230a4213c413684f284eb143c2858a36829f07b40fa851f0a42091c2b6413f8a461484487407b8a4607d429081f901d603c4008807b027e06cc13a8935029d105620a89f50526287a281c9dd051e27620a7c08f03f207d40d985030512275c291851f0a42142c279814f13f9140e0fc81f50366148c28f852113b2142c279814f142909d603d801101e209d44f785b10a0614144ec45038512140a2d8ca170512280a20ac295052e27c213ac07b002203c42d882930a06105413a45b1945614144ed4503940614144eb44fb8b8221ac3cc80b10fe513be4f4850514a904fe04c813e838b140c0e2413f81e204fc0d8807b038a04fc07881b10a0601ea09fc0f1002204fc03d441388260a3414989ec8827282414489f0838b27cc4ee413f813204fc147828d143d04fe50589d880f7004407880eb01e614844ef89b5139a04fc508801f0846071427781950336291c209842d1482021c2d985f700f613d2209c5230a4227dc20984fa89df277c291851f0a4213bc2d88ca7148e14042f98a428b6327344da81fd03ea0504520813111a113be4da8a1103fa07d40fc81b50b6213bc21681411482273409889df03da07d4123823f11ae0d3404c8a308b63148c29089f709e2104e4fc832f050e28c20e2c0f301d626d409f8a1101e2277c0fa81f9036626242c781990b6217644e689df0a4607b40fa851f048e08fc0e2890902ee13442098a42827f03cc4e680eb136a03c450689e7136a277c4c4819903f207d40d981fd027e0b340a088d0827f26d44ef8989033207e40fa81b303fa04fa506c0f301d626d407889df03fa07d40fc81b1148e06d40cd8a0d141e04fe09f88d1939a277c0f681f511a1283e50680f301d626d407889df0362291c0cd81f903ea06d44e681fd03da0b340a088d1848e08fc4684a0d81e6273407589b513cf04c44f38a409417143c50648d5847e2352503c9b1003e28224fdc3c709f127de29285230186096c20a83f293cf04bc166897c8a07143c28189e693df27bc4f38c8709fa27924f7c50b13dd27ce2828a3893df321c2828a5093a7085c4e949eb821a33d2496c10d14bd202e496882908ae202a496c45508a62032400c80118422fac1488c2c8b7f007c09880870b7e057a400c801180a0a14622480184f20a2c40048c997660a1c5d4480197f20a1c61047fb82fe2fd20c1c18315b50ba64648457127d0b8e171880105b6202a171c2e905c624b2176c2e705da1fea4e9c5670a6d27461ca83bf197a0cca126c2170ace09324e7c21501f9) (q (ReplayFast.packedGroup 6 0x275c03d81fd06f607b41b484b113b6278409082bd021a0aac45d42f38a4a148421888df13c604cc20b80c112e632244af4059937e07b40fa83690a3e14844ed84a500b2257c209849105e5104e4f189cb082e3222200c50f03690a5607681b507de0a542658274852b031420089dd0a06279414a82a30822275a200c50f146e105400480c50a4a148c20883f3086a07121f7c0ed00f606d41f2c43901ed0bce1238cef0ae10a265198b2d143d09ce4ee817f146d09b61368273115a1144457427388ae114c477426d91e222c422a8902836b06d400e80ed03ea07b41238909003a03b40fa81ed048e0f941bd84b306e20b4428f801d0a4215bc135c3570c89092625a846e836b03b40da824900f607e40f6818b139a277c0fa8247047e1f24057884a849301ec4d189df139a07b40fa8247047e02740088a3104d609b40868a3f04e60922136c9cd047e09ac1368033049309244fc426d8f4e016c690897c84d7273403d89a303fa07b44b4811f021601843d341b580f6268c4ef817d130e06d44fc8011013a28c4124c291144506d603d89a302fe321c52141a783a611da09fc4130bed03b600e80f501da04fc03d841a827f0dc41b481d913f500ce03d81fd03da047c1398032803b00740da8a48803b04fc50d801d051a28b200ec01d0492069c4dd807b134e0fec09f8a1b04da10b452782f313a9092652a8011027e286c21c828904d6281209fc249027e0a84524413f849204fc52a843904d7321c4684249802228140da8a49052628b20dac0f5003904fe00e813f01ea292209fc5b31476004414b8a2c803b0074124813f01de148c0fa852103f206d40d984270b6104fe12485230a3e04fc20284d6827f04fc52a89e90a02294a124c9e9049201ec4d3851f02ee05fc23b8a528493292400e84ef121a286c20c807b134e0fec4ea851f0492321c5028015051203442d385a30bda18e41358441083e0a9c24d80511499092652489e90a16294a00ec01d137603bc4878a3a803b28ec4f482491316100450d83ef003910060fa81f901b606cc2ec80db00f60dc41bb833b0c8a03da124ca3b13d209240d88422849327a44ea8a3b01b607b40fa824903fa286c2388401149e050409883ef11a911c651d89e90847141c52a4401885a09b41f7c28b14590fae1eb84f0804b0024012812487cb147c290856c81c7002407143dd87ba0f9454182ab14f90f9615782b117d90f7661e8a91055a2ff21dec6150c090bb6267838d0cd90b4e17382858c5a15f2009c22f0025097e1d1857c84b7096c559425d98f22d840988ba084b72d3409b8b9e838f156c2a94013838e004a09ec22b10e900260048a0c80fb04440858b8680cb11542c6403383fa28ba004c03305da1944004839700fa282c2588cc6801301f4176865100ca15a4004813d18ee015412e413d827a01941f583dd08ea01f417686510ad2093c07a84ba827b01f4176865100ca15a42db406580fa123414282ed0ca201941f283ef04b61d0c35c83570e6613c4397813d1a8e139439f89ff14060ebc1cc8c9484bb097412f8d0882c72f1c11f8b8e827b27ac393411b84261a62070c99710f501f608d813d00ca01f4070852113da18d40b18a0b07620fbc00883bd04661ffc29e82d3042a10043bf86ef0eae1d94251871088030bac16e8690877b0ef416e86c101621caa1dec73b01621b3a070c3e507ba097412d844701c200420b1c3eb07ba113c2368397001e279a03ec13d02c6194465a807c82c704f40b185750a9a153c66484a70a4212820b1c4830bdd046e09e8401084611c408d85ef07ca0f7412e825b0762058c223801107960e5c1de8c1917e20a2462341638732058c0f58cc089fb16fc27e8c710a022f4a27ec4fd0a162f6a2dfcbd918f61414637411b88e2108c200813d00ca153408d83c30bdd046e2908c9501b2046c1de85590bdd11c620083eb07ba11bc21185ef0c6a04f2211c40107d60f742df8471084611bc10b853700e62662238c40108460fac1ee89f308e1108e09e85bf0466330c2eb86510b7e10044ec842318a5175e2df84010b6e331c1f583dd08de0e5c1de8c528b7f04f42b08a0c89430fac1ee846f073a0ef42df442381661aa422986d4877b0ef43bf86f308aa1d6a200c13d080217bc1198cc8880304f4032852107ca0f7412e825b088e00440708a3885a70d5c1638d3c84c7085448f41638732279a09ec13d09421a7209ec5d707ca0fac24c812b07ba097412f85f3141a0ebc1cb8a0b05a6113c09e800f192a147c237810704c6019c03d825d04b627144c889c302c626aa131c07b04ba096c4d88a0713e228240738423002a100413145f38bae019423c834307ca0f7412e825b0d4a19f443d83ab0ce632ec1768651075e0e5c1ab86950d26111c34784e505ea038421f831f0be632522ebc3e507d61264032825d04be283c50a83af05a604f44fb85d700221a843ab869d05be289c4f6809f029d1a861f583dd08da28f434886a105ba10fc6234a3d8bae0bac20d807b147327b45134a2f80f6048250ac011141e194450a89f70ad6289e12e825b17f230841448c4c942b0b9c16d8756941f283c1d78a0c941f147c2eb8c95073228361768650894f0fac1ee825f04b6129c15f82c113e70e6c23742ed81660bb24ecc0b30d9d0bb605d867c85c70b8c17082ec9193) (ReplayFast.packedGroup 6 0xe34681827e85f715841e642cf871a0b3a179c4cf071a0c1a177c3070c2a199430742cf84a6096412b8519099e17141b042bd899624d215dc25704b21772094c23502510a8e1cc842080fb26dc03e42238c8e192463f8661044501661d78d62800f001c02c4103800e040a012c007004900260038008827f001c09f4101800e0402076c00701d901ee003807a8067001c019400b800e002a12ec007089610b416784c2818f1fb4062c0b10f25030e1d585f8800f031c0ec80c7000e030c17783e707be03144c7425b8c12267206ac0d50e8909261cd842084870f5c13b41c780e202a203ec07d14cd06d603c8800815b0eac0564179841a05e20c9c2170325002608080088343100c4bb419d88060aea0ccc0bb10d50636117837880b30ed410b82330ab601640e3417182e2023456640c7857a031c35a417b86ae0f320b7c51f12e104de1198d12826705a40bd410b812e027c19d40c985ba0042063c0b1017219ea05bc3b11009012609b81331691001e00381d30091020e04180b7036a2bca05bc1a1033a2d1a041cb71033a2bea024c0c3018e079400380c9031a0f7c1f884d7000e042c1f383df0b5e111a003c0c7045e08c404186f904661c843708049000e149c12483e707be03141f880c309b205bc121898f02de15a438e80b70d1105be10780c501862e8c5b1816f02621b2c2944083800e149c12480c7046208bc11983e707be0fc427984d90106066437b81bf09ce2f5c1218c7a8333020c1ef83f1000e149c0cc84d90492031c1f88233045e0f9c27980c509ce31ec12e824309662592041c083018e08c411986f50e0e052c35141998106001c2938249018e08c4117823307da0f9c1ef83f1093213cc26c81990dea1c1c0a6878083330fb41ef852708de066436d870308a623220ccc0c509ce0972041c0070a4e0924063822f04660f9c1ef83f109e613645d080c51696066c0ec8b6e8093001c2938249018e08c411782330d4e1aac02486b10dae0f9c1ef83f109e613642738ba08093052c33d4007800e0a8c3684007818e08c41178233018a030c00380830e2e1bd4390870703b20154351804902962a945548aad03322a840be8095153d020e17980c70462001c02a8249045e0f7c1f880830dc21a240a5804909ba2ac2041c3f1018e08cc11783e709e60eac1798231000e015428d821f047a031417d86870cfe139c0df81690af219c42e8853b0a9206940d184790106107412d42fb87e2031c119822f07ce13cc1798231000e0154124804905f60c0c0a9814b12f61bb2181c4e715650bee1ef83f10de21364273814b17410bce06382310e0a0a8e1f383df018a030c0ec85af131d092612486df09a61ba2124c2a3018e132c49a8231045e08cc17d830307460bcc10384d30dfe092438d43038e2e134c3b542fb8ef21b1c38e87010e1a081c1d5824981f616ea063c01d018d042e0e98964818f042c10b80c703a6091a063c10b018e032410b81ff06d6003c227842107be0fc426e410b83b20f9c1ef82470216259422382130dbe1bc44b280c5018e0324127865b0abe12cc3758c990dea050432f83a30db631fc1158d4b0a8a2374370410b848e042c109896506060fc44b2893d0cb60922179c0bb0d0d09260618007007e092417980bb05f50c0e1f383df088d09261248111021e2c82124ca61021a29ba0b7cba3021a2d12085c00f1936084c0b7820103b2001c127803f0d3e05843348583072a19fc34383ed07be0fc40618965049224f408582f30605042e5928b6b021629da181cb9b168205f4373416f800e00fc0b7830307da0f7c1af8249142d0d7e0ec896482df05bc003803f07da0f7c1b8846f06be12c4241435f80ce03140308a63018e0504544813101761c020b7c007007e05bc1af837180c2019c543416f87da0f7c237816f0ad2077a1afc007007e0c0e5368063170d0bee38684d10ee90bce34f84d10d0d0bbe10a80c70186001c34b82fa857b02c4057868a85470af41518712857b13442698766855307940d942a3899e1c2214ac82709ce1f8a144c80b0f561ec422887b284eb0d444e84273810a06fc27482251915090615a835f0611080e101824084a310142e641fd87160aa430041f9846231f202cc0590a7907b61d88561046614f20e2c559043614da0cec19d03322d320dacafb03362bc202cc42d1982112c02c4103889610bc01940098012040a09fc00909250406004848681db002469b407b8012116a02fc009020101660048250806700241f9400b8012002a00ec0ed036a007403d83e4803b004400e80ed036a016421c805f027e00cc0f681f5048e13e446b8d2104e234b434140d185ea03061c6845e80bf0304326832b0872031415180d1081a017c00840d1896e053a060c1f90c9a0cac0fa8437065a06dc6628491029d017e02f850513ae0a4c4ed405f94060a4c5154059836a03b429283ef018a01640e282750606030202cc29507de03140da80ed00b227d406082a301a2182c31c89c90c7e28d41668a1f12f2129402f82ef04ea0aac2058a3281a301ec4cf801507f632fc2d180d104e6102c14440c18a460dc429083770c66071202cc1b501da01ec02c850f132501661f78295036a03b400e85250a4210044eb89bf00b2030424d849f0862278a060c9bf13ae0bcc0fe89e3082603044af41fd937e))))) (q (q (q (ReplayFast.packedGroup 6 0x81436c825904ae07743388d4b0d66073c11782170496342c2b286ad04be1b32102c15d017a02cc35b823304aa0e8436282050da6156c4b68aed0d861acc12986ae840b057405980bd0d6e09541dd823318fa081212ac25502ba02cc1c4825904ae177c334827d05331b4c108837084fb057405980bd196a1ada12ac15d016602f435b8519196a1b4a0aec15d057605743b0838f04aa057413e877b0a36096412b822f0d921c7c1d584e70bbe19da12ac15d05320e3c0ae827d0ef6134c03c82550d9109f60ae827d0eee1d841598735042e08cc2ad824b03aa073c38782530e3d0ace0ae82b284a70e3c104816909a606fc03c861904a509f60ae827d05771cd4159c0b10d9109f60ae823304fa0a6663e870e84fb0e540ae8c9909a2199430a876104a7094c12c807906190956129825904fa096412b851b07e508860f0800a840b1abc361838d07d905761bc82bb02ba1d241a9815d05760f4c17787730b521dc41bc838f059e0814129825904ae077c49887530ede11441598605129618543858079061105761e982ef05320bcc0ae83a904420214391822f01020de41c782cf039e0b1c43981e70f0a0b740db422186f20e3c1e9825304b2095419082210c3a14643098785057a0c1a0aec3a906f20e3c1e9825304b209542d481ed09c20c7c0ae861d0a32184c18487ff00f21c52179c34906f10a6635e8379068e0bbc10283d30db216a436982f30c2e24c42ff82990d990bbe00882ef06f20e3c1a3835e86070d0c1e642ef86f20e3c15d87490a360b3c1e9825304b2095c1a983030ee20e6449a84cb060e1844300839f07950b3e1e983790576159c16783f10e910b3e10282cf06f20e3c1ff42cf87a615842b3837905761dcc3a7878507ce0d1c30783ef053108161e98379057608141c682cf05de159c1ef877085df08141c08cc6859f0f4c1028381087a0de41c6838b0f0a0ef43ae420587a60de415d82cf0ace158410287730e9e1e141a382ee840b0f4c2b383790576081420087490ee20d4c1b086c488030de41ffc34906bd0b3e15d83cd06860b3c3a483ff06be1d3a1ffc2bb059e1d241e6834307a616a40f6874d09c214640ae83a90d790b3e663837905760e6416783f186061dc2167c3cd06860d7c16742dd8a3213840ae42cf872e0fc41cc83cd06860f4c167875d0eb207b428c84e102ba0ea435f42cf872e0fc41cc83cd06860b741bc83ff0f0a0b3c36c43ff87a607b449884e10efa146436683a902b90fc61e982bb0ee61d4c16e89310edd0f4e10286b7040a0fc43a0822d07a50fc610283f10c6a1cf21f8c2050d6e0de415d82050e621c941a382cf87520b3a1f7c6610bf50de610283790e590ed62ac84de82bb096412a815c86f30ed43b685a903da13841bc87690a321d1c15d875f04b209541a686c3075205721dac2bb0ebe1d1c1da86c287bf1d3436983b5845a0ed21e9c2bb0e620ed439243bd8ace077a1afc51b04b2095412b83a709ca297215dc35705750ad615a83bd06110a66129825505310bce129825905e50aee68d820505760f7c1e987250e521d0416e863706bd0f4e1d68d1b05760f7c17d875d07a60ddc3c243d387a61d3a1efc3df079a0f9e2b485610f050f7e102873919e21d0215dc2bb07be1ff459d877d079a15a43b183ff05dd0f7e1d682050e4a1ce41fd873d0e5a0c0e1a982ee85770eb468d8303040a0aec392872919de0b741cc835f86be1cf21bbc3990ace0f2215dcd1b05762cec35f801107a61b4a15dc51b07560aec338859d045a0eac1d68cef06ca151443d84e108f20cec45f864286070e041e482050606159c1c9872886070e541c98758840b0f7c102422184b209541bb420586060f9c00882050eba1d5411083b50ea60eb41ab83fb07dd0c0e1f38011040a0c0c1cc83df0eba08841da8c630ea50f7e1ef83e701621b621efc3df1a360d0c05883f087bf0d5c68d430389360f9c0088205047a15b41ef830303be1d621efc49b047a0f9c2b681df07bd0fbe1f7875887cf08141f384010c6a1d62200c3e7040a00441f7c75106070d4c18143e787ce0d0c68d43e7880218d420643df8ea208161f384130ec608141ef83ff0c6e0fba209c20507be33c21dac34d07690fee1cc841287db094c12c8b3109aa340a102c3ed07f6105436183e70ec60f7c3a3834d0ebe0eac66e8c630ed20e04102441586a600421ffc3530e950fee1f383fb07fe02c436143ff86060f7c1ff44138ac60f221ffccdd08190fb61ef83e70f061db41ff8cdd07d90ffe1a9874e87bf0f7c1f383ff0f060d0c3b683030aee1e121ffc3ff08260e642d5441386861004206c0b10da5100605883030d85057615d815c87ff0f9c1fdc0b10d990fb6181878487bf0d5c1a183e707be1dbc1f683030aee1dc21f6c34307d90fce1d5860087e30f7c36243ef8ec60c0c3be43ed87be1d7a1f3c0b1054e0f9c369839919de0d0c1ab86350d8a0f7c36c4299887e0a621afc25304ae0d7a1e9c45104a6095c16e83d287cf094c12b86bd0d7e0b741af43e5873215b21efc221076b096412a84e508c60e9c1ff437b82da072c39b4379872a0e3c3b443778576187419043718e321b0a102c51904b2095c30085dd0cbe19c410284ff0b590bbe1298259099e0e3417743618e621d7c2b082cf07561dca1afc45107a50c0e1298259099e) (ReplayFast.packedGroup 6 0x184c120430f88a62522177c4d51662340418742e1988e2fbc1588a84858f055440742bd9622310c18a8c1e850b2efc0868b6484ab07446464209837e34aa0aec16902b903461a280d082bb06fc104406587120192039c4e507a501962e080b304a601940ae8937083e14b4332861503f2107403982ef06960fcc0cf415d816601940fc841d00e602ec3cf88ed0ce21984307819e80cb0a140ea821301660fbc340806502ba15942308073058e011418884f501761e7c3c984e504a901960598065033f02ec3ca40658166107c0ea868105c20d4403282bd05ea07e420e80fb029a067c0ca80bb0f3e1394115857d08f60b4c3398675197616f41ef89a0833f053407d80bb0f3e1e341cf820d09ca151423d813d0ce619d465d85bd033e192a032c1f900c90b8605d83a4850b02cc129c0bb0f0d086e1dc88c682bb086c0ea815c838f00dc01a883482bb159448d411996120c7460a4085810a26ca039c2bd00cb170420e815d00ca02cc49b81d5070a084c20e808300e60fbc1298519045602ec10887870f7203ec01d81190cd1019605980648233160c0e3811880cb0754041841f00ca1a041f78c510176199c3c385b9082d019620f82e101760e943c380650f3d0466297820f08ae0462129c0bb0f3d057605985c1083a057405d879282bb0a1423083ef126e02ec10883a50f3e1e5438c822b04a6197c3c68c7f012205742a242859a5e107c1c4801106aa0b9c05d83a5050a1e7a20fc0bb0f350fbe05d879c85df03ec0a682ef0a59046632f86670bb616e40b387cb02310bde229820f07dd01a6416806882d7133417b84e302d612f21c3c3870a5a0b9c311441d816602ec3c443ed87c6254a0bac4c702e90b9627282e4833f067c09c42b389d21fa2130c2b304c10236046896085530bd430f8322853b06fc1f6835e80070a7400140738aca01ca102c1e70551061e2738205030d106606d892e86bf0d7c5b84417841a22f2209cb190ce9103e0b38324841306d42c281e282030c8c2cf896a80130024080844283c708240f1440d837e25fa200c3a709ca192c30d871887ff0e642b383ca87e7029c0d2c2f503490fc633c826087df11ec07043ed89ce06fc1f6816916850fb610485ba87cf0874233840508410f7e6a08138825311e4094415182a21b921eac0d312210f4e2748860877b20f422b88a0826300ec3c3412f88ae2542024c12f00922abc0988aaa8777114422a883e86172b4c68a42f1806e19620aac03700761ed2097cb8916b604bc564415182a20552081c6790205049e10c8126857703fc178426987660c2a133c26904ce0aea1dcc8cd08a2233a0aac15511b20564451415582a6052c45c415182b605440aa88a682072b4c081433788520cda1cfc227073d03a641684b501d10ea63158c5c873f08ac3db438b905a13f21c0c44b084a12bc24c418382fe060a1bcc5050a16315a1b8c4d3111d0db6201895880370f6c65440178036005a1b0c3d716690496092840f023d0d4e222896e868313b40dc431f80fe0282017c02f007a002a185c36d068109fe069859684bf349447484cf11c9008e1b2802283ef1e543c7827f0f39049e0fb8126805f00bc00541a5899e0c2a017c05f005d04b617c84c8810702cc1dc84fb03b20ee427d80830466327a041c3b909f6085442183b909f6076405d83b909f60c7c3ce80830f1631f424181ef03e21972041c79f06a61e6c3c4825f0ce6174c23d822b074a08244e7878d09ce16ec0b481bf034a068c04080db025a020c1afc8eb16d90c7e3cf83b909f6085418f4353842a284c3cf831f12f61e7218fc0fd0f1a352c33886610c1e1e52186c35b01810c260c283210ace0c2213ec045151d06160a28309061a234c0a2818504fa02bc44a815910710c3605c831e85cb24ac273890685bb08d4426427d864208544218309030a0c840a288d3015e09f2167c55d091a331c25c8645079d09f64238153112906160c28145015e225a0c2c321030a08c40a2827d18fa0c340578333107221444448669006a160c24242b387b6178a13ec32117aa06161848321030a0e5c594818506420c2413e8145015e0b7464082b2830b0c2419082e50ad206140a282cf042a0b1c27a80af04ae2e92167c145015e0b3a0c2c2e50612061419042e586420c240a2837106be0d4c172836086e3339423c821106c22d7c1af4361815e220a1afc0af11290d4e1088353015e211c318888286a702bc44c434786fe131c13043298ada077a190c32101720512190c145063f02bc434430d89a2133c4794309828a0af4057889285e71894177cd270c4d0af605d814485770aec15e42dd8c1e222212bc25711310b3e4238883007220e205ec03f0531000e05e8002857b02f41ea42bb817a15ea159c847112a226443b815308f612aa14cc6831a5a333a13ec56103bd096611b855d0a71095e273885c84ab00ec54e4205996216b20a2c1450fe202c43cb4145840a2ccc0a241dd89aa0e346a64145840a2cec410881f028a1f4404487e10f2e345c0ee8670828b1e5c1028c990cbe31fc2cd894f10f61f8423c822f01fa073c0f381e90cb60ca440e804710fe05143df4205840a206a129c719194a352a102c0b30f2d0776330860f102105762708012817b08140ae80b30712096412b86d90a360e8c2ef86690532057405980bd0d6e)) (q (ReplayFast.packedGroup 6 0x25ec02742ad806e0ab4169435187b60faa183c3ed1abd0bd626884d312990b1e1cb829f13f90ab601a803b06a10aa60838035058d09ce21485e884d30f3c663426786260c5458b418187320f9a0b5cbaf177e0ab453b41619a5a09c4643824882030d9c56c40778046318a001c00300ee08f44e9407784d2248c03b804b128a22141ab83ad05f6318c4a383651932253c11683ab0cbe244c63f809112aa151203bc269124601dc4898873128a22144a0868d128e0dfc24140779282221413985d50c420c8c49f4003910a02bc00140758f3633e42418075028a33e400183550ac2159c415868d105101d61aa8cf900060eb40258357105201d41e485611056253c64c87e50cbe08bc0e780910cde31fc1cf85ac80eb0d5467c804b10520d5c00180750ac23264415865f129e31fc3f285ad01220e7203ac48319f101362b0818080970eb41ab83768007226c3fa8003009619c43308355126a0584414404b874620ac0748d1701121f92001c7f5074620ac0748003009616b427084e70fca004e048801280970d5400183ad099619c4330835706ee0ccc414400389960e8c4158355028a000c2b3899d074a20a2001c3a31056051427284cb045a0eac074811b0fca2c6c40a810100fa187465d86210c2619cc0b5854906920bd4074811b0fca0e8c41583ab0a361a6c5768231071e1f0c64982a9060e012c026847f08fa01dc03a826700050e96338866106650e8e074889b0fea1ffc1aa41c5873207120b0c60f10290306060816112550e861e683e5078d0e7e270808d19b50e76270802285270a4c465439b815e0d2a1c4c0af069d0e1e0578344862302bc17c426f84de0c22081c29f075e193c08182d6861f348434142959336193a137c49504dd09ee1eb83e084370e5c35d41fb83f6229c22b88e083f7114c22888a4825f086c0978455061d04be097894682f70eec41a8453110d04b61de888481c70a243068351061a11541aa400d801a038c0fd81eb001e113c13d40e990aa23dc09680e911f904b605888e7062204b40bd40e98162239c0748482800f001c14a4385800e26021c1c00711e90e06003893286ff001c4904371800e1f8a1aec0070f810d6e003884886ab001c4114351800e20221a7c00711150d2e003885e868b001c4294341800e1e62193c0070fa50c4600388fe861b001c3d742f9800e20ea169c00711850aee003882484d3001c4a14253800e22720fac007113d06a60038826825b001c47f8561120a0eac2b38903075a0d5c63188f706ca183c32f8c7f0b1216b467188e2824b023403f40e9800e23fc2b385611206351c482407b803632b2024c2bb03c203b2019c79f017221c2017c0af0fed005e0cc81d91992273c241823317aa07bc0f8801701a619744e0859701d215aa016c0071319005e00b80b317aa0bbc0a98cc903e208cc10a802d00223474175843f170a03cc077812107020122016c483199208cc00b856b01662f54177815303ea07cc0f889cf03b2085466b811f024a14c422e8533005a094c27a8ba116e2142c0798b98805b015c05982ef02a601541d9802d06fe0be4019828100220b4417580f311d6338200bc4831992087c0f881ef17aa08cc0ec82150b5e0c341888341005e335c08f81a90962015c07586630766348c140807b025a243419a8a57002e019c169402f999208cc5ea821f03b216bc1868341062207d40f981ef1a3a2adc68e809d01321eec005802f00520e7404583b3064e09a21a0ccc903e2120c10a84b501e60482188c1d90b5e11da186c185000e02bc429889f12b62272177c00707f10ba613f8859192d0b26164808a85cf02c441742e585ca213c267885685cb13441b842e385c60ea43158bcf0a0e31b2171c4cb0a8218ac62f850d17a10b6e5e1806716dd09060488340802f0b6c00b80670481005e5ae8c5518922c3c5fa801717150b6e5ca8067188109d600387d304ea2092169c2d316d214345c842d38a1614245b34133837e04ca11cc4c5091613c20a0c1bf0a290416247823901ca05040828220839b15d40e642b581ca13aa159c00710250a4e174845308a2230209ac1bf026909d6598881284cb13941594253800e2462066c0fb019909065c580631a3a29ba052c3f10149073600389810fe5020e003855b10e6209a003c083000d06de10b80fc834b073443c80fc8203205408087e4833f10ac0dc417595962a8c18e8ac082c31394274890a81a3099400840318cc2164c10881610152113c0188cd6818314fc17240bb871a0692059c2d30cad01f61d3883280db01b40ba406580fa039a003c0b304a6001c059819e800f0d4405d80070b82019412082b501660e0c3c5879d00f2133c30780d105de030432f8665028a0d6c63f857f1262076413a879f0526352c288878d09c208bc04881b703ce03f215ac24101661e2c188879d00f20c32003c007002109060598790800f001c05d85c108c2019416d80b3135a1e4c03c8240800f02ec2e0821700ca0b9c15a855b000e0e6c1718045151e02cc4d642b581660e0c3cd879f056a210c3c442e7828a02cc1d0878b0f3606d417386130c5e161a188c79b070e1e7216dc0b30f150b4e059841e821f0b4c4d4810f12590b4e59f8a111725082603c8208856b0e8c169801084830e1416d8265069e090431783bf06ba0d6c15a42418c06) (q (ReplayFast.packedGroup 6 0xebc26d8b1d1a1100961ab809f01320274012802b075e014c0768221016e125c16c83b503760b4402c83751a2201bc07540b780ce018427a80c1022e2a34688839701f20ca2015c09d0132027c1ab802b0049028e06d82550472162a015c0b7092203b42bb80db0056045c1a980ff05d232bc23b81e5014600242328d110499045e27a8d2100c2019c0608a8c80570ebc326805905a234441ba806f02dd009668e89950d0a015414c802b054a009408b857702de0ba4111416f88ee093208bc3af003a054464b80eb07320d1c0b740eb88ee056c682402580aa0a9401589951a3a079408b8151023e009407583af045608dc31a819706c22692115c23b037218a40dd82d0822f0ebc2bb82cf0476045c16881a7921a069a08bc1e503de12241158d5f022e09360308067016a2a2a115c23b03ca06e4075811f044702bc0a4415b85ea056c12f416789d213940b3891c818302e4060420f9a0e0b2c1ed825c834f19340dc41158656155a066c0b1106901ae23180398fd619c2018c039106e0aa4433834f0062223c6a1806b111900c61548867069e234c1548867007220dc1a78263042a03f442d8891111a07644218cc9108a07bc1ca853b081a19c442783d5006100e615488670f2a0d3c066814b049a223c1078115034e223401c8881072e10f4448822b08f6088c12584a8834f09343ca80cd02960aa4433834f0ad2196c0e981a705ca2e8a08ac24d111e0aa4433834f08a60452126c2a910ce2cec1a740cd8552219c1a7884504620334126888e819b0aa4433834f019a0456469888c819b114c3ca81590936083c29382a910ce211411883950c4a00d433386690b72160c63e81d9022a02a442782e502fa03320e4c83103921132035c795069e16a4306856700d622442278c7711020adc42242a9847a078a14ecc1903522fc214dc635000d071626584d3099e1f240e287f6852f240403a42959a220b5a017c3ab045a02c421d802e83c7099c0f1879484cf02bc1334291818e070e05c81c2851f02bc05889ae816b097c17280b50fa90a36146828f17ea06a4620428f843a0fdc600428d98522f9c0fa8c1c851708942da8bf4850f30240fa8c5c84eb08d425f42678172219a008c29b0021099616f801084970bac0084235869a0042114c28f002108961468010843b0a2c00841a9850e00420c7c297002104b60c7812c81770d2405d415582aa06a203bc35700ed038e22780e2840f12cc18541c5838a04aa0ffc1a3138d07d6148801083e30c241908b9d0309078e05887ee83b702c43fc41c7815e21b20e1c0af10c906ce1c2800682870d141a581f50286005c17c8207009e06ca0a1c5730ade126c0a141b3868a171c1a581bf02d2078c1a7415f82be0c541898afa831f099c589831d18bd062e57a815f062e2e020bdc0ff042a08c40ff412d960e308c18b8c3281770bb405d84cf071a076c30a8c9c822705ec09640cb841e063c0c584cb019614ac6938112835f1f640e187c683530aa446341a588520b241414173855e21f2051c17301462cf40d784f483470e640954197834217d20b3c4cf09a223ea0b0c2650289050e2938354827b05ac53882ab14e504ae003812b027a0bbc27d8681005a0224041814b0a4e0e6c1aa847b0a7619d42c084ab002104f60ea81988257001c09584fb03aa26f4177413b892e0b64198805882730c3c14a86dc81f311ac10e80f88263071c0988792826b00dc01a88c0821313b440140f982c21aea06dc23505690336083845302b2050a041c017062101f6242834e802f005c003404f89ce089c28d81bf02d231fc2e781350bb6150c0d1835b01f21ea2003c34109f601f41b880830576085c241855b0352001c2d686710b92013c1ae823118fa091c19381bd02d20e3a027c34109f6020c15d807d009e120c2ad81a9000e16b433985d30756126c10b8371044a04ac23d81d9048e07bc0f880cd061a197414e8326819b11ec095849b041a03ec0a6813d06ee065c1af408389f6120c03e837109f60d04041855f03520dfc68b408389f6076427d85270ad608cc108834100fa0dc411282470166149c28c821504260c34193827508a605a40df84d10cca19ac2f085cb0212050a03ec4fb0682073c117807d0112093c123832703ce085c15d80db034a262203ec4fb045e073c1a0839f00fa01d404182bb019a079c1098327049e036e11781cf0abe32640d4865f0d1a31fc0a285ad01220c92066c4fb039e08bc1a0839f00fa01d404182bb0a320d7418680fb041a08a4125855f03520acc6a38719028a197c0488c7f0bb6103c2d64083842e151a03ec35d061a03ec1068229045e073c0a6807d064e020c15d868103520eac09e857d08f6059c33886750c2616f409c80db036602441ce81448107053407d820d045214641ca82f70c4a134406681a90cbe199405385db0c2a059c39b83a280fb053407d807d05760e9426782b280fb046c114822f01060eac2be847b02760acc3398675015632ec2de807d027210640a243a58236053424d8527072a18942b580cd0cca0dec05386150747051464982b2873f273c27d439d836a0aca1c7c1e305650dfe33886610c1e0aca1bbc22b082615221b3c56314310bd617a80e886ab013c1aa81d903310d561aa804f016616bc0cc435584a602bc02742d3815e094a027c2bb0166) (ReplayFast.packedGroup 6 0xa2402f40cf87ea11142028403080e102406380f50046021c03d85610252033c077819d00ea1f545e18c4f17162d7424e8c550482152c0d7819b18ad033e0438403080e086c0678d1106d9033e322848080f7086c2b08129019e01ec5f68c411776287406f800305ea034410c81c9124e070448a40df81ce041c37d85a70bda169431e8bbb188205fc00a8c3d143a03a406f8501099e310c22c854b089230fa074c45101a224a447c81c10432072448b407b8ac201ea06cc41503c5035605c8926819f086c2b08045019e019406640cf87ba00dc0cb813c810f008c0638405000e13ec119855b18fa0e0c0618b8a80bf2efc627850d1879008e0c38403018e008c1eb808701ea2efc2038bf10812039c2028c4f002a01742d085e5126a11140c2850d01de2d6461e805f016f163c04c8b0c80bf30f41e180d9003a30640d2805e810f008c07a80c70812101c2018405088a15cc2b681ff0302039c5df8c4f043605fc0228065170e08fc455402381ea031c20484070806101422280b70436008c2b681ff030201140738065019a04f4043817f05ce22aa043cbf502ca2a2a011c0e903d6100c2038445080a008c06380b704360f0c20480e7003a03d449a82150426021c08880d500ca033c2d085e501c600dc02b80ef118a06942688d05003d04462228403018e02dc203821b01d2085402240e98806102407a8445018e02dc20282a30ada260c2228403080a031c05b82a3080e086c07a840901d2011406a40e98806101422280c7016e0a8c203821b025e15b420480e701d203d41ec83d7022206141238087046204dc0be847b03f622a20becc5502fe2f0206ac56d01ce2a2c539817f144a021a05bc405080602da011c445080a100c203840901ea03540c381a30ada086c6778023030a021a011c409018e039c07a8407080a05fc0be828d15d6191404a80ef0046358400d41a3835a061a0cbc50d1515061e0638403080a111405bc56b0ae6085c1248007002e02dc02282ad14cd035607a80c7088a035400380b716c9035607480f5018e10242038403080a1114073821b17862ea45dd81a9060203bc5d98b65050a12745e08207059a045c06a82a30525060e057811282cb0ac408880cc810f15b4043826c81d303d42048403080a1114074818701ea031c204840502ca039c5e1809d0305059622280f5018e10140bb80b319de2f0c1cc82f481d3111407a8409080610140c38445080a100c2038409018e03d407480b31a36000c073817f17ea034467f40e981ce0614074817f17ea2e2c0ba810d047e16942e1802502c9061e074818583fe270463e856c803f2d945ba8b4916fa06a400f858f07fa2e0c6878af7032a2e3419784f6817f05d405f87fb175105d600a86fb050a01745c5810d189d035608b80d482e71e1c05887a682b7056c3ea41298ab20bfa063c0c7088a04a40abc00304ca01d2094c407088a031c0b980b2819b033445a40c782ae0324125843902ea031c0038807082a133c307865f0cca31fc2bf85170a2206f427081ed101e139c3ee879310fe21ec09487bc818f032412580c682eb092c003840702e7100c10d416d986e0fdc60741578192092c2038403080a055c0038935043620320abc24b000e03241258407080605b410d8403080a20341cc83e703fe0bfc2ac87ab0f9a203c0ab820318c607c20b6c21b0fd905ae0688bee80bf11dc62782e5158e02ac02f4149989e31a40c78c60827b05ac0b9813c80bf30f460c832d161900be0d1816f06ae02441b2836306760224270839703960dec010816d0b16017c0ba802f008a05240988a6514d6143c5344175839603bc12880f3138224ba02fc1a302da0dac1b4821901a6147402f81ab04a203da017c0af0162078c01787f882df022427d4159977a2ea42da8bb281b7024406d40bd800a02f209fc035023303ec0a682f2822f07946b24105857a046418b8313160903ae07682c700b20bf409f407b882a099a034c105022e030c0ec824f0ace15844698061004a03cc03d80eb00d232ac0ac8a7502de2a4a0acc0af02b105be2808a9480d331f403489c0820b045c061805b004a076412788d30ac201ec0b7810502ea141c27f8ab882eb2b5c2868aba82df158403d8567156a2b442808069159d056620a8030829729ec54280191505045e0ec80c3049e159c2b08067004a295c49c8cd4820b0764127856711a601a2061c0170186045c05b810500e206641188c7d09360d540ec8843049e08041c3839b0abe05a40df84d1005a061c0a14117816e04140cc8017039e030c07280951ac104160828199004a02bc1ad893b03b2210c0fc8253049e07a41c3855f193200b40a1865f0cde0b7463f895d0309041600b814b0621030e188814b05dd02de0598159010500961a18025016e041400b8311073605640a580b306aa0bbc0fc81d9070e093c26881bf0abe00b40618142820b009405b8017039e03f418881e70296045c17740a3820a028a08bc0990b1502de033806100b600941ab8099013e196c1278561061202dc32280ef1ac201ec0ba80eb14b629fc18e8a8c816f0d5c04f824f0612159c2b08099016e014c075cd2117aa347205bca73150a296c05b8a7f0b6a0c7453d8a8d06a233ea05bc283105a142c545406f8172071a012c199004a0d5c02b8053875e00ac4cd8b228057)))) (q (q (ReplayFast.packedGroup 6 0x24c41c080af006a00b428d80c309360e1c03e818d039e094c1ca84d102f211dc16d407d86aa0d2c1ca840c80f307a416e40178332005c03c839b039e08bc03f407980fa05dc1c28195015e050a00bc199070a156c00b807d02ee0e6c05782d3071201e40ee40178332073c11983850ab602cc05780170b220bba03fc9890331005e00b82f904a6033c08c407d80fa01fc29381cd070e01fc0598017015e022409f82f8811307544de835a80ff02bc1c3812b04a501f611e819880af03240ab405598922fd400c8c40805f099452b400580fa0d5c04487fd1a3621cc4e78473012201440e8866f19de0114017847700fe00140f0805500ae1f541448148811301f404883571a360744138866f015a0ecc1e68cef07420d9c062802f011201fc002896703c2015402b86430faa081c62e805d018d02b6084807c811302240c7843901590336480806e811301f404483571a3607441388bab0a1614146008c0309da0312037c06f00e9031603e8357076633bc1d08367018902b60e8807d06ae0ecc06640898be2006421c807d03a20d5c68d83b31202022405680cd87f633bc52b80c5805e11da056c90100ea000c06880d48113346c3fe89cf10e6022403a82f50006011423b8037152501760f1805d011b0344148405d975a2c0455f80ab00b9020608783dd019901e61a28079006101f6003816f002e020416980af06220e1c1ca80350bce19a42c1807c810306dc27d405183a20054026819f088d013600a8cac80930344600403980ea012c62886670b7211440238007009200e402284730076105c54d856110321f1425181f90fad012602380491032013403c81dd139e1fa2026c0510fad01261318006808f08440258393000e011c03a85690cb6075402483cd06ae05143ea825a8093011c03a80070cb607540de804900960e4c3c6878b01ce00c2024c04700ea001c0e7865a808f0844025839308a2011c070804d01021e24044878b0096012401c84a3006102060258211008e062402686670b72105c4e78038809b012c1c9821108a203840c4865f18fe1e3411388da808f0134023847b009608440c486650afe02040fc878881031e343c5890109ce13440df8512809b011c23d8479009a036c3c4404d811205140258451093614fc0e787890f16155427284d1008a11cc0988087060e2a5a023c479009608440c4865f18fe166c2d6804709ca0512023c5ad09c2001c1ab804d010202b40238642809b01dc003404b809a1f3406287ed000e012c3ff880e80971e4c1d5804b101a02343ee85890ce219843078806811b01343e680c501121fb2025c04d0f9a03143f680070ace012c08d87dc809703143f68007100e1e4c27385ad0ce632ec191804b028901363c9804d01621fb2026c807000e02343ee8873101a082c0e787190cca185432f8c7f045e05dc3c981b5028a01341ab866f101e16b42708124811b05a40df808d12ae2032046c007009605740a2406b8fda03443f7403982e6004e003806b028a0eb400983ff0f65004e03581450f5a1e1c00380390f4a01343da822d0756133c199865f18fe15142708013000e1eb43c380390f4a01343da822d0756133c199865f18fe151427080df06ae02440e7808d063d00e607487b50072345a074c38d000e1ffc10487a281cf01e467340df800e087c119822f0f6a1e1c3d283ab09ce037c2b385450f6619c4330860f0f59037e00387ad060608bc3d282330f6a139c3c383ab043e039c3d180df0281039e00380e703aa196a073c78704661ed411887a100ea21fc338866101ce183c3d940e78096001a035c00701d21e9c07387a30f5a03bc3da806b0236041c3d282310f421e1c1918cbb03a619cc32d853b00e901ae07787b5000e159c3d9806b045a1e1a083c0e715da1e8a077c0e70f461ffc00340e981621e1a073c0e70f6632643328615036a1eb2073c00710e616a43d287b502661e1a06fc0070996134449a87b281af203401d87b2819f00d400340c7818e07d400c8b84818f2dd40c78b78817f03441ac40b7802a3452043c0e308e60002028c21303a631f406989c100a2260a03dc4cf0f39017e0af818a805700ac14e81f5043a2f8a015cc3d17fa0fdc6124023804600ac61783f7188d00ae2f885b51831008e6038be3044a2fc200fc24b04ca000a00ac403080e007c10d8015080a0bfc20480c701ce03d41278c5317f231640b1825f033a059413e401f836600562028403080e031c07a808700be1024073801507ea008c2d085e506ae007a011c175017e04345ba401f81de01ec13c808700be008c2b08405080604a407a80c70812101c222801f005613dc0ca83fd013a2d740c8815a805701ec13c8403080e021c10d80230ac2111416c815106da3444015407b818e03d4043805f00f609ac5d9407b880a100c20380c701ea0074043805f0786102407380150436008c2b08129088a01ec0678c1d051e035c05a81131a2202da06bc0d71839037604e80d7832202d2067c3b7034a191416681f3022901ee063808700be01ec1358ac080f7021c02f8023018e158403d40b7824e035a03dc0ef01ba09ac5be8b53047e016c6864015977e313c00a826b1831017611f805b0f1d00565f8801500ba16842f280ef016e2d6202fc023010e101420180f5018e1024203844507ea01ec067821b0252) (ReplayFast.packedGroup 6 0xbc6078c6d0be2315a02dc40b098211dc4f78640808701dc018c0310be20fdc618403197ce0894604402780c62b9a002c2251601000e33180050042005c00186e3004e010c0304027800611cc0658021021a0014371844f05aa11e4073809f019a0174037826f004d000e002807105aa02dc00b805b00062af4480810b00e9000e2da8b05158202ac01880d10005016e5858ac517de02ac01880d10096016c5c2407798920a2c60e4071802e00140108071023a03cc030c09d00c226e2038c017004201c429a821504320d841e88015019a312404f80dc80e33444675811e80c301c42da8b7d00c229fa038ca7b16ea0186030829680cb307c62585b517ed0016002828106c210a42198309002e032c08680650076312a032c0cb0199000e480800280930a44066816b03c5001633180050505008601080cf01960d8400a866300e1008633180770042100c656801506c204dc084804900ca0c22010c66300ee0082038c05500360a0c1b0808900e101de33184b501b6015400283090376019601d829102ba078c0688c0280c72b8c2da8ade8057018c00b805500960abc01584b50185015603b81508083021c16082bf096a0dbc054403b89ca009a017c0c102c1009e01380a080530014073807f04e1009e05780328043078c037829101b224040688bfa8033060c144400b811a078a002c0050032019407380ef015a0224005847701b202d4600401981ce040400d8143003207640a2801717522fb42878bee8033039c07780ad0112040400d814301b20a4402a83dd00f601040138029005e09fc23b400581ce040400d81430032001400b81450042056c15582908043039c06180ef0202006c0a18005002e05140fa80f309660a5401f40058032039c080801b0286001401d8021052201960738137028a0122010c1010286012c61d829100d2031a00cc0e70202006c0a18005087217c400c802100760a440ec8064807f048c0404029807e0114014814280ef01dc0c7802080ef01dc10e81f517c101de0418bee80cb30ec52b8cd5120210cc2ca800301b6311201dc05501a20a9c138801b01ce01dc02287ad00ca00ec079814a80ef00143ef801b01ce025409180770081025607880f301a61f3c0df8bbd00322eea03bc0270036026a02ac2a704e2006c132805501e601dc068809502460104013809b824208540f1409580360a9c138826500aa03cc07a807701a20014022803700ca04f453388b300d2070445b4077854e01dc01b8a7a80ef2dd4688805b1579015602a80e7054e09c41328095003601dc04d8abd04ca042e02d8b748137099400c8ac300b62e0a04ac0e700360a9c138826500aa01dc61d8ac500b6031a03bc2a7059a344401082e080ab0a9c13880e701de01dc02a40838352305a02ac265054e039c020805480ef099415382a505ae344402ac037029500860a8822900322f72005c0e70042006c15080f30292002c0ab812301b20202024c0ef002a013419b402f80aa0a1c0c785f11801006e07380c30222022404381650222020c15c80e70186026c04a80771a8a00bc073813701de020c04a833900ee10cc04d8111010e0224087812f000a006c19e84f2805f039c0888049010e00bc0e1404981ce044404380890096078c03d80d9009102860ed879e8107020c205815f0216044404380890142051c32040a18106057c08880870112034c32040838216039c0508111010e198c04480c302ca058c14680830a1a05420afc10b01ce030c0888089010e05940af810f08e615541b0812f08ee19bc0d0846d07d213cc1714165896a0d8400a415f8222042c07380a1010e198c0af4163866a0b8a0afc08908ee02d417181b10519042e08880870cc603bc07380c3011204dc08581d701ea07644da80b501b2015460085f118b901ee147807b03c5055e02280270b2d020e0ab815f043a020a0afcba903522eca0aec275046a1054058892482b7316c60381f5188d055e5da8bbb07ee2eaa0a8c15117da2f7c1128bfa82a3054460a85b5187505461fb85f11845001e1fd80068293086c003414591a6001a05ec0bd000d014e029800681d703ac003413b8276001a09cc139000d050e593800682830b1c003413f84d2001a03bc077000d04de60680068203040400341338742001a081c103000d04c612c8006825f0bec003412b8532001a094c7fd000d016602c8006824f193c00341258aee001a08dc1ed000d04660ef8006822b1b74003411386fa001a088cc63000d043e32d8006821b18d400341098c6e001a083c193000d03ee667800681df0eb400340e98782001a073c357000d03861d7800681bf158c00340db8aba001a06ac3b1000d033e2b480068197159c00340c58ac2001a061c3cd000d02ce1e58006815b0f1c00340a9878a001a048c3c3000d02261cc8006810f0e5c003408383ea2e9a03fcd1b000d01f6003829f075e04e44ba827b134901e60b0808680e333bc0034057998e001a027cb0118160c745f0401f95fe2c142da8b0a802f007c02b804a802b00542234007802e001a016cb8d07ee2dea00bc199002e24c4057802d0106083403882ef011224ec248838704a6326432f804f073601e407e4071810608340578199006a030c07d807d0256084c63e81d504a607bc1ca80cb00e202a42cc838880fb020c07d8199002e)) (q (ReplayFast.packedGroup 6 0x160008007003a000c04880e700120014066800f002e049c6668149001a3474690846901d5003e1908a2117de305c005831d024e052402c820f189500260738003000e0a0c4cd863b0012005c0074009803a024408a8ccd0282348468e813b0011003e0008007009100260438001000e03e42b64003823209c4003800100de078c00d8290800300840ec8007000203540628d2f10c611dc01582150166021c00b84730032313a000c003139e000c00980070002026402840018012000401081d9001e00a4003807d002e11cc00c8bbf0a0a311a004c021001e00a4003801500fa0054009802906a2001c026800300420764004801904ee02640d38022802b273c0014001800600840078029000e273c03e8000800700a4009802709ea00540ec8003000e120c0a786fd005a2e3448080708007003c0018d1d0255000e01081d9001e001c68e80010906000c66b400188e600640004015805213d4013800f000e00544ca802f148e29140188017189500c60708141053e0294095402f805219140418030802b00a427a8027000e00bc00a8429024e00c60108007002a20b400b8361000200641b9802b18ad00be01484f5004e291c5228c4b005b003c0098007002e049c0818062804f0584057807304ad008604480cb00ad003e1188007001e032c63b8aed0232041a007c027003a00841188029000e046463e802d048a003c09c814901fe023c090400f889e003c0a0806d02f602f4130402d8aaa1bf405e813904c20502013c1cf0026210c0728099040900860038013002e2f5404e801908e600840538ae8804311cc0228019150d004e01481d9000e093c0658309004200bc01380fd042a004c03a807f009611cc02280e3006200b45c9814d05e1009e0178007004201d401481d9049e0c2406280cb09ea058403f804b004e011c0188b97006a31944b18cd70002259c2288093010a1f9a01ac49f093a317c0b28000806301fc01c402f83b200842aa8029049e00bc018807f004d00c611881d9048e045c0b880ec805f00840ec85550052093c03f80e5004f031427a8026804301fc010802903b2093c18480c512ce011410a80fd09ea01a4049805f0c8a337a010c02903b2093c18480cb000e000c66b8021046a00b600c8a90804300a40ec824f06120314065802102aa084409a80bb067e1002015c7d5015e0b92013c0cb019e046c03c402181ae00d406b80371189007e070813280130b142f584f0800f001c00f81290052030c06d80090642074404b80f509ea00aa004c01f0186037c014828300fe0f8c1eb842f04e6000c0044007821e00a40038021004e090c1414027803e01fa010c01f005a009c010402b825a0414112818f007630aa013c0871a7e016425881128043001c00f80210052009a010c2a1000f00a400f802d000e0154079802b00b6008410e81f514f100ae00f802d00aa00a4190802b046a010401f84b5188900ae02a80410055001e07080fb000e191414183e307ae10bc1398009000612e2013c2770822009c171402d803e00a403f8d1100a5009e1a8813109ed007e073801d003e02440168027050618ec0174027805a007c04880271a5a049c69f805909223472013c01f005a009c01880db01ce027c087809901060c8401d804e8063024406d801d01ce24341a88cfb024e0a7c35d8059001a0972013c02d003e036c092809f021e02740738031121a0d4467d85cd0106009a018c02d003e036c073809f021e0c8401d8bc50086321c15080308087039c04f810f0642036c01d801d012228a4017808300c900be4cd87db00c6333408a84651a4100b600f80db013e043c016802f004900c61bc8c4a804b09c404f80e7064200ec5e28bf7171a009411f806a805f00b4138801f01b60494073809f021e027448683510b9a00bc013c02700ee010c0f1850b060a2fba016c271003e036c092809f021e039c016890d06a21734018802f81ce036c27a890d01d2027c04c80b70146348a016c0e7003e000c06d8125013e043c1908099005e0184265803b04e20d0c0168000809f019c11283f7009d019e5f485f1186500b60168be917022ee41558067047e1fb2016c22507ee00b42888bb11606280404080670ca6195418d83190fde012c30981fc80c3039c04f8099005e09c4030816d00760c82030c27100c100be1388283034e1914416807b005d007e092809f01ce007c48682830c8a0e2a00fc08b013e043c00f80e7023209c4190803b03c60a440688c12803f022c0928119003d00c6018807b80f60994148401f81ce0d442e68cfb013e043c030801e8117022c48685508117123409f4083823202dc02c403d853e021c1618139007a088468e405d8c8a016200fcc1118720fdc62c4005803e01740028afc80bb17c41fb8b06800b001400f4039869200e440b402780ba009a03bc15900ee0fdc2f88bb6810308fc5bd4077975a08945d340478f3e011c3ce4071804a01d2031c149053e021c04587da80bb017411285f115b9017657283f715c1016e5418a7d07ee2a02010ca7f035229ea00dc0c91309000e00180990041000e0108003019e12d406d80df0cc6006c184809f013a016c02e804300c30a440f1807b04ca03440128b7480bb006c04f809d00b61934141890d01ee0b140dc80d3005e1f54012816716f62e342f88b98805f) (q (ReplayFast.packedGroup 3 0x1a005c0110002004c480800301b2002c1388bfb002a300a003c007003d0056003804c801312b40044013800e21b2008c0af0011003e05c8008801b054c004c001000e03840018009000200343fc829b001e003420a87ee801f001c00687f700ea00140258c510cce181c33286150fde00340e28007000a012c1c8807508a2005c05f400d8162001c002804b047a078c0018075001a00cc08481f70cca17f400b80d112021054008400d81c2001c11e8003001314fc099400580fe000e04c800301ce002400282710fb634b4047812700b200f45e4841a801303a40738001000e02dc322804d00ba005c69182d90049) (ReplayFast.packedGroup 1 0x1807f001e001c00082d909c2002a000c0110002003c0098841001a0014432801510de08444808008802b0434003c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19777 : (runProg 6 (evenMask 217) (s19777,get4 s19777 0) p19777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h64 h68 h76 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19777 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4864 u72 72) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1500,Z6563,Z1500,Z1500⟩,⟨(R u49 Z2532 49),Z7751,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3665⟩,⟨⟨Z512,(R (R Z5278 u79 79) u106 106),Z512,Z512⟩,⟨(R u103 Z1808 103),Z7002,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2809,(R Z3992 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5645,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z7356,Z2150,Z2150⟩,(R u60 Z3056 60),Z4402⟩,⟨⟨Z1323,Z6154,Z1323,Z1323⟩,⟨Z2329,(R Z7658 u88 88),Z2329,Z2329⟩,Z3335,Z4718⟩⟩,⟨⟨⟨Z194,(R Z4893 u72 72),Z194,Z194⟩,⟨(R u29 Z1557 29),(R Z6606 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),(R (R Z7775 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3722⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5308 u79 79),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u109 Z1906 109),(R Z7056 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2850,(R Z4044 u72 72)⟩,⟨⟨(R Z1143 u88 88),Z5720,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2211,(R Z7509 u88 88),Z2211,Z2211⟩,(R u109 (R u93 Z3147 93) 109),Z4510⟩,⟨⟨Z1380,Z6378,Z1380,Z1380⟩,⟨(R u45 Z2383 45),(R Z7685 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z5224 u79 79),(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R Z1628 u64 64),Z6660,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2651 u20 20),(R Z7800 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5474 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1973 u104 104),(R Z7137 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2928 113),(R Z4220 u79 79)⟩,⟨⟨(R Z1196 u88 88),Z5803,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2241,Z7558,Z2241,Z2241⟩,(R Z3232 u64 64),Z4551⟩,⟨⟨(R u60 Z1420 60),(R Z6454 u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2467,(R Z7708 u104 104),Z2467,Z2467⟩,Z3546,(R Z4821 u72 72)⟩⟩,⟨⟨⟨(R u16 Z367 16),(R Z5257 u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2774,Z7824,Z2774,Z2774⟩,Z3874⟩,⟨⟨(R Z959 u20 20),Z5555,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2044,Z7251,Z2044,Z2044⟩,Z2999,Z4322⟩,⟨⟨(R Z1224 u20 20),Z6062,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7630,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3300,(R Z4655 u106 106)⟩,⟨⟨(R u29 Z1477 29),Z6516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),Z7735,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3596,(R Z4843 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4871 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6572 u104 104),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2552 113),Z7756,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩,⟨⟨(R Z536 u12 12),(R (R Z5292 u79 79) u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1821,(R Z7012 u104 104),Z1821,Z1821⟩,(R u103 Z2819 103),(R Z4002 u72 72)⟩,⟨⟨Z1096,Z5661,Z1096,Z1096⟩,⟨Z2158,(R Z7370 u104 104),Z2158,Z2158⟩,(R u60 Z3066 60),(R Z4442 u106 106)⟩,⟨⟨Z1341,Z6272,Z1341,Z1341⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7663 u88 88) u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3385,(R (R Z4770 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4899 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1567 29),(R Z6622 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z7779,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3739⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5429,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1925,(R Z7095 u88 88),Z1925,Z1925⟩,(R Z2864 u64 64),(R Z4196 u79 79)⟩,⟨⟨(R Z1147 u88 88),(R Z5736 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2220,(R Z7523 u104 104),Z2220,Z2220⟩,(R Z3180 u64 64),Z4519⟩,⟨⟨Z1396,(R Z6402 u88 88),Z1396,Z1396⟩,⟨(R u45 Z2395 45),(R Z7689 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3496,(R (R Z4803 u72 72) u100 100)⟩⟩,⟨⟨⟨Z308,(R Z5230 u79 79),Z308,Z308⟩,⟨(R Z1654 u88 88),(R Z6672 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2682 49),(R Z7805 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2016 103),(R Z7148 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2942,(R Z4235 u79 79)⟩,⟨⟨Z1203,Z5816,Z1203,Z1203⟩,⟨(R u60 Z2245 60),(R (R Z7570 u88 88) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3237,(R Z4567 u100 100)⟩,⟨⟨(R u84 Z1441 84),(R Z6468 u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2484 u80 80),Z7712,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3564,(R Z4827 u72 72)⟩⟩,⟨⟨⟨Z406,(R Z5262 u79 79),Z406,Z406⟩,⟨Z1730,(R Z6975 u88 88),Z1730,Z1730⟩,⟨Z2779,Z7834,Z2779,Z2779⟩,Z3878⟩,⟨⟨(R Z988 u67 67),Z5606,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z2048,(R Z7267 u104 104),Z2048,Z2048⟩,(R u60 Z3009 60),(R Z4342 u106 106)⟩,⟨⟨(R u29 Z1255 29),Z6080,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),(R Z7637 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3310,(R Z4667 u106 106)⟩,⟨⟨(R u93 Z1486 93),(R Z6532 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),Z7739,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633,(R Z4848 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4883 u72 72) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6580,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2556 113),(R Z7767 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩,⟨⟨(R u76 Z548 76),(R (R Z5297 u79 79) u106 106),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1829,Z7017,Z1829,Z1829⟩,(R u103 Z2823 103),(R Z4016 u72 72)⟩,⟨⟨Z1114,(R Z5668 u100 100),Z1114,Z1114⟩,⟨Z2189,(R Z7375 u104 104),Z2189,Z2189⟩,(R (R u60 Z3073 60) u64 64),Z4456⟩,⟨⟨Z1357,(R Z6356 u88 88),Z1357,Z1357⟩,⟨(R u45 Z2337 45),(R Z7667 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3451,(R (R (R Z4774 u72 72) u79 79) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5211 u79 79),Z247,Z247⟩,⟨(R u93 Z1581 93),Z6632,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),Z7784,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5441,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1943,(R Z7115 u88 88),Z1943,Z1943⟩,Z2868,(R Z4206 u79 79)⟩,⟨⟨Z1155,(R (R Z5770 u100 100) u106 106),Z1155,Z1155⟩,⟨Z2229,(R Z7539 u104 104),Z2229,Z2229⟩,Z3195,Z4531⟩,⟨⟨Z1406,(R Z6420 u104 104),Z1406,Z1406⟩,⟨(R u109 Z2411 109),Z7695,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3503,(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R Z325 u39 39),(R Z5241 u79 79),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6704,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2748,(R Z7810 u104 104),Z2748,Z2748⟩,Z3854⟩,⟨⟨(R Z907 u20 20),Z5521,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7156,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u60 Z2959 60),(R Z4246 u79 79)⟩,⟨⟨Z1210,Z5871,Z1210,Z1210⟩,⟨(R u60 Z2254 60),Z7590,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3258,(R Z4595 u106 106)⟩,⟨⟨(R u84 (R u76 Z1447 76) 84),(R Z6482 u88 88),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u49 Z2490 49),Z7721,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574,(R Z4832 u72 72)⟩⟩,⟨⟨⟨Z459,(R Z5267 u79 79),Z459,Z459⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z6982,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨Z2783,(R Z7842 u64 64),Z2783,Z2783⟩,Z3882⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5623,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z2055 u39 39),(R Z7320 u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R Z3046 u124 124),Z4362⟩,⟨⟨(R u93 Z1292 93),Z6118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),(R Z7641 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3314,Z4687⟩,⟨⟨(R u93 Z1490 93),(R Z6540 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),(R Z7743 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3642,(R Z4853 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4888 u72 72) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1531 93),(R Z6598 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),(R Z7771 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z5302 u79 79),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1839,Z7029,Z1839,Z1839⟩,Z2835,(R Z4032 u72 72)⟩,⟨⟨Z1120,Z5693,Z1120,Z1120⟩,⟨Z2204,Z7390,Z2204,Z2204⟩,(R u45 (R u29 Z3115 29) 45),(R Z4474 u100 100)⟩,⟨⟨Z1368,Z6368,Z1368,Z1368⟩,⟨(R u109 Z2358 109),(R Z7676 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3458,(R (R Z4779 u72 72) u79 79)⟩⟩,⟨⟨⟨Z263,(R Z5216 u79 79),Z263,Z263⟩,⟨(R u93 Z1594 93),Z6648,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,(R Z7795 u64 64),Z2628,Z2628⟩,Z3794⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z5460,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1967,Z7125,Z1967,Z1967⟩,(R (R Z2891 u88 88) u104 104),(R Z4212 u79 79)⟩,⟨⟨Z1170,(R Z5782 u100 100),Z1170,Z1170⟩,⟨Z2237,(R Z7543 u104 104),Z2237,Z2237⟩,Z3207,Z4539⟩,⟨⟨Z1410,Z6434,Z1410,Z1410⟩,⟨Z2435,Z7703,Z2435,Z2435⟩,Z3531,(R Z4815 u72 72)⟩⟩,⟨⟨⟨Z356,(R (R Z5248 u79 79) u100 100),Z356,Z356⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6893 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2759,(R (R Z7816 u64 64) u104 104),Z2759,Z2759⟩,Z3861⟩,⟨⟨(R Z934 u66 66),Z5538,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7207 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z2994 u124 124),(R Z4251 u79 79)⟩,⟨⟨Z1217,Z6050,Z1217,Z1217⟩,⟨(R u45 Z2297 45),(R Z7607 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3293,Z4615⟩,⟨⟨(R u84 (R u76 Z1456 76) 84),Z6500,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u113 Z2507 113),(R Z7731 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3585,(R Z4838 u72 72)⟩⟩,⟨⟨⟨(R u14 Z478 14),(R (R Z5272 u79 79) u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1765,Z6992,Z1765,Z1765⟩,⟨Z2787,Z7849,Z2787,Z2787⟩,Z3886⟩,⟨⟨Z1042,(R Z5636 u106 106),Z1042,Z1042⟩,⟨(R u109 Z2121 109),(R Z7336 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3050 u124 124),Z4374⟩,⟨⟨Z1309,Z6144,Z1309,Z1309⟩,⟨(R u109 Z2324 109),(R Z7646 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3321,Z4706⟩,⟨⟨(R u93 Z1495 93),Z6548,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3651,(R Z4858 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4866 u72 72) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1501 29),Z6564,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),Z7752,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩,⟨⟨Z529,(R Z5279 u79 79),Z529,Z529⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7009 u104 104),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R Z2810 u39 39),(R Z3994 u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5648,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,Z7360,Z2151,Z2151⟩,(R u60 Z3060 60),Z4406⟩,⟨⟨Z1327,Z6156,Z1327,Z1327⟩,⟨(R u45 Z2330 45),(R (R Z7660 u88 88) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337,Z4719⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4894 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1564 29),(R Z6608 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z7776,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5420,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7060 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2853,(R Z4046 u72 72)⟩,⟨⟨(R Z1144 u88 88),Z5721,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2212,(R Z7514 u104 104),Z2212,Z2212⟩,(R u109 (R u93 Z3150 93) 109),Z4511⟩,⟨⟨Z1382,Z6380,Z1382,Z1382⟩,⟨(R u45 Z2385 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3489,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z5225 u79 79) u100 100),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1639,Z6664,Z1639,Z1639⟩,⟨(R u84 Z2661 84),(R Z7801 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3824⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1974 u104 104),(R Z7145 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2933 113),(R (R Z4227 u79 79) u106 106)⟩,⟨⟨(R Z1197 u88 88),Z5807,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2242,Z7559,Z2242,Z2242⟩,(R Z3233 u64 64),Z4552⟩,⟨⟨(R u60 Z1426 60),(R Z6456 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2473,(R Z7709 u104 104),Z2473,Z2473⟩,Z3547,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u16 Z368 16),(R (R Z5258 u79 79) u100 100),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1712,(R Z6963 u104 104),Z1712,Z1712⟩,⟨Z2775,Z7825,Z2775,Z2775⟩,Z3875⟩,⟨⟨(R Z960 u20 20),Z5594,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2045,(R Z7257 u104 104),Z2045,Z2045⟩,(R u60 Z3003 60),Z4328⟩,⟨⟨(R Z1226 u20 20),Z6066,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2313 109),(R Z7631 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3304,(R Z4659 u106 106)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),Z6520,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2512 113),Z7736,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613,(R Z4844 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4872 u72 72),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u29 Z1507 29),Z6574,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),Z7757,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3690⟩,⟨⟨(R Z537 u12 12),(R (R Z5293 u79 79) u106 106),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1823,(R Z7013 u104 104),Z1823,Z1823⟩,Z2820,(R Z4006 u72 72)⟩,⟨⟨Z1107,Z5662,Z1107,Z1107⟩,⟨Z2159,(R Z7371 u104 104),Z2159,Z2159⟩,(R u60 Z3067 60),Z4447⟩,⟨⟨Z1354,(R Z6292 u64 64),Z1354,Z1354⟩,⟨(R u45 Z2334 45),(R (R Z7664 u88 88) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388,(R (R Z4771 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4900 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1568 29),(R Z6624 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z7780,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨(R u16 Z729 16),Z5432,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1936,(R Z7099 u104 104),Z1936,Z1936⟩,(R Z2865 u64 64),(R Z4198 u79 79)⟩,⟨⟨Z1148,Z5742,Z1148,Z1148⟩,⟨Z2223,Z7524,Z2223,Z2223⟩,(R Z3181 u64 64),Z4520⟩,⟨⟨Z1401,(R Z6404 u88 88),Z1401,Z1401⟩,⟨(R u45 Z2398 45),Z7690,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3498,(R Z4804 u72 72)⟩⟩,⟨⟨⟨Z314,(R Z5236 u79 79),Z314,Z314⟩,⟨(R Z1655 u80 80),Z6674,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2708 113),(R Z7806 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3829⟩,⟨⟨Z883,(R Z5492 u106 106),Z883,Z883⟩,⟨(R u103 Z2019 103),(R Z7150 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2946,(R Z4236 u79 79)⟩,⟨⟨Z1204,(R Z5845 u106 106),Z1204,Z1204⟩,⟨(R u60 Z2248 60),(R Z7575 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3242,(R Z4575 u100 100)⟩,⟨⟨(R u76 Z1442 76),(R Z6470 u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7715,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3566,(R (R Z4828 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5263 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1735,(R Z6976 u88 88),Z1735,Z1735⟩,⟨Z2780,Z7835,Z2780,Z2780⟩,Z3879⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5612 u100 100),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z2049,(R Z7269 u104 104),Z2049,Z2049⟩,Z3018,Z4350⟩,⟨⟨(R u29 Z1267 29),Z6082,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2317 109),(R Z7638 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3311 u124 124),(R Z4670 u106 106)⟩,⟨⟨(R u93 Z1487 93),Z6534,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2516 113),(R Z7740 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635,(R (R Z4849 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4884 u72 72) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1527 93),Z6582,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R Z7768 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩,⟨⟨(R (R Z564 u67 67) u79 79),(R Z5298 u79 79),(R (R Z564 u67 67) u79 79),(R (R Z564 u67 67) u79 79)⟩,⟨Z1830,Z7019,Z1830,Z1830⟩,(R u103 Z2829 103),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z1116,Z5676,Z1116,Z1116⟩,⟨Z2197,Z7377,Z2197,Z2197⟩,(R (R u60 Z3074 60) u64 64),Z4462⟩,⟨⟨Z1359,Z6360,Z1359,Z1359⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7668 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3452,(R (R Z4775 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z5212 u79 79) u100 100),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1583 93),Z6636,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),Z7785,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z5447 u106 106),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1945,(R Z7116 u88 88),Z1945,Z1945⟩,Z2871,(R Z4207 u79 79)⟩,⟨⟨Z1158,(R Z5774 u100 100),Z1158,Z1158⟩,⟨Z2232,(R Z7540 u104 104),Z2232,Z2232⟩,Z3198,Z4532⟩,⟨⟨Z1407,Z6426,Z1407,Z1407⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7697 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3505,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u103 Z342 103),(R Z5242 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6708 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2749,(R (R Z7811 u64 64) u104 104),Z2749,Z2749⟩,Z3858⟩,⟨⟨(R u84 Z920 84),(R Z5522 u100 100),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7160,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z2962 60),(R Z4247 u79 79)⟩,⟨⟨Z1211,Z6030,Z1211,Z1211⟩,⟨(R u60 Z2256 60),(R Z7597 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3260,Z4599⟩,⟨⟨(R u84 Z1450 84),(R (R Z6490 u64 64) u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2491 49),(R Z7722 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3575,(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u14 Z465 14),(R (R Z5268 u79 79) u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6984 u104 104),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2784,Z7844,Z2784,Z2784⟩,Z3883⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5632 u106 106),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z2056,(R Z7332 u88 88),Z2056,Z2056⟩,(R Z3047 u124 124),Z4364⟩,⟨⟨(R u93 Z1299 93),Z6128,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),(R Z7643 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3315 u124 124),Z4691⟩,⟨⟨(R u93 Z1491 93),Z6542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),(R Z7744 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3644,(R Z4854 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4889 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1533 93),(R Z6600 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),(R Z7772 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z5303 u79 79),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R Z1844 u4 4),(R Z7030 u64 64),(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z2840,(R Z4033 u72 72)⟩,⟨⟨Z1121,Z5701,Z1121,Z1121⟩,⟨Z2207,(R Z7493 u104 104),Z2207,Z2207⟩,(R u45 (R u29 Z3121 29) 45),(R Z4486 u106 106)⟩,⟨⟨Z1369,(R Z6370 u104 104),Z1369,Z1369⟩,⟨(R u109 Z2363 109),(R Z7679 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460,(R (R Z4780 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5217 u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1604 u79 79),(R Z6652 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u60 Z2636 60),(R Z7797 u104 104),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3799⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z5464 u100 100),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1969,Z7126,Z1969,Z1969⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4213 u79 79) u100 100)⟩,⟨⟨Z1172,(R Z5784 u100 100),Z1172,Z1172⟩,⟨Z2238,(R Z7544 u104 104),Z2238,Z2238⟩,Z3208,Z4540⟩,⟨⟨Z1411,(R Z6448 u64 64),Z1411,Z1411⟩,⟨(R u16 Z2442 16),(R Z7705 u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3536,(R (R Z4816 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u16 Z361 16),(R (R Z5251 u79 79) u106 106),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6924 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,Z7818,Z2764,Z2764⟩,Z3866⟩,⟨⟨Z936,(R Z5545 u100 100),Z936,Z936⟩,⟨Z2041,(R Z7240 u104 104),Z2041,Z2041⟩,(R (R Z2995 u106 106) u124 124),Z4314⟩,⟨⟨Z1221,(R Z6054 u88 88),Z1221,Z1221⟩,⟨(R u45 Z2302 45),(R Z7608 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3294,Z4616⟩,⟨⟨(R u29 Z1468 29),(R Z6504 u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),(R Z7732 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589,(R (R Z4839 u72 72) u100 100)⟩⟩,⟨⟨⟨(R Z483 u12 12),(R (R Z5273 u79 79) u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1788 u39 39),(R Z6993 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2796,(R Z7852 u64 64),Z2796,Z2796⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u29 Z1044 29),(R Z5637 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),(R Z7341 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3051,Z4386⟩,⟨⟨Z1310,Z6146,Z1310,Z1310⟩,⟨(R u109 Z2325 109),(R Z7650 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325,Z4707⟩,⟨⟨(R u93 Z1496 93),Z6550,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),Z7748,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3653,(R (R Z4859 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4867 u72 72) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1504 29),(R Z6568 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2550 113),(R Z7753 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3674⟩,⟨⟨Z531,(R Z5281 u79 79),Z531,Z531⟩,⟨Z1819,(R Z7010 u104 104),Z1819,Z1819⟩,(R Z2812 u39 39),(R Z3996 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5649,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R Z7362 u104 104),Z2156,Z2156⟩,(R u60 Z3061 60),Z4414⟩,⟨⟨Z1329,Z6198,Z1329,Z1329⟩,⟨(R u45 Z2331 45),(R (R Z7661 u88 88) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339,Z4731⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4896 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1565 29),(R Z6610 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z7777,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5422,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7083 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2859,(R Z4048 u72 72)⟩,⟨⟨(R Z1145 u88 88),(R Z5732 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2217,Z7517,Z2217,Z2217⟩,(R u109 (R u93 Z3151 93) 109),(R Z4515 u100 100)⟩,⟨⟨Z1383,Z6382,Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3491,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R (R Z5228 u79 79) u106 106),(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨Z1645,Z6666,Z1645,Z1645⟩,⟨(R u84 Z2667 84),(R (R Z7802 u64 64) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,(R Z7146 u104 104),Z1975,Z1975⟩,(R u113 Z2934 113),(R Z4231 u79 79)⟩,⟨⟨(R Z1198 u88 88),Z5812,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2243,(R Z7565 u64 64),Z2243,Z2243⟩,(R Z3234 u64 64),(R Z4556 u100 100)⟩,⟨⟨(R (R Z1434 u12 12) u20 20),(R Z6460 u88 88),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2482 u104 104),(R Z7710 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3550,(R Z4825 u72 72)⟩⟩,⟨⟨⟨Z369,(R Z5259 u79 79),Z369,Z369⟩,⟨Z1723,(R Z6971 u88 88),Z1723,Z1723⟩,⟨Z2776,Z7828,Z2776,Z2776⟩,Z3876⟩,⟨⟨(R u84 Z967 84),(R Z5601 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2046,Z7259,Z2046,Z2046⟩,(R u60 Z3005 60),Z4334⟩,⟨⟨(R Z1227 u20 20),(R Z6070 u104 104),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2314 109),(R (R Z7635 u88 88) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3305,(R Z4660 u106 106)⟩,⟨⟨(R u93 Z1484 93),Z6524,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),Z7737,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619,(R Z4845 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4874 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6576,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2554 113),Z7761,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3691⟩,⟨⟨(R u76 Z541 76),(R (R Z5294 u79 79) u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1824,(R Z7014 u104 104),Z1824,Z1824⟩,(R u103 Z2821 103),(R Z4008 u72 72)⟩,⟨⟨Z1108,(R Z5666 u100 100),Z1108,Z1108⟩,⟨Z2161,(R Z7372 u104 104),Z2161,Z2161⟩,(R u60 Z3068 60),Z4450⟩,⟨⟨Z1355,Z6350,Z1355,Z1355⟩,⟨(R u45 Z2335 45),(R (R Z7665 u88 88) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3413,(R (R Z4772 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5208 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1569 29),(R (R Z6628 u64 64) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),(R Z7781 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩,⟨⟨(R Z750 u13 13),Z5434,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1937,(R Z7107 u88 88),Z1937,Z1937⟩,(R Z2866 u64 64),(R Z4199 u79 79)⟩,⟨⟨Z1149,(R Z5757 u100 100),Z1149,Z1149⟩,⟨Z2224,(R Z7531 u104 104),Z2224,Z2224⟩,(R Z3182 u64 64),(R Z4527 u106 106)⟩,⟨⟨Z1404,Z6410,Z1404,Z1404⟩,⟨(R u109 Z2409 109),Z7691,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3500,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨Z317,(R (R Z5237 u79 79) u100 100),Z317,Z317⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6688 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2731,(R (R Z7807 u64 64) u104 104),Z2731,Z2731⟩,Z3830⟩,⟨⟨(R Z905 u20 20),Z5505,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z2022 103),Z7152,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z2949 60),(R Z4239 u79 79)⟩,⟨⟨Z1205,(R Z5848 u106 106),Z1205,Z1205⟩,⟨(R u60 Z2250 60),(R Z7576 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3245,(R Z4583 u100 100)⟩,⟨⟨(R u84 Z1444 84),(R Z6472 u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7716,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3570,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5264 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1736,(R Z6977 u88 88),Z1736,Z1736⟩,⟨Z2781,Z7840,Z2781,Z2781⟩,Z3880⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5613 u100 100),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z2050,Z7285,Z2050,Z2050⟩,Z3044,Z4354⟩,⟨⟨(R u93 Z1281 93),Z6086,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z7639 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3312 u124 124),(R Z4671 u106 106)⟩,⟨⟨(R u93 Z1488 93),Z6536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),(R Z7741 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639,(R Z4850 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4885 u72 72) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1528 93),Z6592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),(R Z7769 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z5299 u79 79),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1832,Z7020,Z1832,Z1832⟩,(R u103 Z2832 103),(R Z4028 u72 72)⟩,⟨⟨Z1118,(R Z5689 u106 106),Z1118,Z1118⟩,⟨Z2198,Z7381,Z2198,Z2198⟩,(R (R u60 Z3075 60) u64 64),Z4463⟩,⟨⟨Z1360,Z6362,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7670 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3455,(R (R (R Z4777 u72 72) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z5213 u79 79),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1590 93),Z6640,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z7789,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩,⟨⟨(R u16 Z785 16),Z5455,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1946,Z7121,Z1946,Z1946⟩,Z2877,(R Z4210 u79 79)⟩,⟨⟨Z1161,(R Z5779 u100 100),Z1161,Z1161⟩,⟨Z2235,(R Z7541 u104 104),Z2235,Z2235⟩,Z3199,Z4535⟩,⟨⟨Z1408,Z6428,Z1408,Z1408⟩,⟨(R u109 Z2420 109),Z7698,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3506,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u72 72) u79 79),(R Z5243 u79 79),(R (R (R Z347 u67 67) u72 72) u79 79),(R (R (R Z347 u67 67) u72 72) u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6712 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R Z7812 u104 104),Z2750,Z2750⟩,Z3859⟩,⟨⟨(R u84 Z922 84),(R Z5532 u100 100),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7165,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2965,(R Z4248 u79 79)⟩,⟨⟨Z1215,Z6034,Z1215,Z1215⟩,⟨(R u60 Z2259 60),Z7598,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3261,Z4607⟩,⟨⟨(R u76 Z1451 76),(R (R Z6492 u64 64) u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2505 49),Z7725,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3578,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u14 Z466 14),(R (R (R Z5270 u79 79) u100 100) u106 106),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6985,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2785,Z7846,Z2785,Z2785⟩,Z3884⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5633 u106 106),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u45 Z2084 45),(R Z7334 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3048 u124 124),Z4366⟩,⟨⟨Z1304,Z6130,Z1304,Z1304⟩,⟨(R u109 Z2322 109),(R (R Z7644 u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3316 u124 124),Z4702⟩,⟨⟨(R u93 Z1492 93),Z6544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z7745 u104 104),Z2522,Z2522⟩,Z3647,(R Z4855 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4890 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1535 93),(R Z6602 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2588 49),(R Z7773 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3718⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z5305 u79 79),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R Z1894 u39 39),(R Z7036 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2844,(R Z4036 u72 72)⟩,⟨⟨Z1140,Z5707,Z1140,Z1140⟩,⟨Z2209,(R (R Z7504 u88 88) u104 104),Z2209,Z2209⟩,(R u45 (R u29 Z3124 29) 45),Z4494⟩,⟨⟨Z1370,(R Z6372 u104 104),Z1370,Z1370⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z7680 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3462,(R (R Z4782 u72 72) u79 79)⟩⟩,⟨⟨⟨Z283,(R Z5218 u79 79),Z283,Z283⟩,⟨Z1606,Z6654,Z1606,Z1606⟩,⟨(R u60 Z2639 60),(R Z7798 u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3813⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z5468 u100 100),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1971 u104 104),(R Z7129 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2916,(R (R Z4215 u79 79) u100 100)⟩,⟨⟨Z1193,(R Z5785 u100 100),Z1193,Z1193⟩,⟨Z2239,(R (R Z7545 u64 64) u104 104),Z2239,Z2239⟩,Z3209,Z4547⟩,⟨⟨Z1413,(R Z6450 u88 88),Z1413,Z1413⟩,⟨(R u16 Z2453 16),(R Z7706 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3540,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R u16 Z362 16),(R Z5252 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6951 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2769,Z7820,Z2769,Z2769⟩,Z3868⟩,⟨⟨Z953,(R Z5546 u100 100),Z953,Z953⟩,⟨Z2042,Z7248,Z2042,Z2042⟩,(R (R Z2996 u106 106) u124 124),Z4316⟩,⟨⟨(R Z1222 u20 20),Z6058,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u45 Z2303 45),(R Z7609 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3298,Z4619⟩,⟨⟨(R u29 Z1470 29),Z6508,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2509 113),(R Z7733 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u76 Z488 76),(R (R Z5275 u79 79) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1789,Z6994,Z1789,Z1789⟩,Z2802,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R u29 Z1056 29),Z5639,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2128 109),Z7353,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3054 60),Z4388⟩,⟨⟨Z1321,Z6148,Z1321,Z1321⟩,⟨(R u109 Z2326 109),(R (R Z7652 u88 88) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328,Z4715⟩,⟨⟨(R u93 Z1497 93),Z6560,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),Z7749,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654,(R (R Z4862 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4869 u72 72) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1505 29),(R Z6570 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),Z7754,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩,⟨⟨(R Z534 u12 12),(R Z5283 u79 79),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1820,(R Z7011 u104 104),Z1820,Z1820⟩,(R u103 Z2816 103),(R Z3998 u72 72)⟩,⟨⟨Z1095,Z5657,Z1095,Z1095⟩,⟨Z2157,Z7364,Z2157,Z2157⟩,(R u60 Z3062 60),Z4418⟩,⟨⟨Z1330,Z6212,Z1330,Z1330⟩,⟨(R u45 Z2332 45),(R (R Z7662 u88 88) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382,(R (R Z4769 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4897 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1566 29),(R Z6614 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z7778,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5427,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1924,(R Z7087 u104 104),Z1924,Z1924⟩,(R Z2862 u64 64),(R Z4194 u79 79)⟩,⟨⟨Z1146,(R Z5734 u106 106),Z1146,Z1146⟩,⟨Z2218,Z7522,Z2218,Z2218⟩,Z3158,(R Z4516 u100 100)⟩,⟨⟨Z1395,(R Z6400 u64 64),Z1395,Z1395⟩,⟨(R u45 Z2394 45),Z7688,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3495,(R Z4802 u72 72)⟩⟩,⟨⟨⟨Z300,(R Z5229 u79 79),Z300,Z300⟩,⟨(R (R Z1653 u80 80) u88 88),Z6668,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7803 u104 104),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5480,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1976 u104 104),(R Z7147 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2939 113),(R Z4234 u79 79)⟩,⟨⟨(R Z1199 u88 88),Z5813,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2244,(R Z7567 u88 88),Z2244,Z2244⟩,(R Z3235 u64 64),(R (R Z4563 u100 100) u106 106)⟩,⟨⟨Z1440,(R (R Z6462 u88 88) u104 104),Z1440,Z1440⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7711 u64 64) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3563,(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u16 Z373 16),(R (R Z5261 u79 79) u106 106),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1729,(R (R Z6974 u88 88) u104 104),Z1729,Z1729⟩,⟨Z2778,Z7830,Z2778,Z2778⟩,Z3877⟩,⟨⟨(R u84 Z969 84),Z5604,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2047,(R Z7266 u104 104),Z2047,Z2047⟩,(R u60 Z3006 60),Z4336⟩,⟨⟨Z1254,Z6078,Z1254,Z1254⟩,⟨(R u109 Z2315 109),(R Z7636 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3306,(R Z4666 u106 106)⟩,⟨⟨(R u93 Z1485 93),Z6528,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),Z7738,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4875 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1509 29),Z6578,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),Z7766,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3694⟩,⟨⟨(R u76 Z542 76),(R (R Z5296 u79 79) u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1826,(R (R Z7015 u64 64) u104 104),Z1826,Z1826⟩,Z2822,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z1111,(R Z5667 u100 100),Z1111,Z1111⟩,⟨Z2162,(R Z7374 u104 104),Z2162,Z2162⟩,(R u60 Z3072 60),Z4451⟩,⟨⟨Z1356,(R Z6354 u88 88),Z1356,Z1356⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3427,(R (R Z4773 u72 72) u79 79)⟩⟩,⟨⟨⟨Z244,(R Z5209 u79 79),Z244,Z244⟩,⟨(R u93 Z1580 93),Z6630,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z7782,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z5439,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1940,(R (R Z7110 u88 88) u104 104),Z1940,Z1940⟩,Z2867,(R Z4203 u79 79)⟩,⟨⟨Z1154,(R (R Z5769 u100 100) u106 106),Z1154,Z1154⟩,⟨Z2225,Z7532,Z2225,Z2225⟩,Z3183,(R Z4528 u106 106)⟩,⟨⟨Z1405,(R Z6418 u104 104),Z1405,Z1405⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7692,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3501,(R Z4808 u72 72)⟩⟩,⟨⟨⟨(R Z323 u39 39),(R (R Z5240 u79 79) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6700 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2734,(R Z7809 u104 104),Z2734,Z2734⟩,Z3840⟩,⟨⟨(R Z906 u20 20),Z5508,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z2023 103),Z7155,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z2958 60),(R Z4240 u79 79)⟩,⟨⟨Z1209,Z5856,Z1209,Z1209⟩,⟨Z2253,(R Z7589 u104 104),Z2253,Z2253⟩,Z3246,(R Z4587 u100 100)⟩,⟨⟨(R u76 Z1445 76),(R Z6474 u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7720,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3572,(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨Z455,(R Z5266 u79 79),Z455,Z455⟩,⟨Z1737,(R Z6979 u88 88),Z1737,Z1737⟩,⟨Z2782,(R Z7841 u64 64),Z2782,Z2782⟩,Z3881⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5621,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z2053 u39 39),(R Z7312 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3045,Z4356⟩,⟨⟨(R u93 Z1286 93),Z6114,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),(R Z7640 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3313 u124 124),Z4679⟩,⟨⟨(R u93 Z1489 93),(R Z6538 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R Z7742 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3641,(R (R Z4852 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4887 u72 72) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1530 93),Z6596,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),(R Z7770 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3712⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z5301 u79 79),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1835,Z7028,Z1835,Z1835⟩,(R u103 Z2833 103),(R Z4030 u72 72)⟩,⟨⟨Z1119,(R Z5691 u106 106),Z1119,Z1119⟩,⟨Z2199,Z7386,Z2199,Z2199⟩,(R (R u60 Z3078 60) u64 64),Z4466⟩,⟨⟨Z1362,Z6366,Z1362,Z1362⟩,⟨(R u109 Z2357 109),(R Z7671 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3456,(R (R Z4778 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z5215 u79 79) u106 106),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1592 93),Z6644,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),Z7794,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨(R u16 Z786 16),(R Z5457 u106 106),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1948,Z7122,Z1948,Z1948⟩,(R (R Z2889 u88 88) u104 104),(R Z4211 u79 79)⟩,⟨⟨Z1167,(R Z5781 u100 100),Z1167,Z1167⟩,⟨Z2236,(R Z7542 u104 104),Z2236,Z2236⟩,Z3205,Z4536⟩,⟨⟨Z1409,Z6430,Z1409,Z1409⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7699,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3528,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u16 Z355 16),(R Z5245 u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6889 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2754,(R Z7815 u104 104),Z2754,Z2754⟩,Z3860⟩,⟨⟨Z927,Z5536,Z927,Z927⟩,⟨(R (R u103 Z2027 103) u104 104),Z7170,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R Z2993 u106 106) u124 124),(R Z4250 u79 79)⟩,⟨⟨Z1216,Z6046,Z1216,Z1216⟩,⟨(R u76 Z2275 76),(R Z7605 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3263,Z4608⟩,⟨⟨(R u84 (R u76 Z1453 76) 84),Z6496,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u113 Z2506 113),Z7730,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u14 Z477 14),(R (R Z5271 u79 79) u100 100),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6987,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2786,(R Z7848 u64 64),Z2786,Z2786⟩,Z3885⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5634 u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z2089 45),(R (R Z7335 u88 88) u104 104),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z3049 u124 124),Z4370⟩,⟨⟨Z1307,(R Z6138 u104 104),Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R Z7645 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317,Z4703⟩,⟨⟨(R u93 Z1493 93),Z6546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z7746 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649,(R Z4857 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4892 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1553,(R Z6604 u104 104),Z1553,Z1553⟩,⟨(R u49 Z2589 49),(R Z7774 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3719⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z5306 u79 79),(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7041 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2847,(R Z4042 u72 72)⟩,⟨⟨(R Z1142 u88 88),(R Z5711 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2210,(R Z7505 u88 88),Z2210,Z2210⟩,(R u109 (R u93 Z3141 93) 109),Z4495⟩,⟨⟨Z1374,Z6376,Z1374,Z1374⟩,⟨Z2382,(R Z7683 u88 88),Z2382,Z2382⟩,Z3463,(R (R Z4783 u72 72) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z5220 u79 79),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u16 Z1623 16),Z6656,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u60 Z2645 60),(R Z7799 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3821⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5469 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1972 u104 104),Z7131,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2921 113),(R Z4219 u79 79)⟩,⟨⟨(R Z1195 u88 88),(R Z5798 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2240,Z7547,Z2240,Z2240⟩,Z3211,Z4548⟩,⟨⟨(R u60 Z1417 60),(R Z6452 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2456 u64 64),(R Z7707 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3545,(R Z4820 u72 72)⟩⟩,⟨⟨⟨Z363,(R Z5253 u79 79),Z363,Z363⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6952,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2773,Z7821,Z2773,Z2773⟩,Z3873⟩,⟨⟨(R Z957 u20 20),(R Z5547 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2043,(R Z7249 u104 104),Z2043,Z2043⟩,(R (R Z2998 u106 106) u124 124),Z4318⟩,⟨⟨(R Z1223 u20 20),Z6060,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2306 45),Z7625,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3299,(R Z4651 u106 106)⟩,⟨⟨(R u29 Z1474 29),Z6512,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),Z7734,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3594,(R (R Z4842 u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R (R Z5276 u79 79) u100 100),(R (R (R Z510 u66 66) u78 78) u106 106),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R Z1791 u39 39),(R Z7001 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2805,(R Z3990 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5643,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2133 u106 106),(R Z7354 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3055 60),(R Z4394 u106 106)⟩,⟨⟨Z1322,Z6150,Z1322,Z1322⟩,⟨(R u109 Z2328 109),(R Z7653 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3333,Z4716⟩,⟨⟨(R u93 Z1499 93),Z6562,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z7750,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3656,(R (R Z4863 u72 72) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19777 ok19777)
