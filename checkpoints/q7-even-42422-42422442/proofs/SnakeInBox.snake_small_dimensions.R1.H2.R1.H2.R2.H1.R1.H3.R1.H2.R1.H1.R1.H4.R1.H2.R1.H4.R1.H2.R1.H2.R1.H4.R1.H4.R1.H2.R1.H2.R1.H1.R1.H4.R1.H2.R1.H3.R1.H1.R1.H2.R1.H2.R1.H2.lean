import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s30853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408215) (lf 8781442895090918227990) (lf 155653)) (node (lf 7046897713) (lf 810734797835190288) (lf 7046897713) (lf 7046897713)) (node (lf 112713432342661) (lf 1008893186406088734) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 138004682096672) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 112155286855696) (lf 1099009158747635744) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 117656200593424) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 954858786970566702) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 1044936279022436408) (lf 16040902830) (lf 16040902830))) (node (node (lf 117110136316053) (lf 954852741804097566) (lf 9076861025044543668262) (lf 117110136316053)) (node (lf 65424767508503) (lf 105563317846080) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 8265105220901695832128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 6493893502061884063756) (lf 16577896633) (lf 16577896633))) (node (node (lf 86440483642843358226989070) (lf 918844280247222339) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575917) (lf 8265060165114212745244) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 828740405016592398) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 6125057700878335901710) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 891802890870751264) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1135001672419213328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 819749698637578284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707908) (lf 89620802109470) (lf 8707655926492527198244) (lf 918828892453707908)) (node (lf 35737416605713) (lf 783713206781984798) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920481182422974478) (lf 9298023803242437673012) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 892977) (lf 1062957274601717828) (lf 892977) (lf 892977))) (node (node (lf 100615582834835) (lf 1135001675037114412) (lf 9076861030542101807152) (lf 100615582834835)) (node (lf 135802505322663) (lf 117657945751638) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 1135017065716875336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852565098911132447113276) (lf 1044912086343483404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 53330676293663) (lf 963886874261880899) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980091053) (lf 7895981169550786134046) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 137998641659924) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 8781541969884674048014) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 891809487940616224) (lf 13221798021)) (node (lf 103915460010125) (lf 1135006070465789968) (lf 103915460010125) (lf 103915460010125)) (node (lf 663625) (lf 9298077842039919706156) (lf 663625) (lf 663625)) (node (lf 15906726059) (lf 1062940781927301158) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 10939990142) (lf 7674737337554715590692) (lf 26939175854093)) (node (lf 12148170899) (lf 954857689203769388) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 7379562420672666271798) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 1130537660177088582) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551489900678) (lf 918833290969448500) (lf 8707800059272789360708) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 1135030259856408672) (lf 614427) (lf 614427)) (node (lf 1024097) (lf 8707655913298387664908) (lf 1024097) (lf 1024097))) (node (node (lf 99517413499013) (lf 123158389571680) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 9297969747952281223198) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 1098963531162615828) (lf 827427) (lf 827427)) (node (lf 3359035) (lf 7674584206371291693076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 891803995751956615) (lf 10939990032) (lf 1071964470836232224) (lf 891803995751956615)) (node (lf 91277957943850287122169870) (lf 105561572507664) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 9297969756748374245422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 1044931880975925296) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013723795) (lf 963856087935901724) (lf 7674638259462424887334) (lf 12013723795)) (node (lf 101716973740197) (lf 963869286505037876) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933445) (lf 1008906380545622070) (lf 5704933445) (lf 5704933445)) (node (lf 139104664330421) (lf 1130537662458789992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 918839888039215168) (lf 9076861048134287851600) (lf 1286173)) (node (lf 1548467) (lf 7527091322972686172188) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 936825696562053132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 6493929531958414721038) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981061849222) (lf 138548666662928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115490054320) (lf 7822320294045380313118) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990819) (lf 1098963531296833558) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 828744798566613014) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 7305793441184017317910) (lf 1204357)) (node (lf 3154485291) (lf 954849988058529808) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 8264925065921484406828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 747687708499165220) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136398098436) (lf 117660831105040) (lf 6789149506826970382372) (lf 81000834017453136398098436)) (node (lf 35737416622125) (lf 711654513232298012) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 1008901982499110958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 1071957876786708536) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822122132367603810436) (lf 963857187447791646) (lf 8560118009296671146032) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 1135017067461705800) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 1008911878103760960) (lf 5839052823) (lf 5839052823)) (node (lf 135256306679992) (lf 666609712812425228) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 86441664369572064459407374) (lf 1135017070347386952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 8265096193911231774748) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 1130512367651176462) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 6494001589552452780046) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3457393) (lf 1071946878649925664) (lf 303109)) (node (lf 90673421238059478307602444) (lf 900815587817930768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 792724804284579878) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 105563317362752) (lf 7231952429390097743908) (lf 3154255887)) (node (lf 532529) (lf 900806797093830686) (lf 532529) (lf 532529)) (node (lf 6510223437) (lf 9298059832039456702516) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 1098986071620747332) (lf 7047094321) (lf 7047094321))) (node (node (lf 118208171548823) (lf 107213927465004) (lf 9002893914660080746552) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 6346391615862070296604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 9298122895628379537484) (lf 5839167561) (lf 5839167561)) (node (lf 1139548161054703804) (lf 6493992581253686394892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 53330676293649) (lf 116556688949315) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362592303) (lf 6641611579735509680158) (lf 4362592303) (lf 4362592303)) (node (lf 794705) (lf 792714906532446228) (lf 794705) (lf 794705)) (node (lf 3359023) (lf 8781695092272004923406) (lf 3359023) (lf 3359023)))) (node (node (node (lf 188423) (lf 3416479) (lf 1071953475719790624) (lf 188423)) (node (lf 8707655931444491223180) (lf 918834384642424848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 9298113870836938735660) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501005) (lf 1098969578946330662) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 711654507528044572) (lf 8560226089090658467876) (lf 2214731789)) (node (lf 8929043885775664726162) (lf 94568201568300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 7527172402059630149686) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 1130531063778312272) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268885140) (lf 1008913530995081268) (lf 9076861041537218084932) (lf 10268885140)) (node (lf 106115288703129) (lf 774704906270769180) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 137998104789004) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 8707691942095406694412) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 85772107743248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 7822239229252087496734) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 747682760361295894) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 8560036929110215540756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 107212987154448) (lf 1062958370958917664) (lf 598033)) (node (lf 105015240155303) (lf 1135017065582231568) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 9297978763947629002798) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 1071953478740197424) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 89620667678748) (lf 7674674288259443916838) (lf 46732801187861)) (node (lf 101716973625493) (lf 900819991233364022) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 8265042170506912530496) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 1130534364192292972) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 85837127663781805736280076) (lf 963875884313002048) (lf 9076870070726705397868) (lf 85837127663781805736280076)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 8559964868217642598414) (lf 3195149) (lf 3195149))) (node (node (lf 319525) (lf 783712100156669968) (lf 319525) (lf 319525)) (node (lf 680003) (lf 900806795349000222) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 96760244731931) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 1107967979624333334) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8560226081394077073430) (lf 1204359)) (node (lf 11745452171) (lf 86869874556944) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130500274499485732) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 138549404860432) (lf 8560036937906308562980) (lf 95118293049477)) (node (lf 3288719377) (lf 864776900563173404) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 8264961099116549947444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 1130538758749208632) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230220957885309060) (lf 89620801896478) (lf 8560172052492199690288) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 1008918476918358092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 918844283602698312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16376463544) (lf 8781316788803793485836) (lf 16376463544) (lf 16376463544))) (node (node (lf 999903581552459926) (lf 963882476215304259) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 9298122869240100470812) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 3440927) (lf 6789194530728616263694) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 891803990382395424) (lf 2483200005)) (node (lf 95119232770189) (lf 1008901980485435408) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028807) (lf 7527172396562072010796) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 882796796832153638) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 116559172534356) (lf 8781478931584518651940) (lf 783713206178758790)) (node (lf 105564995961004) (lf 1008893188150919198) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436416017) (lf 918833288486420532) (lf 5436416017) (lf 5436416017)) (node (lf 7986913395) (lf 1130517868967493702) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 1135002774548742190) (lf 9003074058645175894072) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7526983236581629083676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189121772027976) (lf 1135019264740130892) (lf 189121772027976) (lf 189121772027976)) (node (lf 8523800687) (lf 8781388846397831544844) (lf 8523800687) (lf 8523800687))) (node (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 7895990176750040891422) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 891797948303196180) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522863) (lf 675621310113693716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 936849882931986464) (lf 4764917767)) (node (lf 1433647) (lf 1135007169977434128) (lf 1433647) (lf 1433647)) (node (lf 114362699792580) (lf 9298167914032467279916) (lf 114362699792580) (lf 114362699792580)) (node (lf 110016824868412175078228012) (lf 828759098861748272) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5436088337) (lf 819740898585133084) (lf 9076734923155465437220) (lf 5436088337)) (node (lf 29140480991253) (lf 954858788715397166) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 9298077847537477845046) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 1130534362313244752) (lf 16443662517) (lf 16443662517))) (node (node (lf 12349284500) (lf 900819985864613942) (lf 9076843028238220197958) (lf 12349284500)) (node (lf 864792845495992472) (lf 9297942725255005323292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 792718755963994124) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675))) (node (node (lf 3691372583) (lf 98966247473168) (lf 3691372583) (lf 3691372583)) (node (lf 96716463925156082222497824) (lf 7379562407478526738462) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925351) (lf 1130504671606538262) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 6789194534027151147028) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476770955) (lf 95668450738192) (lf 1071971067906097184) (lf 11476770955)) (node (lf 131403519221903) (lf 1135019264605519888) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 864786794422992942) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1040495) (lf 1107982275759226928) (lf 1040495) (lf 1040495))) (node (node (lf 86321931657363) (lf 810737553727979550) (lf 9002839861568947552294) (lf 86321931657363)) (node (lf 134702322458773) (lf 1135007171857055798) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 7896125303430559924288) (lf 134704470319253) (lf 134704470319253)) (node (lf 113039213249465437307715638) (lf 1130538762238869612) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 846763051944411276) (lf 1008913531800387648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 864776898818342940) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1107970729880502284) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 792711602964267022) (lf 3408145) (lf 3408145))) (node (node (lf 7046832167) (lf 918820090991050768) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 918821193858514974) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 138001057775648) (lf 7315693637) (lf 7315693637)) (node (lf 3539277) (lf 7674584207470803320854) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 9076897045045469675542) (lf 1335435)) (node (lf 59926403964965) (lf 918828887084204048) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 7379517379178834346028) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663))) (node (node (lf 918820095354028164) (lf 8456265744) (lf 7231916400593078714404) (lf 918820095354028164)) (node (lf 3288719377) (lf 963856092365504540) (lf 3288719377) (lf 3288719377)) (node (lf 7449698375) (lf 7527136372163099492404) (lf 7449698375) (lf 7449698375)) (node (lf 893033) (lf 936856482887630916) (lf 893033) (lf 893033))) (node (node (lf 10256777031044682629126) (lf 864785697394393132) (lf 8560226095687728234544) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 1008922874964869204) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 9298122893429356281928) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 792710503452639244) (lf 2056435) (lf 2056435))) (node (node (lf 35736342749213) (lf 112161125810252) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685058221) (lf 1134992876461064220) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 8781442890692871716878) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3277175) (lf 1071947978161569824) (lf 11074117765)) (node (lf 97318390243469) (lf 918833285130780688) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 900814491930394668) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542600) (lf 936839992360697894) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95668115988614) (lf 123158389784672) (lf 7674728330355460833316) (lf 95668115988614)) (node (lf 12886352044) (lf 810742501127651372) (lf 12886352044) (lf 12886352044)) (node (lf 5436448841) (lf 963869284760207412) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1130533262130511942) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 819754099167117364) (lf 8707755023276515573828) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 711654511487467548) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1008922873220038740) (lf 761931) (lf 761931)) (node (lf 8523849793) (lf 8560036924712169029644) (lf 8523849793) (lf 8523849793))) (node (node (lf 1466531) (lf 117660831432790) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 7084360459103108497438) (lf 8523341855) (lf 8523341855)) (node (lf 15101313232) (lf 1130531059751780372) (lf 15101313232) (lf 15101313232)) (node (lf 3359031) (lf 1044916484389994516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1107986671322202144) (lf 13355835527)) (node (lf 61026049777679) (lf 954868679756480528) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557309112516) (lf 7084360467899201519662) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127590605) (lf 891809493645049904) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 9003074047650059616292) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 95667713196078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 954863185017077814) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 1130533264412213352) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286299) (lf 1135007169977540662) (lf 8707908152260916215888) (lf 1286299)) (node (lf 1007679) (lf 8264952078723155656732) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 882790748511567884) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 8781713105571002810380) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298439) (lf 112160387203088) (lf 127005875298439) (lf 127005875298439)) (node (lf 869299194305118384) (lf 8265006123018195828766) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 9076843000750429503508) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 105557613084688) (lf 1071984262045827104) (lf 1155085)) (node (lf 7010555477762724118670) (lf 1135023662652096528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 900815591442022446) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935654) (lf 891813891691561016) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516339658901) (lf 878307491057238046) (lf 8781541983078813581350) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 954868684320047168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 7896161332227578953792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 1130538762373087342) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 105564056043584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 9298059818845317169180) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 1044913185855111182) (lf 3277077) (lf 3277077))) (node (node (lf 466981) (lf 1134992876326060048) (lf 466981) (lf 466981)) (node (lf 97926681079912863791333380) (lf 954849990877544478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 127553751547936) (lf 16443580645) (lf 16443580645)) (node (lf 3490127) (lf 8560036930209727168534) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 9076590800270807924758) (lf 77978150488493595035746308)) (node (lf 860209) (lf 864777994168942608) (lf 860209) (lf 860209)) (node (lf 125908377247941) (lf 1134993975972691998) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 134150821412896) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 112163272884240) (lf 1108016358136594464) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1135030259721961488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 9298122879135705120814) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1130531062167699512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 9076870032243798425638) (lf 117110136348821)) (node (lf 30239992635415) (lf 954873082366558280) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 9298122889031309770816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577798329) (lf 7674485122781442850828) (lf 16577798329) (lf 16577798329))) (node (node (lf 86441664234464075638292494) (lf 918844288233209928) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362575901) (lf 9298077833243826683932) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 6493992582353198022670) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3285391) (lf 936838887815544864) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 94566456066064) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 7379562415175108132908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 1071946881670430756) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 86871619690526) (lf 8781442902787499622436) (lf 1171471)) (node (lf 4362477613) (lf 810734804546256926) (lf 4362477613) (lf 4362477613)) (node (lf 12322920488879407054862) (lf 864790092957876276) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315529777) (lf 1130533261996294212) (lf 7315529777) (lf 7315529777))) (node (node (lf 118207768879251) (lf 1135014320024813612) (lf 7305793459875714990136) (lf 118207768879251)) (node (lf 135802505322647) (lf 1135030261601239136) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 8265096220299510841420) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664527069) (lf 1062926485121400844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342732817) (lf 963886881576763476) (lf 35736342732817) (lf 35736342732817)) (node (lf 16980091037) (lf 8264916051025648255006) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 738675560972320788) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 9076689875064563744782) (lf 3440941) (lf 3440941)))) (node (node (node (lf 882795696851353733) (lf 3219847) (lf 936845484885409824) (lf 882795696851353733)) (node (lf 130303739076749) (lf 98964502642704) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047094345) (lf 918828890439909420) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819))) (node (node (lf 2214731791) (lf 10201579587) (lf 8560181053094384680996) (lf 2214731791)) (node (lf 16308936883) (lf 963864888458526764) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 8265006136212335362102) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1107994370387132486) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 8707908145663846449220) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 7895981168451274506268) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 698136016963354636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024065) (lf 8781442889593360089100) (lf 1024065) (lf 1024065))) (node (node (lf 125906229502117) (lf 138549404876924) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 810734802801426462) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 1107970730417373204) (lf 942183) (lf 942183)) (node (lf 3391803) (lf 8707601874500905631764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 139271) (lf 89620666875920) (lf 1107993268392067104) (lf 139271)) (node (lf 91277957943850287122137102) (lf 918844280247222288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 810743598894448686) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 1130531061630828592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1008905282778824756) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433477) (lf 1135007170112225334) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 1108013062084804712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 18143888187405) (lf 918839882200670272) (lf 8781713156148537688168) (lf 18143888187405)) (node (lf 1548459) (lf 8264961085922410414108) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1130517865075179532) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 6789077437138304417806) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 10201579536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1107970730551590934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 891795194289324054) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 9076680872263355498518) (lf 1335429)) (node (lf 11745468587) (lf 963857187447488528) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 783720901618548780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 123156241842192) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 26941189365777) (lf 774704908015599644) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707800064226900869260) (lf 1135002772065714222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 1130534360702631992) (lf 7449976881) (lf 7449976881))) (node (node (lf 7822230220957885309074) (lf 1134996726899245086) (lf 8707691961886615994416) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 109961364357192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667543) (lf 1135012667670364224) (lf 7986667543) (lf 7986667543)) (node (lf 16510779576) (lf 6051198665889813790732) (lf 16510779576) (lf 16510779576))) (node (node (lf 105014031999119) (lf 109959619084355) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 9298113862040845713436) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 936833944174329870) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 6789149494732342476814) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3482023) (lf 1107975676205760544) (lf 565253)) (node (lf 97318390292645) (lf 918829986595848208) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 8265006130714777223212) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 1130500274633703462) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 109961363914819) (lf 7674674287159932289060) (lf 3154370575)) (node (lf 401425) (lf 918821195603345438) (lf 401425) (lf 401425)) (node (lf 663629) (lf 900818889976905780) (lf 663629) (lf 663629)) (node (lf 663601) (lf 1107993270875504708) (lf 663601) (lf 663601))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 9076689898154307928120) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 6420178592157042720796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 963882478899740748) (lf 6510272585) (lf 6510272585)) (node (lf 1139548161054572732) (lf 7231862344203410636812) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 303139) (lf 116561319805012) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 7084333437505344225310) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 1130500273425743892) (lf 6510223393) (lf 6510223393)) (node (lf 3408175) (lf 8781713106670514438158) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3441021) (lf 1098975073886666784) (lf 319495)) (node (lf 8707709976289488486540) (lf 954863182198259728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 954857687458938924) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389500973) (lf 1130537658029604902) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 878288799225069596) (lf 8707800041680603316260) (lf 3288473613)) (node (lf 1482805) (lf 864786796167823406) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 8265042165009354391606) (lf 14027423944) (lf 14027423944)) (node (lf 13724936101521842143284) (lf 1062963871671484496) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101165338640532) (lf 98966986276916) (lf 8560226107782356140102) (lf 101165338640532)) (node (lf 12953526453) (lf 7379481341585722294300) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 8781478918390379118604) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682161262724) (lf 86871619387408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 8264961087021922041886) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 792718756635082774) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 8707610881700160389140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989885118201860) (lf 94568939094032) (lf 1071965570347876384) (lf 1188989885118201860)) (node (lf 97318524477583) (lf 109959619084304) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 7896071250339426730030) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 1130534360165761072) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182981059645553156114) (lf 85770363232284) (lf 8560118003799113007142) (lf 10182981059645553156114)) (node (lf 134702591025317) (lf 918834389742878774) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 9298059838636526469184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386258998) (lf 1099008061853302892) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663780156267462668) (lf 963875879145463872) (lf 9076897092324469669996) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 7896071240443822080028) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1071941932861472780) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 9076473702282449567758) (lf 3244301) (lf 3244301))) (node (node (lf 7046750245) (lf 819740897712504848) (lf 7046750245) (lf 7046750245)) (node (lf 1614019) (lf 7822338308443889827870) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 96767425511456) (lf 7047258181) (lf 7047258181)) (node (lf 3440973) (lf 6125057705276382412822) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 8707908120375079010326) (lf 1335431)) (node (lf 15772016811) (lf 783720896249823248) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 8264952087519248678956) (lf 5839069255) (lf 5839069255)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093893) (lf 138546787147792) (lf 8707610890496253411364) (lf 112710479093893)) (node (lf 401455) (lf 900805697582202908) (lf 401455) (lf 401455)) (node (lf 7449747527) (lf 9297978767246163886132) (lf 7449747527) (lf 7449747527)) (node (lf 909393) (lf 891820488761327684) (lf 909393) (lf 909393))) (node (node (lf 1237015) (lf 86869874860062) (lf 8707746005082144538672) (lf 1237015)) (node (lf 101717107957927) (lf 1135019266484961356) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 8265096218100487585864) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 8781325796003048243212) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459918) (lf 963882483530252364) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 963856090620674076) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1071934784021946382) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 7674638246268285353998) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3162487) (lf 936839987327189024) (lf 4630683653)) (node (lf 130303739125925) (lf 1135002771930857488) (lf 130303739125925) (lf 130303739125925)) (node (lf 598087) (lf 7896107278036934131756) (lf 598087) (lf 598087)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841))) (node (node (lf 86871016292486) (lf 116558433779779) (lf 9002839860469435924516) (lf 86871016292486)) (node (lf 11879694508) (lf 1134993977717522462) (lf 11879694508) (lf 11879694508)) (node (lf 794705) (lf 8265096207105371308084) (lf 794705) (lf 794705)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 1135014320159031342) (lf 9076861034940148318264) (lf 118208171532435)) (node (lf 1515577) (lf 7822131141761518780444) (lf 1515577) (lf 1515577)) (node (lf 189122443133000) (lf 9298122900026426048596) (lf 189122443133000) (lf 189122443133000)) (node (lf 115457101795695841518534718) (lf 9002749775282748817420) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 117656200593443) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 8264925058224903012382) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 1130512368053829652) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 747678904554356756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1044936275599491104) (lf 4765048839)) (node (lf 26941189316623) (lf 100064014286864) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747652) (lf 1008900882987483180) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639757) (lf 1130504673351368752) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5436219409) (lf 864780749122306076) (lf 8707908128071660404772) (lf 5436219409)) (node (lf 31339638464533) (lf 963865987970154542) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 918834387998048310) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 1130537660848177232) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 918834384642531382) (lf 9076861042636729712710) (lf 1269787)) (node (lf 516157) (lf 783712105525526556) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 792710508485935116) (lf 2056415) (lf 2056415)) (node (lf 3285391) (lf 8707800028486463782924) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952352403462) (lf 100065759117328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 7527136360068471586846) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 882790749182656534) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 8781442893991406600212) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624254603) (lf 107214061027344) (lf 1098992666072973344) (lf 13624254603)) (node (lf 96218744414351) (lf 112158642372624) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 7896107279136445759534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 1130538758212337712) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516071190675) (lf 819744752982736926) (lf 7305793449980110340134) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 100065759707190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 8265060184905422045248) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1099009161364930670) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 1135012670153392192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 7527172387765978988572) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 698139315632504846) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 828740400520101902) (lf 3457297) (lf 3457297))) (node (node (lf 466983) (lf 954848888546885648) (lf 466983) (lf 466983)) (node (lf 1613893) (lf 7896161313535881281566) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 107756703186971) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 8560027923010472411158) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 747687700647411744) (lf 1597579)) (node (lf 26941055082509) (lf 954857684640038928) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 7527091331768779194412) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 936838892849070116) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 13087260688) (lf 7305703376888051138596) (lf 918828891447050372)) (node (lf 4362477613) (lf 1008892088639291420) (lf 4362477613) (lf 4362477613)) (node (lf 7449665551) (lf 7822284277342989189172) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 1130517868833275972) (lf 7315726417) (lf 7315726417))) (node (node (lf 10256777044238822162438) (lf 918828892922937388) (lf 8707800048277673082928) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 1135023664531472468) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 963880279876485192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 828739301008474124) (lf 2056427) (lf 2056427))) (node (node (lf 53328528793629) (lf 112158642372675) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058205) (lf 7084324430306089467934) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 1098963530759962638) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 7305739393590442262542) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3309943) (lf 1107976775717404704) (lf 13221601413)) (node (lf 130304007577765) (lf 954862082686615568) (lf 130304007577765) (lf 130304007577765)) (node (lf 598085) (lf 7822338316140471222316) (lf 598085) (lf 598085)) (node (lf 1925227) (lf 1130517866820010022) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 138549405089916) (lf 8560172045895129923620) (lf 783713206178758790)) (node (lf 1466419) (lf 864785696656195628) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 9298167918430513791028) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 864790095440904244) (lf 8781541999571487998020) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 6715389547731715719196) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 1135023662786642004) (lf 1007709) (lf 1007709)) (node (lf 1040481) (lf 6789194529629104635916) (lf 1040481) (lf 1040481))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7379508364282998194206) (lf 12953575607) (lf 12953575607)) (node (lf 15101296848) (lf 1062934734143586324) (lf 15101296848) (lf 15101296848)) (node (lf 3408183) (lf 1071938082556870676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 891820483057057824) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 963875879145439248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 630859) (lf 7527082325669036064814) (lf 630859) (lf 630859)) (node (lf 139104127590573) (lf 1130512369932877872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 918820090991370268) (lf 9076861023945032040484) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 864790094702706740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9298122883533751631926) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 1071984265065775208) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302683) (lf 100066497904694) (lf 8781695128555888640080) (lf 1302683)) (node (lf 417835) (lf 810733703289798684) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 891797947766325260) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 9076861010750892507148) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 116558433779728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115624304824) (lf 9298023791147809767454) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1062934734277804054) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 8781713109969049321492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957888523) (lf 107215269134352) (lf 1108013059601661984) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 116556688949264) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 8265060175009817395246) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407344877742) (lf 1130512370469748792) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525703317) (lf 900806791725080606) (lf 8560226090190170095654) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 963875883574804544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 8265096213702441074752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 1108019659154571380) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 105561572532288) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 900805695837372444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 747682759824424974) (lf 16980386013) (lf 16980386013)) (node (lf 3162391) (lf 1062927584633028622) (lf 3162391) (lf 3162391))) (node (node (lf 7046897701) (lf 85770362912784) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115941660810297348) (lf 9298122870339612098590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 138004279394336) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 7305703369191469744150) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1106053) (lf 3178841) (lf 7305739397988488773654) (lf 1106053)) (node (lf 860217) (lf 900806791724777488) (lf 860217) (lf 860217)) (node (lf 117111747289221) (lf 7084333445201925619756) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 135250333057056) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000833945388945089052676) (lf 116559171977232) (lf 1108019656671526944) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 123153758814224) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 963865986225324078) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976937) (lf 1062950677531951160) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136283269) (lf 963857187447529502) (lf 7305739412282139934768) (lf 117110136283269)) (node (lf 65424633258023) (lf 963880281621315656) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 963875881829974080) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 8707502790911056789516) (lf 16443580601) (lf 16443580601))) (node (node (lf 86441664369572614550798358) (lf 954873077803057219) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 918820094346887196) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 7674584203072756809742) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3375473) (lf 1044925280483049504) (lf 106501)) (node (lf 90673421184014633310388236) (lf 810743593928343568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 7527136367765052981292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1098968479434702884) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 94568939978796) (lf 9002803831672416895012) (lf 25840603766799)) (node (lf 3288702993) (lf 819742003801014302) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879407022094) (lf 7527172400960118521908) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 860241) (lf 1071964473856475204) (lf 860241) (lf 860241))) (node (node (lf 87421443301511) (lf 94568939765804) (lf 7674728341350577111096) (lf 87421443301511)) (node (lf 135801968320663) (lf 123155503890528) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 954875279644983372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 1071933684510359564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53328528777233) (lf 1135023662652096579) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 9297933719155262193694) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 747682760227078164) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 8781587005880947834894) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1044931877552914464) (lf 1105927)) (node (lf 6936768500368374268044) (lf 864791188308672528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 860233) (lf 7896161321232462676012) (lf 860233) (lf 860233)) (node (lf 9224444023324234301610) (lf 1071947981182058534) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473615) (lf 13087473790) (lf 8781541981979301953572) (lf 3288473615)) (node (lf 12282388627) (lf 1008900884732313644) (lf 12282388627) (lf 12282388627)) (node (lf 6510223377) (lf 9298023804341949300790) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798484) (lf 1130538759688732742) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715094462613) (lf 963869287243235380) (lf 8781695121958818873412) (lf 101715094462613)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 698139315498287116) (lf 1827037) (lf 1827037)) (node (lf 8389402689) (lf 9002803818478277361676) (lf 8389402689) (lf 8389402689))) (node (node (lf 810742502000967812) (lf 138546921832515) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 7084369466302363254814) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 85222217744406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473723) (lf 8781388850795878055956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139269) (lf 107212852920336) (lf 936857579513495584) (lf 139269)) (node (lf 97318524510375) (lf 963880277192015888) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 7379517380278345973806) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 1062946279485440048) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 9076590809066900946982) (lf 1220629)) (node (lf 134702322573461) (lf 1135006072345428020) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704818709) (lf 7527172407557188288576) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1130538761970434152) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 954868685058244672) (lf 9076861061328427384936) (lf 85835946946058649289785356)) (node (lf 1548443) (lf 7379562406379015110684) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 7305586271203111387150) (lf 3260681) (lf 3260681))) (node (node (lf 3288653861) (lf 711654505045000208) (lf 3288653861) (lf 3288653861)) (node (lf 581699) (lf 8265042151815214858270) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 90170355646496) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 1044917583901622294) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 8560181045397803286550) (lf 1597573)) (node (lf 11611234443) (lf 1008893184392282128) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 792723697592205339) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 123151745310736) (lf 7305658340891777351716) (lf 112710479093899)) (node (lf 3288719405) (lf 783712107270357020) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 7084369478396991160372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909417) (lf 1130537659237564472) (lf 909417) (lf 909417))) (node (node (lf 7822230218758660702340) (lf 1134993975838007326) (lf 9076626843361478115376) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 954875281389813836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 7822338331533634011208) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306679992) (lf 6124985642184786214924) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 855771350710796430) (lf 109964250038344) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107757) (lf 954848891365916700) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1044920335231418382) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 8560036925811680657422) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 792724797103849504) (lf 1409392645)) (node (lf 97318390292621) (lf 954858784151683088) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899528773) (lf 9298023798844391161900) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 828753601303609382) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 112161126023244) (lf 8560118002699601379364) (lf 96217938911371)) (node (lf 4362477585) (lf 954849992622374942) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 8265060178308352278580) (lf 5436448785) (lf 5436448785)) (node (lf 13577299093589848621104) (lf 1130538759554515012) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 118207768879239) (lf 918841538044854318) (lf 8707908139066776682552) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 7084261378811794538524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 9298167931624653324364) (lf 6510256201) (lf 6510256201)) (node (lf 1139548160517701820) (lf 7674584201973245181964) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 7379481342685233922078) (lf 8523358271) (lf 8523358271)) (node (lf 794657) (lf 828747553519894548) (lf 794657) (lf 794657)) (node (lf 3457327) (lf 9076861011850404134926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3473789) (lf 1107982273275625504) (lf 581639)) (node (lf 8707709974640019669132) (lf 963870381587218448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 9298122878036193493036) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 1107976778201088038) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 878296495806578716) (lf 8781587017975575740452) (lf 5435957261)) (node (lf 31339638579237) (lf 900815593186852910) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097868) (lf 9298059833138968330294) (lf 15034097868) (lf 15034097868)) (node (lf 16980549875) (lf 1130533262801600592) (lf 16980549875) (lf 16980549875))) (node (node (lf 101165338640532) (lf 98964502765620) (lf 9076734941847163109446) (lf 101165338640532)) (node (lf 12416622745) (lf 7895990175650529263644) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 9076626823570268815372) (lf 3219847) (lf 3219847))) (node (node (lf 8412526040113556504708) (lf 94568200896528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543137) (lf 9297978755151535980574) (lf 4362543137) (lf 4362543137)) (node (lf 1876163) (lf 1130500273559961622) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 8781397857995132813332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 94562496643088) (lf 1107994367903711264) (lf 1006739467)) (node (lf 131403519221927) (lf 954875276826345488) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 8265006131814288850990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1098975076504469552) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 107212853723164) (lf 8707691956389057855526) (lf 10182981059645083369476)) (node (lf 134702591025301) (lf 954863186761908278) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 900825487046672448) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 1130537662727225452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 8265006121918684200988) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 3260685) (lf 738668406630514702) (lf 3260685) (lf 3260685))) (node (node (lf 3825606695) (lf 864776894657298448) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 8265060166213724373022) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 96765278027808) (lf 7047258149) (lf 7047258149)) (node (lf 3457357) (lf 6493992586751244533782) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 9076843001849941131286) (lf 1597575)) (node (lf 8633859947400709554314) (lf 864785690750451728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 9297969755648862617644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 882795697320525860) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 138551552344080) (lf 9002758795676143108132) (lf 112711552966797)) (node (lf 35737416622097) (lf 918820096091717660) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436399631) (lf 819754096684089396) (lf 5436399631) (lf 5436399631)) (node (lf 909361) (lf 1130512371275055172) (lf 909361) (lf 909361))) (node (node (lf 30238650327059) (lf 107212987940894) (lf 8560181059691454447664) (lf 30238650327059)) (node (lf 101717107957911) (lf 112160387612748) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 9298113886230101524552) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 738667307118886924) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 1135019264605519939) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 9298167905236374257692) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 1071941932995690510) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 8560081961807954444302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3211639) (lf 1044926379994693664) (lf 4630814725)) (node (lf 130303739125901) (lf 95665967710224) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028807) (lf 8265042159511796252716) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 891803996086911014) (lf 15638257865) (lf 15638257865))) (node (node (lf 95667109314694) (lf 116561320018004) (lf 9076626836764408348708) (lf 95667109314694)) (node (lf 105564995961004) (lf 86871620173854) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223377) (lf 954862085505450036) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 1130531063107223622) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 95668451393582) (lf 9076870042139403075640) (lf 100615985488007)) (node (lf 35737953558581) (lf 7895918118056491204636) (lf 35737953558581) (lf 35737953558581)) (node (lf 189122443116616) (lf 963886876946251860) (lf 189122443116616) (lf 189122443116616)) (node (lf 1040509) (lf 9076536751577721241612) (lf 1040509) (lf 1040509))) (node (node (lf 1368227) (lf 117658683949142) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 9297942726354516951070) (lf 4228243487) (lf 4228243487)) (node (lf 15101313244) (lf 1130517865612050452) (lf 15101313244) (lf 15101313244)) (node (lf 3424565) (lf 792714901499150356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 1062950674377408544) (lf 10134610055)) (node (lf 61026184060967) (lf 900825483422728208) (lf 61026184060967) (lf 61026184060967)) (node (lf 127556839325892) (lf 1135001672554086444) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639725) (lf 882802294390292528) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82209907429036952849072140) (lf 864776894858919964) (lf 9076843009546522525732) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 1008901984243941422) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 8265096208204882935862) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1130538760359821392) (lf 16980549845) (lf 16980549845))) (node (node (lf 237595) (lf 954863182198366262) (lf 9076870049835984470086) (lf 237595)) (node (lf 499755) (lf 7084360458003596869660) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 828747552983023628) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 8707908114877520871436) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 105563317338128) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115557171377) (lf 7822284265248361283614) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 891797948437413910) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 8560172037099036901396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476787339) (lf 98966985670672) (lf 1107999865461932064) (lf 11476787339)) (node (lf 131403384938639) (lf 963886874261880848) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 8265042160611307880494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909359) (lf 882806692436803640) (lf 909359) (lf 909359))) (node (node (lf 117108257235091) (lf 864780749256523806) (lf 8707745999584586399782) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 900825488791502912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 9298077853035035983936) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1130537662861443182) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873428) (lf 1135012667535679552) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 7896107269240841109532) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 698140415144149006) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 891790796242812942) (lf 3490065) (lf 3490065))) (node (node (lf 860199) (lf 963856087935844368) (lf 860199) (lf 860199)) (node (lf 46734412161093) (lf 8265096195010743402526) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 107762541953056) (lf 7852564517) (lf 7852564517)) (node (lf 3408207) (lf 9076536757075279380502) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335443) (lf 3162467) (lf 792723697592205344) (lf 1335443)) (node (lf 59926672416781) (lf 963864884028997648) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023044231) (lf 8264961094718503436332) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1130517866685792292) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828892453707914) (lf 89620667891740) (lf 7674638258362913259556) (lf 918828892453707914)) (node (lf 3288702993) (lf 1134992878205894684) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879407054918) (lf 7896071253637961613364) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315726385) (lf 1044942876092203076) (lf 7315726385) (lf 7315726385))) (node (node (lf 10256777044239291965446) (lf 918841537910636588) (lf 8781587024572645507120) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 116558434123860) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 9298167929425630068808) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 891789696731185164) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749201) (lf 112163273293900) (lf 35736342749201) (lf 35736342749201)) (node (lf 16980091061) (lf 7379472335485979164702) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 1107970730014720014) (lf 778271) (lf 778271)) (node (lf 3260711) (lf 8781478919489890746382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3342711) (lf 828759092217905184) (lf 11074183301)) (node (lf 103915728511117) (lf 963869282075574288) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 7896125292435443646508) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 1044926383417786406) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973581) (lf 138548666662979) (lf 8707745998485074772004) (lf 1140973581)) (node (lf 3691421747) (lf 900814493675225132) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 1008905281033994292) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900690) (lf 900818892459933748) (lf 9076689904751377694788) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 7084324429206577840156) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 9298167937122211463254) (lf 778315) (lf 778315)) (node (lf 1040449) (lf 7674638245168773726220) (lf 1040449) (lf 1040449))) (node (node (lf 3557138469) (lf 1135030264486920288) (lf 3557138469) (lf 3557138469)) (node (lf 12953575599) (lf 7822230222052832739358) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 1130533258775068692) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 1107966880112705556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 936856480001851424) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 1008911876090232848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 7822230230848925761582) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 936845489918836784) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 918841536836894748) (lf 6789194543922755797030) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 900818891721736244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 963870384271835190) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1130534363923857512) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269907) (lf 900825483422752832) (lf 9076843033735778336848) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 7084369465202851627036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1130512367516958732) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 9076870017950147264524) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 117657945423888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115624304816) (lf 864777998329970718) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925283) (lf 1130533258909286422) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 9076861015148939018260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 24740957921293) (lf 109955995164688) (lf 1071986461069115424) (lf 24740957921293)) (node (lf 8781442908838841073806) (lf 1008923970718318608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 918829989951537198) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 936849887965347896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 900827138461597726) (lf 8707908129171172032550) (lf 99516071190661)) (node (lf 1499191) (lf 1008911879848591424) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 9298113881832055013440) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1112522164304265398) (lf 5460875833932270125068) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18144022421519) (lf 107215269642304) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 7822338307344378200092) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 792718756098211854) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 1071934784021987342) (lf 3277079) (lf 3277079))) (node (node (lf 860197) (lf 774706000279355408) (lf 860197) (lf 860197)) (node (lf 117111747322053) (lf 963857190132301854) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 129752774836256) (lf 15638241445) (lf 15638241445)) (node (lf 3391829) (lf 7674638250666331865110) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1138821) (lf 3211609) (lf 9076626829067826954262) (lf 1138821)) (node (lf 1400875) (lf 918821190502694928) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 7379481350381815316524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 138005219033120) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 116553870237712) (lf 6494001601647080685604) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 138546921832464) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 9298167915131978907694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 1130533261190987832) (lf 909421) (lf 909421))) (node (node (lf 6641530511650192507012) (lf 963859941058854942) (lf 7674674293757002055728) (lf 6641530511650192507012)) (node (lf 65424633258007) (lf 1008916277895102536) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667591) (lf 9298167925027583557696) (lf 7986667591) (lf 7986667591)) (node (lf 16510779624) (lf 8781289767206029213708) (lf 16510779624) (lf 16510779624))) (node (node (lf 86441664369572614550798350) (lf 1135017065582231619) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 7896161312436369653788) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 891797947900542990) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 8560027918612425900046) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3408241) (lf 1062939679260966944) (lf 172037)) (node (lf 90673421238059478307651596) (lf 864786790262095888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 7822284272944942678060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1107975678689460260) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080514063) (lf 98966986489908) (lf 9076590807967389319204) (lf 2080514063)) (node (lf 4362477585) (lf 864778000074801182) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 860209) (lf 1130534361507938372) (lf 860209) (lf 860209))) (node (node (lf 100615985504407) (lf 94566456254508) (lf 8707746009480191049784) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 138548666679420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 8265105227498765598796) (lf 6510272597) (lf 6510272597)) (node (lf 1139548161054703836) (lf 1107962482066194444) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 53330676293661) (lf 1135023667417153620) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592311) (lf 774706005782396958) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 792718756500865044) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 8707908115977032499214) (lf 3506477) (lf 3506477)))) (node (node (node (lf 122887) (lf 3391869) (lf 1062946276330831904) (lf 122887)) (node (lf 8707709976289488486564) (lf 900819985864507408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 8265096202707324796972) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 734173611149213724) (lf 9076689887159191650340) (lf 5435957263)) (node (lf 16308953267) (lf 1135001674298916908) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 864791192469504054) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 1044949473161969744) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101165338640532) (lf 1008905283517022260) (lf 8781713136357328388164) (lf 101165338640532)) (node (lf 12416639129) (lf 9297933718055750565916) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 85221546655756) (lf 1810643) (lf 1810643)) (node (lf 794689) (lf 7674674273965792755724) (lf 794689) (lf 794689))) (node (node (lf 1026919682631049378) (lf 138551552360572) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 864796144030826654) (lf 7379517371482252951582) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 9076536755975767752724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598021) (lf 86865915133968) (lf 1044943972181000224) (lf 598021)) (node (lf 97318524510351) (lf 1008916274136809488) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 8264961095818015064110) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 1130533260654116912) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46731190509587) (lf 1134992876326379548) (lf 7231952430489609371686) (lf 46731190509587)) (node (lf 103916265447589) (lf 98966248079412) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433429) (lf 7822320312737077985344) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 1071986464089030764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280084) (lf 954868679756505152) (lf 9003083094431732973676) (lf 85837127663781805736280084)) (node (lf 2056381) (lf 7527136358968959959068) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 7674521152677973508110) (lf 3326217) (lf 3326217))) (node (node (lf 3825524773) (lf 774704900767711248) (lf 3825524773) (lf 3825524773)) (node (lf 614467) (lf 9298059819944828796958) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 91269867290656) (lf 7315726437) (lf 7315726437)) (node (lf 3375437) (lf 1062931982679539734) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 9002902903167637831702) (lf 1138823)) (node (lf 15772000427) (lf 1134993975837704208) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 792723704772952100) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 123158389325840) (lf 7674593222366639472676) (lf 112711552835723)) (node (lf 4362477615) (lf 810733705034629148) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 7379517383576880857140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 1107986673805738040) (lf 7449944145) (lf 7449944145))) (node (node (lf 7822230220957683957892) (lf 1135014319085289502) (lf 7305793455477668479024) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 963882480644571212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 9298077857433082495048) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510681272) (lf 6493920523659648335884) (lf 16510681272) (lf 16510681272))) (node (node (lf 999886538786652302) (lf 954875276826345539) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107741) (lf 8265105201110486532124) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 1130531059349127182) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 8781397854696597929998) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 828753594659684384) (lf 4630618117)) (node (lf 130304007577771) (lf 963865983540641808) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416071) (lf 864785694911365164) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1130504672680280102) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 112160387203139) (lf 8707691955289546227748) (lf 96217938911367)) (node (lf 106114751783085) (lf 963857191877132318) (lf 106114751783085) (lf 106114751783085)) (node (lf 663625) (lf 9298077846437966217268) (lf 663625) (lf 663625)) (node (lf 1990771) (lf 936857584546742342) (lf 1990771) (lf 1990771))) (node (node (lf 118209782161559) (lf 954858784151855150) (lf 8781713129760258621496) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7379409283991684235292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189122443133012) (lf 1008918475173527628) (lf 189122443133012) (lf 189122443133012)) (node (lf 9335178535360133824700) (lf 8707601870102859120652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 352291) (lf 1135024762163740739) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 7822203200455068467230) (lf 4228309039) (lf 4228309039)) (node (lf 6510223393) (lf 882790749048438804) (lf 6510223393) (lf 6510223393)) (node (lf 3506479) (lf 9076870019049658892302) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 891813885987192864) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 1008906378532012048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747652) (lf 963864886713696300) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792233005) (lf 1130538757541249062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288604689) (lf 783715955829489692) (lf 9002947946860493013028) (lf 3288604689)) (node (lf 31339638579221) (lf 918829991696367662) (lf 31339638579221) (lf 31339638579221)) (node (lf 15034097864) (lf 900819989488533558) (lf 15034097864) (lf 15034097864)) (node (lf 16443662549) (lf 1071971070926241872) (lf 16443662549) (lf 16443662549))) (node (node (lf 12349284502) (lf 864791188510081078) (lf 8781695123058330501190) (lf 12349284502)) (node (lf 12953526425) (lf 8264925057125391384604) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 8560172032700990390284) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 95667712540688) (lf 1368103) (lf 1368103)) (node (lf 4362477601) (lf 819742002056183838) (lf 4362477601) (lf 4362477601)) (node (lf 1876131) (lf 828747553654112278) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 9076545763175022510100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 107213926793232) (lf 1044949469739221024) (lf 9597722763)) (node (lf 105015240155279) (lf 1008918473160097808) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344237589254090412032012) (lf 9298023799943902789678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909419) (lf 1130537658700693552) (lf 909419) (lf 909419))) (node (node (lf 10182981059645553156100) (lf 878297595452440606) (lf 8781478932684030279718) (lf 10182981059645553156100)) (node (lf 103915996881045) (lf 1008906382290452534) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 7822338327135587500096) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086115580952630) (lf 1108015261108060268) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 121506572181645) (lf 1008911880586788928) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 9298023790048298139676) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1098963530625744908) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 747675606019473422) (lf 3375377) (lf 3375377))) (node (node (lf 401447) (lf 900805692213133328) (lf 401447) (lf 401447)) (node (lf 1663171) (lf 9298077834343338311710) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 101165472088096) (lf 7852630117) (lf 7852630117)) (node (lf 3490125) (lf 7305649325995941199894) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 9076861016248450646038) (lf 1204363)) (node (lf 1417261) (lf 900814488306286608) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 810742499382820908) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907278172292) (lf 10939777040) (lf 6789194542823244169252) (lf 774704907278172292)) (node (lf 4362477615) (lf 954848893110747164) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 7379562419573154644020) (lf 7449747471) (lf 7449747471)) (node (lf 7449747505) (lf 936856480001851419) (lf 7449747505) (lf 7449747505))) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 9076689893756261417008) (lf 47832447049751)) (node (lf 105015777091751) (lf 963886878691082324) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 954873080621727816) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 747674506507845644) (lf 2072827) (lf 2072827))) (node (node (lf 18144022470673) (lf 1135019269370642508) (lf 18144022470673) (lf 18144022470673)) (node (lf 16980123837) (lf 1008892086894460956) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 1071934784895041550) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 8707655914397899292686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 1062940778772611104) (lf 10000375941)) (node (lf 103915728511141) (lf 864790088797028368) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 9298059827641410191404) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 1130512369261789222) (lf 15638241481) (lf 15638241481))) (node (node (lf 95668115988618) (lf 117657945423939) (lf 7305793448880598712356) (lf 95668115988618)) (node (lf 12886352046) (lf 783720903363379244) (lf 12886352046) (lf 12886352046)) (node (lf 663569) (lf 9298122882434240004148) (lf 663569) (lf 663569)) (node (lf 16577880275) (lf 1062958374113345606) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 107214061682734) (lf 8560181070686570725444) (lf 118209782210711)) (node (lf 3825655861) (lf 8264852999531353325596) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 9298167936022699835476) (lf 778333) (lf 778333)) (node (lf 8523849825) (lf 6789149493632830849036) (lf 8523849825) (lf 8523849825))) (node (node (lf 1400995) (lf 117656200593475) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 783713205037154334) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 1044920335634071572) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473717) (lf 936830091722489876) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 1071957873766367264) (lf 11208351879)) (node (lf 61026184060943) (lf 918839882200645648) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557309112518) (lf 6715425586424339398702) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307900154029) (lf 1130511270421233712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 878307490923020316) (lf 8781713118765142343716) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1135002773810544686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 9298113876334496874550) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 1062977065811017832) (lf 16980549813) (lf 16980549813))) (node (node (lf 253979) (lf 1135007172595253302) (lf 9076897071433748742214) (lf 253979)) (node (lf 516139) (lf 7896017197248293535772) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130504670935449612) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 8781695091172493295628) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 109961363914768) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 7896071241543333707806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 8707908119275567382548) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7453250302387237781643) (lf 105564055535632) (lf 1062977062656868384) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 1008922871206674448) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 9298059828740921819182) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1130511270958104632) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657349) (lf 864777994370547742) (lf 8560181054193896308774) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 918839887301017664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 918839885556187200) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 1108016360619688046) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873420) (lf 1135014321366990912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 8265042150715703230492) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 85221680873486) (lf 15101305045) (lf 15101305045)) (node (lf 3522833) (lf 936826793187606542) (lf 3522833) (lf 3522833))) (node (node (lf 401445) (lf 1008892084880637968) (lf 401445) (lf 401445)) (node (lf 97926090784102505085681668) (lf 9298113863140357341214) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 108862053597216) (lf 15906709733) (lf 15906709733)) (node (lf 3457359) (lf 7305658333195195957270) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 828752495148040224) (lf 1597587)) (node (lf 59926403915789) (lf 1008900880973791248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 9297978762848117375020) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 85772108062748) (lf 8560081973902582349860) (lf 7527046286980775231620)) (node (lf 401453) (lf 85772108546076) (lf 401453) (lf 401453)) (node (lf 12322848423588385046542) (lf 8265006135112823734324) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 893009) (lf 1130531062973005892) (lf 893009) (lf 893009))) (node (node (lf 87421443301523) (lf 963864884028997667) (lf 8707908134668730171440) (lf 87421443301523)) (node (lf 135801968418983) (lf 1135024764043100246) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 1008916276150272072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566573) (lf 936825693675978764) (lf 8389566573) (lf 8389566573))) (node (node (lf 53328528793617) (lf 963886874261880867) (lf 53328528793617) (lf 53328528793617)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 698140415546802196) (lf 8523603999) (lf 8523603999)) (node (lf 3375405) (lf 8781532962685419290638) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 882802288551657504) (lf 13221666949)) (node (lf 130304007577741) (lf 1008905279020367888) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 8265060173910305767468) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082831885) (lf 138551552573564) (lf 9002893903664964468772) (lf 18143082831885)) (node (lf 12282405043) (lf 918828892184739884) (lf 12282405043) (lf 12282405043)) (node (lf 5436448785) (lf 1135006070600597556) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 1098987171132375110) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 900818886352986164) (lf 8560226106682844512324) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 7379472334386467536924) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 1135024762298269782) (lf 778267) (lf 778267)) (node (lf 8523620417) (lf 8560081960708442816524) (lf 8523620417) (lf 8523620417))) (node (node (lf 88255274414894044026257412) (lf 123156242088032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 8264952079822667284510) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1071941933398343700) (lf 942181) (lf 942181)) (node (lf 3473719) (lf 6493992585651732906004) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 1044942872669356064) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 1135012667535654928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 8264952088618760306734) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1130517867491098672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 954848888547205148) (lf 7305703377987562766374) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 918833290231250996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 1099005862830047336) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 900827140743299136) (lf 8781713142954398154832) (lf 1269899)) (node (lf 1564861) (lf 7379517370382741323804) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 936833944040112140) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 6051198666989325418510) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 123155503644688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624272048) (lf 7527172388865490616350) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 1071941933532561430) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 738672804677025814) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42333143965709) (lf 109964249595920) (lf 1108015258624950304) (lf 42333143965709)) (node (lf 8781505959783715651726) (lf 1135024762163740688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 8265096203806836424750) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935598) (lf 1130517868027969592) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108257235077) (lf 918821190502998046) (lf 9076843010646034153510) (lf 117108257235077)) (node (lf 65424767508519) (lf 1135012669415194688) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 954868682575216704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896681) (lf 639588115048153100) (lf 16577896681) (lf 16577896681))) (node (node (lf 34636696838159) (lf 918844280247222307) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 7896125283639350624284) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 828747553117241358) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 1107963581577822222) (lf 3326231) (lf 3326231))) (node (node (lf 466993) (lf 783713199668314128) (lf 466993) (lf 466993)) (node (lf 125907840344261) (lf 9298167906335885885470) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 130852286480416) (lf 16443613413) (lf 16443613413)) (node (lf 3424597) (lf 8707655918795945803798) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p30853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc0ff908f213a06d495481dea57b17ec85c523d809a0f94284923d08294aee02683e5036a189427981e11fe20bf418e90d1065e143c91ec7dd0fc2210441187610efa01ac000811aa3eb005c04f45238c4647d422490b907c600ac29151f587da109491e91f4a5474a8c299523d89be48f295cc63f0cc94ade18e81e0a56b1cc48ef90cca5670514932523d89c6139c85c923d1f814ac63ba878ea55f084c1bd4423a17211242115243a4861f4a377c16d021d1bae37785c30dd54ab631183ed0df61bfc21290cf089242e4955c02b25254aa694e826b254f433424d8f84a54b189427952a38b5a408a950c5ad0a654a7e1f286190a0e105294ec26d24094a6e11e822d06f54a6634c90caa52f08fc04d8463090642e401583f88bcf001400785e7219617ac11f90b90906026a94ac5d90d054a4e1f185f30a47138c1fd45218a42153c29151db80be476a948c4d50a3d4a2627283fa8d030fac340411987ca105408c92890fc14a3e2848b04865f18642878414865b0cb41b4832e809f013c0be8118a51b00240028138a517001409d441f87da107a944c8230ef90bee02c842285f30bec1b082f8a50f15dc942c5a10b651fde02f87f6a50704a42d2851e82831714374881f108620d209ec141002204f2940d281204a07e4829528183fa081480f527f836600e40e2466b81b6041a333c66b0b92199a93ec84d0f4b20ac3d2527b972e1cd45ca527984120982277c4ef0ac149de31f867aa4eb01bc04b527387820c9a938c0db027549ae25b926aa4df1fa442487f4a4db1cec55a526b815219d47d25269877e0f6a933c0811701499606d810ca4bf01bc05a521f80de02c288ec06f0135446e39d8b0090bf446c88e86852231064e0ad85450325078e31781e288eb0ef423a45bba43e497a2dcc5bb0a8a16e23e3c85f06ba1f3c3e35263861e498642c87bd907e1ef292fca9b032e2ac292ed25d0352067c553525d9562067457e4193816a064a0bbc15902ed496e1de867a87c30f840d481a5152149662d185b2a4af495c0ce81a31511495e5488197154d49560378098a4a7057c0ac8098a4a31f7c927c8431059493603780b2a4970ef41eb52498026178a417c823105d491e15f837aa48b06d431585e2a487210c3b152418fba21043b0523f8022005c05947ff907e1ffa91ec03f081948ee1f183f8a47321043ee52378a9a157c2445235939606644ea523393ba274c08b89caa46308bc1bd522f8dc21caa916c0db021148ae22d856708dd028609485a50329027604e8007014148a625e819f01a920761e1881ca44f15fc1fe8488a44b055c1da80ab030d06460ad819088eb082c157827e88e311c429c8474a4471c5c2c086d50e5d488639a8c00a43f06940cf8a88a43b2c8c39a8b24a437486468487351a0d486639e872d8e8635021f0ca9b03462bf2088c5850e59042e085800902210f7e1f0835f07bd485e01f84088e9b005c00885a501651d2e001874d0e9548563218460a427017490951a9855e46a2909c3ed0a3218b421352118bf6101a907c5fd0c7148368f58764a41706d40ef44f3836a13ca904c26b240f06d431881de89e70c6c0f044ed89da13cc2b05205836a18940ef52038afe1232900c3ed0896188c21251ff857e0ca2404c03f02191d4e3a988090a6147f60da81daa3f70fac0d98041004147e626a85609b33137c2984831889247c23aac755106136566cc8d950ac147de3048041081547d62828530a3e7112c8f8c62323d147be2728b02a3db03741bd407782be01da132c26904ca0dea8f5c823101110861f68420a3d30fb421151e7836a479a8edc3ed23b5479e0f0862523cb18c422a51e3893e47863ad8792a3bf18fc33c51dd8fe621128edc6310845476631781e0a3af131c2d951798afa45e28eac39f02e9474e07a80ff004105d62c18174a3a315fc27d51cf8c5a47361f68426a3970fb43188426a38305648e04837836a18c40f1476b906e1daa8e4c39707b946fe0ac91be8fe721543f951c78fae1de64118778904320dc41051c58af212228e1c7170e59200e42187d28fef18c40f0475b8eb61fda3d0c8490f411d663ac8802a36f05648db51c18b0e46fe1ca8176a37b1f4c4218806a2f7161c8bd51bb8f6a20fc3c251b78b1246da8dcc15b02be02ca8dbc3a302ed46d6105827aa367174c2ec8678a363171c2e48678a35f1e2442751ad87722f1a414c75b105146ae535819717d146a61c983d6a34f0dc414151a5836e06e41bd475f871601f48bb80d50a721ddc251875f0ff5468e105824aa3431c5c1d0865f0e5d467e02a80b2a33b1d6c3b980d48f071f343bac8490f051d763ae87748f6721243d9519b857a0b6a8ccc64b044d465e15f919584160e641bd519382aa15d40b35191873603e48b8518f815628128c6c17702e60e6c086518b8202054240ec15b024e0642340c605081919fe33f85d10d0102e633a8f7c816f02dc00780b88f631d7c3d847498e9220742e251898256053a8c3c26110b61eb641587ac8f5321543d4518581b600828c1c15b0325460626a84fc908f2124423517f8f961e3642a878ca2fb21743cac81b0f29214e42a8852a2f7056404a9179873e05da3c4c75d0f1145de0aa807d02d245d606a91738f0621243b8417582b203ec0ba517182b205d28b7c45d090d45b632283750ac1) (ReplayFast.packedGroup 6 0x3874860404f8f82427418a81f5211e06d4027805f0c62077c13690c8809f0c5486081f5211e06d410290ab0f82427402790cb1fe1013e18a90c10c220f9421a81190a0a10543f088230efa1f7442087610fbe210c3e981f5211e047402b85e71f0a01ac000804e823b0c54860861107ca10d408c8505082a1f84411877d03ea423c0da87c1213a047400090b8823b0c54860861107ca10d408c8505082a1f84411877d0fba21043b081f5211e1f0484e806b0b7a14140da826b03b60bf4289811c8bcf0c540fa908f000a015c2f3881e809f013c8114119862a43040fa908f036a081485587c1213a432c18a90c1086a18441f281f5211e3fc430c80571f0a142420a87dd204621040be80c30ec20464000806aa1a306d418e862f03b918667f88315218210d40fa908f036a081485587c1213a18cc41990d10a1e115c947834703b609a4135861883c306d40f081df0626099285cc11b05fa42e2419c1b510651ff642487fca4630f8c2f592888f071e0c1e84f2d87ca3cb2867c05f239513d606f856089df13d427750cd89d20fee1f183fa84cf190413350cb8636016c85cd0b903b5432634690cc83c7016c0da832503c542e6135826d254d179e3e0909d062a003c2f392972531386e0da8e1a9e5b142420a4e1d809638740da908e8fef06d418e87f69c3b012c024908f1fe2386e18d87f6906718bc95b47c18d4e0c5686487c10c460c54214843b106531d606c811a8847145c211451987da017428c8424907b15fc27e48358c3e18e2419c79d21711f06860843306291e762fd86388eff17cc27486c8863321543e0835c862b432418a80450632017c02e8059211e3fc47c281ad10661c0c38290d1219e0c2430d850b0d621bb441c883d10461f243ce87650efe074c08d811d00020294035483380be423c0f990aa8fc70364272803301d90c6686483150632430438190d110660c82374c4e70a61144e0bd80b6863342ac18c804500b6015c7f88f850a26430428487e30002408c02785ad0efe1ba429947e38a1201ac3b387c9101a4a8a2dfc3e30b7d1dee0da87f68a071bec19644ff89fe151c28145bf89ca00cc29888071016210c40c87d310760fec2df86ec8dd31f244064619a0463fc470d8f85031a05f45f1440d87d610322f2c58302e5148e2ab85510a35109e1b8827887f321043bd4315a1920fe42138623062a179430c8705219e17cc91e90b8884f430402688350c310c660f9908e862b1f8c03286190e0a433c031883521821c0c868862321964274918908f0c360fb418a90230b72030c2d68f850632074421385ad0d624a84403880b108620643e9883b25261ba485c8731089243341388c7486331c0c8688705219e1ac45778ccb069e112466190b90e861b1218ac70321a21c148679231211e186c70e8e1b05fa0d14291850b1fe20c6418a8f2ca463188c0da84f3253a07847f890cd05fa142c3098522a197434415381ef018a423c7c281b503be078413a8347068a43343988b00906b1c0c868929f1067141c3ee8841100a4a8a30cd0ab03e607fc84786192139148e35886ed106a20cc42188410fa620142914f2da5360ae2291c52325264af240fcf85017a3cb23f1cf2d0192408a3ecc26b24091bae2ea85d700411866902826b0b7b3e14289c0c32045108e289856087f343241fc85bd0b7e17943f190d1103e432c37590ab0e0a108c867908f0be6012c85c86190c46187c86090cd253e141c39887d88c33012c31c84490c32430240fc5ef219e1c1485581f32582423a3f1c6ff103e433c2f790ca84cf099c117807504291f663f187d90dd10c86026929e863f0c7c190837a87f343241fc85f7103e1bac8558705219e108c847804b256642e491890c10c4648f62248638a4630fe440f90d10dd642ac211908f0c36012c38290cf0d624a7c28392310fc6187c40c90cd10761cc4374523187f2207c37590ab0846423c868861b00961c1486786b10c334a7c28387e3103220ec95a86e888471c1486790d1036a18940f084f305fa3fc430c90c107da108c02492b28c33186491e46eb903e43442fb81f303fe423c84e81b50c4a07840ef929d05fa09ac86686391f0a011c95490c107da112485c802b00d61d9c3e4883d0e621bac213c505084d207e2fb86210e0642ac0f992a9211e43040da81e1064a4ab47f886390fa60124224884321721d8c015806a8b8b210c40f85c48e4b1984332872524611bc630c83e5065e143c3f186f10fb3206441d46c7836a07821fcd0cb0d8e0fb431192bf21a20fe484781f321561c1486786b10e3e108c362c02b09c64a4c36287558eaa1f621fcc6c7257e434431183ed219606d40f081df05fa0f0496090ab09e60c4c7f8850b07f2108a960c1ff213a4a7434390cca57f188c1f68703215607cc84781b503c24aee37d84269f831d8c03543f98092387470d83e3005601ac3b18761108621043e9877b25260fe41fd811b219e11ac26f84e501ae3cb47e0803705da0084087807102da0dea959c02b252620b6921806a8d8f432c86083e50d8e182c312861f0c42423c86690d1035a07cc31e90ab0e0a433c28387310d620502363c04d255242ac381870525764344867908f0c324a7c28386b10e3e1f7c3f18843103220b441d86c50d8e1bb426f84e309ce0b2c18490b91f823fc401f92b2a553)) (q (ReplayFast.packedGroup 6 0xbee22582faa19b47cc8b084691fe90c4e3ec8fad09364b2c8a942378046001400381f5040607f4880912121b6010401e803922923f747ad823722a6126c7d6826b016908de2f5843d03fa436c1019121040a44cc0fa91011de23bbc90486311f5a078402380bd046e0b9c03581c70ec6181c40190cd22d505f68b48ef11dde05f47ad831325ca436c975916503ea08141018435220244cc89092e922a54bae97290db0bfa4b9e214843322a6188c31c52e5885207f40f49165220210cc8a9805f23e14b7e02d92c684574b9c0f085c703960724170822b04ca0dec18b91fc862700947788eef0626454c96f8fad008e02f403587630ed24b948b281f5040a080c0fe91012266448486d92e980be18c40f092e7846e0b9c0e252e5817a01b497290db03d2440402f92cb892e4b2a972c623004a17f40e48217010e118c970914908d24584971c44b0c714b86224840aa5bf48241209164a41301640fa82032202482489043139de23bbc24d8fad048245940fa8205040607f488091332242436c02b826b23fa482c18983170b8e072c0e482e725bb08ac1bd42419de23bbc12091210fb244040f481f321b644cc2fe81cb039208dc11582e106f64af613783d3056d09067788eef03de07dc88090db00ae4b1a0bed1691de23bbc12090db03fa07a40fb81f922ca440489091330fb218947d6817d047a4af40f052d9818641fa0bec24121b607a488081f7224207f48b287d91f5a07e48998f85202e45a483f80c302fa4b64134818d03f244cc0fb9121139627f40de8a0125b70d2415c52d98fb248147d692bd80be4af2120d2db2266090488081f503de4b6296dc1ff040a4b66890916504724b32120d1691de23bbc120912104064594963805f00ae454c24d8fac8483090411c81c924fe171c2e482e103c2099400781dd042a0c5c1bd5241a48201aa120c2e704814b5e1cd8170a5ab1a9c89052d38c0e072a968c2bf07820caa967c5450a3d468e1cc91a2a59b17f40e445b38a9e16ca965d1f322c10fee27283faa5931b7427f424184820712963c6250bfa4b16363920b039616f40e452c38c12072a3b5c36b04951d3e3b5874ea58318240e452bf847207223a9c0510a1204663a987e0805b0364036802d07ca0464028400380660f8c06c80030fc54af624d9152a53303e41cd858722e11eee13880b489231eec187448b891615242484ff580664a6241fc275107d3cb62848ff480a3014479652bb8d9a178a409c6b125261bb440987d6a56f0dec038c2350c8201c295ac4630cc14ace3d2835ca55b0afc17942138426178a863c4f7081d01c603882149fdf431c7f752a9877e0f72953c6dd09f14a9630f9276a547139429852a18a6a46f41fb529989ca0fda94bc21705654a3e8f587e0a3434a7c28391a0a51346cc37e52318af61c9a917c3bd07b548ae2bb8560a44b17cc1fd52178d4a013a90ac50b214d48461af8330a3ef0e548b851d9877e06328d4c03325253fd62838ff4a3431f848f585329fbf3f7c81051998aa216ca863c5090a16431a8cbc34706593f7e2848fde8d0313dc340518d88be01da70cce171c3215828bcc80307ed43062fb863880e701cc23c90c08d671c44359870ea2ef1804205516d8b46460a42ac57d02e521262a784fc908709b441fc62b2415000e3bc80029073065c5bb482b8c621092411c62308491c962ff87248d8b10ec362481f82b2463240dc38b22ed1bc602886f090331c6c8b64817871a466240ac3eb103d0cbe1f2832e8ff31c5c91747cf895248aa0b3c15502cd06060ab8180830f055c0c347218e261c820dfc1ab037d05a60aa816882d705540b5416582aa05921fbc3e307ed06260ab8188830b055c0c2418382ae060a0e9c1ad03a510561f284148e671c54399477d88721df23cbc7cf0f2d1e2e3e7878a8eef1f3c3bb47c590361f123f7c81b0ff11f2640d87ee8eaf1f243ab47678f921d9a405c81910151fb641587ec8ee720ac3b947b5907e1ed23e1c8490f851d4642487508fd321243f4480f90aa203a3dcc8550f71204e41188388ed3210c3b44543902e150a408c8130a85203e40785428f8b20542a147c39022150a1aec7c506b91d463e1835c80071d44001474f8e9e000a3abc7570005432e2ec86628bcb05642f250c98c52107a190c43306410bee1f682fa8143056c05050c187de4852088c717022142e62ce9224a1570fac90b509d877a46a2847c3eb242113ce02d84f2a04718949074ff182b245e2071c15d01c51af638c86bc842b06dc10a41dd836a0772230c3ef08c105c60ac817082e705640b9417982b205e20e6c1b30399072e0d981ca838f06cc0e341c983660722204c3eb0811103e1f5840e8c8b1c6c322472b8e2e1caa394c7170e511c9e38b8726884b0fb421242c983720b220e2c1b30389063e0ad818e832b056c0ca418d82b60632397c7170e5d102e1f5840a880f0fac203411d80b6047228cc62d0a313e1602d92a484cf06dc13347d980ae1f6241bc05f106d38761f591f6908316148d0481f88fe102a0efc0210baa077a3eec4d50a35093e08f8020849309241b1824e8fa74a4c8de85348f830fb495d477d806648c230cc017012d179e31491e88b7b0f048cb45138c5619e218ac45f0919076e189837a823b06d419291d882331d2c3ef404f862a0814855804f009a) (ReplayFast.packedGroup 6 0xc643e485410b5611ca9c5c581072e4c829c4c209051a089a9c3c079010646dc597533587be0f6c14283bd266a089a9c2c64f0ae21c829c1c3a323854e061d18174a6ff1ed43d152738f421ecc939537d8992013a9bdc45b08e54cd61048baca4e7089c1ad82da97c317fc95c4a058e7a2fa2232c1d524e50c461888be90e7a0c4499a8b2f08ca2f943fec1a5140911961888be9266a2cbc5e8839326f62f9c2bd931f23862eb499786730cbe2f7c2b9857b0e561afc38a81550dae4cc498d86d517762f1c5f18be1070e165c26986e701d21ccc42b87750ffa1f0c0b5846509d54dee188873517d14cd61888bd106222aa499a8be726ef0e4c9aa9348a66b0d3c8bd8bdf23aa2f842b5937717761b0c1c4933510961ed41c9815101ca4b9c5e382bd26f30cdc16d537786924dd607c8150a6e70e4c9aa5335a66a1c829b8c6d526d94da6300840c8f8b1f144275351833a06845334311862206840ce8a67062206740cc874313de29a41cf935086230c449b4536fa6d633aa9b6c3a10af61caa9b4d36d073e4da29b6d36126d64d44675536b8e6a33b29b4cb65032e29529b3c10109f94d8e2be9362a6cb192423653639fe245c401b808b01e200829b0cce9033e29529afc7bd0f214d7631581dc89b3015c13f40e389b2038a9adc1e921c54d1e1a783d6a67f167499f4b4b8c06072a188c311169646ac9a38b7aa6b30e4c9abc34f07b52d2e68f819f14d50c461c98b4b06220f7c9a09355107320e40cf819b13dd20e641c8a66a6ab46dc2c4823f23854d0639d9340a6a703e417b4311869e0c4298fc393055e4c7a186c1d106192d2e188934716960e4c99e93518af6470c32f87be96970e4c973859f0772065c5af834f07be42741428b4b0ce6074405282630f5e1e540c481170e6a2dd45bc934f8af64c6a9a6c45b094546668cc848ca697040417b5349869e0f7a9a3d17b0f7f132c2dc431187260c444eb8197033e2a4c58392fb0afa08fc58591c30f7d0c461889345960e067c4eb431186222b36549819713ad1efe39a8b0886230e4c2be89d716160f741ef83bd07762b345748673014a0a6419983b906964c6c56e8b05057a074408b86e70622098c3d687bea68715f42bd873516f14d0639a8d1ca67f02ac0c4533d8e6a29a2944c62725114cee1dd9339868a0f5a99bc5a310394cd63248bde86bb0af40e8835d0f5a09723e3c7150dce0af43e3533187764cc2999c3bb072e4cc61a283daa65f0edc1dc8baca65b18b420f450d8156167438a867709461fd43fd875b0f861e5c42d81890a1a1cca995c59d022e104c8f18188a6534c3c251532789aa13e2992c3d706d6091a29ec53d08e5040e0819170a6471b5c39553218daa1caa3e3c7c70e654c7e1de83dca63b15f48fb531b8b4216d2988d31108e14c66965846ca62f4c24237531581d205aa989c5770b694c46984816aa61f47840c4530d8c4a0772985c7b10ff54c263f68786a60f11842b05305909a1fb42395177807e45da0e2c03d03893d2679781f91e914c0e3ad849ea5fb17f40e352fb8afa46fa978c57d02ed4bae02e8420a5cf0eec1a183daa4530204052828b030e48a496cc7730f254b561e081db05054a56024804b009a3fda1fdc4e50a6a47ac01987d707f5272e4e780ab139505be01b810f02b205bc2b0518580aa461206fc0df004148f606e82c8a44b1eac130516584c21eb41ae5133806e026a890c61f236218e2880c0590bcd436e27492249f5b128c120c75b102105f67d6817d107e0904880483f80ae20fa120cfad03ea07bc8b2912104823eb40be9017800e00143dd4fada02e44047d681e9226600f486d5201872a0f6a8b4c3190f3e089a899cfad202e44040f481f303ea436c899916922c945ae2e99294a2c3009c21d83faa293181c0e34fad9f5a44cc80b81f322013f762fd923c9f5b3f747d6914922c9454e30492eaa293405c0fa91009f5b405c8808fad03d2436a7d6c17d0c3e009c7d680470bfa4b9c382916b09ce4b6403587630eca200c8f592930a6a45242d48ef122c1405e7d6804725e2448406292d522ca4bf489992011f0a1c1480b916b25f63f740fb90db204610a403587630eca139c40191eb0a624a4c2849152a5f74b548b292fd22664bc489092fb260300f48b452ff8b4a460a97ed2f103fe448297dc1f721b54be600281caa5ef0dec35ac6b50591454e8a4844922a51bbe01b86eea58b182402092c4a5eb00f430382f103954b5697892d4a5e71824020840ea5e305f4136867f02f94bbe13582b2a5db0bac0e552eb8082103240ac44710294ba62fd844d10294b9602092c68d0300fc340481580762052970c47325971fb440852098bf64b82900c0230052009c86d8fdd22d317f4866c2e9039541fe02f88309eb701748f842fb8c460bea778c44d0c710c4e22e8644847b0afc195423780be07820bed1691de23bbc0be8005046e459497583131eb600e486d81e903ee07e48809121226618940f083d5047a0ae2189c23722ca008c0028313224207bc0ff81f70196440489990db0c4a3e14020803d0d8e405c8a48fdd05fa012406c806b0ec61d8440183f90236141483f9161240214248a9507f892643348a94313846e45940118005062644040f481f321b644cc020914920fe0c4c880804b00d61d8c40192930e0a45aa83fc0c920fd))) (q (q (ReplayFast.packedGroup 6 0x37aa021c54d0abe0fcc24786a11aa23994235886f06ca0dd41258043007a369c1f9854d0ab64f8a021c54d0abe0fcc24786a11aa23994437802306ca0dd4125804327ce383c0fc8e50a7cf11ac2f893e7028a372c6f5843b00920324416923aa7cf11ac55f53e5a372364259fca17167e01fc61846a18d420d941ba824b27ca1a9c76b53e583ee38842fe81ef03fe071c7208e850c4a0d0436340c180da030404353e389f6139461d53e18da20bda9efc3730ab620cc9ef4df982c637e29efd3db0d79247618d928c84af012463a4253923a095c1298e44923b157c2aa854d0ab635ec12a8d949237057c0ad80ba91bb02ec6be486f86ca0dd4125855f02ba15340af886f1cca354446e8e0f1236123424783eb004206d471485d70b9e07ac7788e609237383c10f815d02be246c2358e5507d600840da81e91c5123766a88e6506ca0dd4125855f02ba05642a6815f036647ec010848f1caa11ac48e88dd00fa220a9eec15d02be07240d985cd0041246e0ae815f1236247401048cd83ee07bc704486f8d420d941ba824b10de05740af8e41119a00840d993dc919b0d941ba824b10de390446693dd83ca3882466c5cd039121be2af815d0a9a057c0da802107d6173424786a11ad221bc0e48e2090df056410d891d119a01fc437430584121c5411391690f3e214c3d48733060a09723fcc581073a1fe208cc50702324a7a962c63100be4b129a8c1a926a14f6e17581c6a7a7020c0b453098952159c041816926124f4a9ecc6010bfe13e2964c1b7036a09e2082c10525914f5e8db803727614efe0d389c885e30bc49df53d5842209fa9e9c56726f54f461e185a5026e06429e7c45908a2188c8e653cd8ad206949e253cb8786049c0c653c98b4a04a40c742298b4a04a40c84135878604d40c6422584520d5411253c5871601f40b4536193da066c5015351834a067c59653058b061b549e251ab8afa16d22d5c571260a4e12183c3070b5646ac9a89360a70716249c153b18b124ec29e3c589278b0e8c39553c381f20be29ddc38105124eea869d0d303ea424a9e0c5ff0cc6176437153bf8c0e07329d9c58927650a061ad82dc84fb0a041b5827c8bcb03ec2f2539987364e629ddc209044d46ae18385ab277646aa9b7c4d3101d46ae9b791ab0b714ef639a8ceaa7771cf42d5819d14d54ee63a18d20a76f15f498d53b58afa46429d9c0f927630e8c8b853af8e7a333a8d5d1ab0f7e4eb61d191b7090204429d5c67704c14ea639e8d20a74f1fb43c951aba3562d940ce89eea357065c0cc8a54a30f15ec8e148398cee461c39944918286053a188c62f03b90c1e24885ab06220c1c41c839523554e963238c72a3570d3c9ab8c8f87be301e1de82b294cb15e42654307862216ac2488c07060e46ac5bd83950afa4bec53593570b721efc1de84810cfe02dc63c8c73014a19d4690864b1f550c1e2d58491060e1cd49d18a65191d4e8e1cb92e6991f29a40cb8b7894cb0eec9a143078b560ee41888491180e0c1c5238197054a2d7c1ca857d25f645c403c80f9191e0e1439a8ccd18e6191c9ab83bd18ca082433980a5271209843d4879e860f19c418885ab0922301c1838a650e6a029c5148a69267b0ef4653c39726ad31ce1cb91c294cb45f4639819714ca168499e4c73a2fa167c1dc8ca710ae1e3c39981890dca044c6198c7316ea4e861de9343872a4d5a619c5a11865329e65385a1268616d2653c7b322fa31cc5ba83950afa45c407280f9194e0af41c283bd07b60ccc0de82d6860f16ac2cf83b90e2a0c442488c0702ae0a3410493a1274645f41308a650f561ebc3d681970f2a216c5ba81890e660e542be9171060e03e43a88385194d4e8e2d580a5231d4e86104828d0b424e84052933d8b6a15ec99e53a18b42167c1dc82610f5e1eb43ca885b03121ccc08986e5186716d42a3851e980f285c0cb8b3f072a15f461c92e726ae30641de8c07014a19cc8be931b186545f62cf83b90dce45f29cfc39106920f6a9cec05723f94e6e10480ab04c14e6607c8170a6834d0469087411a3d4e5e30181c8a72b0cdc7ce5329876a19d42ce845b01564ca2985c2612616128a9c9c0ab1f314e4635c923ca2fb045c399917d03114e3e18c879f04454e3699a8260a68b0d2c1ed4acd80b647f2248cacd0b560c442489344a4e70e149394491872a4cc457483b10afa4bec98d917100f22c140728117157a4e3498d8b0526622ba414f849116121cd45855273857a0cdc0de82d726fe08a2248c72b16161afc36b86e715ba0af419b838524e612429c6c6470c96470c5844acd959a16aa9c3c603038d4cd63ca87aea65f0e549984be587224b9a5f1c57726352eee1ad82d88b572fa42d58a058e6a2f9a2d5c311173a16ac1c58b2f070a2eec2c48a0517a20e5c9914bdf8c0e180c39745ab8b562fa25d6c34f245d16ae2d5873b17c916ae2d58a0517a20e5c08885850e56191c1888b9d17d22f7c5d6932f041219dc998931b0dae2f1c5f18bbb0b2e1b9c3e3933502aa215c59787a1238201e49c44bdf97a20e5c1de83db069e2aa22d5cbdf0b561efc5f25335975a4cbc33b87328ffb08a49bf82de8b5716ac2c487fd165d16ae1888b9d140a2f441cb856717d21c549988bc707662aa41a783db077a2eb4104938723861cac32386d7266a2eec3cf87a7057a) (ReplayFast.packedGroup 6 0x27bc0418a1680f70dd41b6815f02b604ec060842f1d5e31d4767807b04f602ec24d8d8a80f7087c09d8d0d018201ec3128c7506ea0db49fb920a885f1aac10f44019d4a086c74490db27b63bca10dce231d124c046df407b8abe05740ac854d02be35947638eb3004a357c21783e5009a12ac200821b1c3e06cc8fd848908a63a745b9897f130601ec010803d1b6e3f04073c8030e96039c1fb44019aca3b1c7598d5f0956013421780250abe05740ac854d02be07dc70f81b323f612242298e9d16e630c44c18021007a07046db8ca501d201ac92183f6818304ec686821f1bde3b1c06086971db5030610f813b1a1a37bc6af8ec71aca057c0ae83ed0c2a06d4010855f02b2153406084891d3a11a40fb8e1f007a36dc6fc89f08183010c31f8d0d1bde35940af815d07da18540da80210276087c1ba83650c0247ec1228e1f0356086c332803f1b6e357c6b2802302b2118c20084052202363450d89e710da011c03680c101ce1d3a6f7c6150276010c6fb8dee9c071b3435e4df78bee0fb431f92450c62157c2a683730ab61dec7ee86f509121af436686609beb06d45364def843e04ec35586951d9d29b62fb83730ab618fc2f187050e061af230ac6150276087c2af815d0a9a156c0af8d5f03de07fc4668d4d1c7238b48fd9301091238c427d8da508d213945364c458d9a1caa48dc6231fb91856686821f03de38f209dcd0d0276087c63a86951db5094e0ff8e808277087c09d8c750c2a189431182528c2b087c09d837518ea0db413f80430bee4b8c905825383de391471a849b1af504ee1b2837504a6091463a836d027610a4811827b123504ee17d815f02ba0d941ba8253048a47ec6f78c75043e0db4622891b04f6189409d8615009a01246ea84f31b8b07fc73c46159b8a1d8491c8df51d4a3a4c30a929f00a23aac08e8dd29beb37143b092390ec6200c9558ebf25564a7c7798efb0c2a04740288de082771894363815d0aaa0db41b9855b02b61c1437f92f50656146c0a8813a9bdf00940158d589b8b033c0354c4582be05741b2837504a609148fd8c75043e37d46a380cb23ce31143ef880303fe37bc38292ab1c0531166ff82fb1bee18540ae815b188a141409d85091b89479e17d8df7009a057c0ae91fb1bea00ac1ba836d02b601ac3b18803017609ec81191e7068e4aac0a892f51c05356e6ac8d5b1ae2351402693e389ca0462129c21f27c631d41ba836d04a64fde8dc827e84a731d410f891b04a60a7c5094253a40a094a9f9c1f703fe384a9f7c5550a9a16d426753dd86ca0dcc97e93dd007a0bda9f5c36506e6189497e93dd0d8e1b5c01e834105ed31d6021863f27da31d29efc029004a352a63ac04318ea34349ef821e85e300f417853df8c7e07bc0fb81ff1c7a387c74081b50c56180c9ee93df252700342f14c759a1a087c1ba815d06ca057c12291fb27d64fbc6b28e9d004a032c0f781ff27e638f47408ee30c5620fc36384f31b1a0bf46eb80470a1601ac3b1876110060fe49498c751dbe4bd46db53f58c5219e29f9c1ef03fe38f44198e80a7e318fc9f653ef8c3e477c02153ed8c3e19e29f5c15f02ba47ec21485e727d310ec2198e92a7cf0c1c6f24d5f81a6032c6af53e3819e4a8e0658d469cab00fc3354d0d8d4e087a622c04d082910fe0ae8159007a0422218c63f2489087e10f8e610862081472844318086087c7308431087e056c6f5830702ba057c2f68021043e39840da8e29036607ac70745ed87d60fb422a4431843e39842aa855b03ea38a44198e71188a372c28f85ed085210c44158e588bdb142c2f6815d02be07f470791fb007a39546d39161237a4a8a622c15d0aaa156c0ad831b8636050c70d851a887f10a421c843f1caa397417fc60105fd3046419851f239921be2e886648bdb17ac2f68e550082383a17fc47d0815087e6a8815f02ba087c17f886f00412376271811890df0fb472c804d07d63954215802f10de2372375c3ed1cb20fac72a85550a9a156c38287031cda13e4738851b09c6141c4d142ff843e010c0da8e290366383c1b28375048a17742fb815d02b20db42a683730cc61cac38286ff0daa1b5c72883291ce2043c17f8da705a624e2350c15d02be1baa10fc0430d42087a46ed3e300d521be21d87630ec2200c91c92ab064239b437f8e708d4317dc3508639089639648dc91df1afa126c734421f843e3954005800d008617dc91b886f11ba18fc2f186610d5e1c743668e6d0d8b17cc36248dd9cd21a4c72e486f8c4623744378e5891bb0dd41b6815f02b6187c312827b0175087e021837506ca0104122821e90df397424a8d7c8d430dd41b6815f02b6187c31286231cd209ec72c849b11b9087e10f85f7080211342248e5d1cb2124c95c8e68843f00fc2a6855b043e11f484786670daa13f210fce5d0882056c1838dea80870dd41b2824b10de1a847328d510086395401f8da70082383c10f81590aaa156c0fe81f903d234347308e511c5220cc7c286251ce2147c6e586c70a162d0c5618c4501d20cfc6084d0d8082383c01f854d0ab613f40fe81f91cc21c1472840438d423544732886f0046157c0ac854d0ab60fcc2f8846b091e010c10f8e0f007a369c27d843b22c2139458687db16fa34343b3807d00d6013402580491cb238a46e591cb082e04bc36353e38192)) (q (ReplayFast.packedGroup 6 0x458408ad1c70fc5000e0a9815902b6000c0d781b1123e238448289b3071605fc38a938e800704546e180031ae1045602384ff02b627bc6db8dc11b5e3514222860f2556138c40983e300da1f6c5f981150ead27be0018d651ade35643b0c4450eab4aac374c6b10ea9000e02380bd00da000c74e8ea9088a1ba4906806a80a31df46fe831b1bee01443b0805f1d66015c71e47618efa37f418d8df700a2387c01480490aaa156c4198ee30a3e27bc50b876100d610a4219882b1d65285e91c832123963aca4f7c77d1bfa0c6c6fb805102b236ec71680bd018e3594763882d847e1f86240809c863705742aa855b02b6016c08e831a80a307f46fe877d00a2001442189ef0fc230c470b47e1893636ec6bc4051809207f46fe877d105a1f846d1802707d611140da855f02ba15542a6855b02be0cbc0108e1900ae184471680510fca1d9c03580bd1b22352a3f0c60107d611140da855f02ba15542a6855b02be00fc19780211c32016c3088dc70a1201443f091eb1b324da4207847d08ad20b60fe84451bfa15542ad8a1702b611549f3477d8efa376c710477d9bbe180c04f823b007a00e40118041038e4bbc73280470efa359474e8db7087602f403587670fb63fd42318e810ccd1df60238445040a36b46aa8e750efa02f44164e8186ca0dcc36b82f69ccb36341028d7e9c8308ec9f586669b2305640af8d908eff39140f48e228eab1d543bf4e3d9c2627bc24d8e2d9b1a07f46bc4e138c5609b493b4df79bae07f46e34ddf9bbe37da704ce1303f207cc7044e139c5a07a47094e219d0207f47094ddb840a376a6fecdfd1c7a07a470f4dfd83ea07f47044df79d0207d47164ddf840a07cc71e4ddb83f2387a6ddc15f02b609ac0584d91847e025a46bc60304860722217c42f02b2056c46b88f90346232a46bc197033a235a6c5c3470d8d35a66ba8dd50936377a6afd257246a272204fc23b272d010e2ad854d09f61554089851d1c6a38c46d2850909ca2c5a016c09f1d6e01340168ea10086388401a8efb085211546b4806b03d207dc7208e650fb2357c6c84d699df6027c01684551d6e3a8421487630ec2200c91c92ab064237da6afc0c31bf9027e6c58043805a3a8477d8429013e3b2c6af8005004600e401e80431b76376c75b844b1dae1df46b487db0ece07d40358e41008e481c1358d909ad3357c00280391ad202f49f24ddb9abe013401c8d6900463bec2148ddb1d5e01aa6edcd5f1df6104401684551d4200f46dd84e5009a008c21487631006436c7428eea9abf376c97a8efb0852357c76b809f1d96112c75b804d1bb636ec0168ea109ca3a1637f811902f9376e04f8ecb1df6357c76b844b1d6e00b475085fd08520d941b98eeb25561f4491c83211dde376c0e5870305ed376e77d809f1d96112c75b8429005a3a8477592ab0fa248e41908eef0fae47ac27193011d0a07cc2988e410a1204746ed4d5f8c663b3c75b83ed065e357a767c02d0c663bec2088454933f181c976402d813e3b2c0168ee71ad100b604f8ecb1df6111c75b804d089a3b5c308842902ba15542a6855b02be3b3c71091fb008218247ee8dbb1abe081402b805b1d0a36446ed851d25da14240168eeb09fa139c4cf4fdd9d9e38843048041013e3b2c77d844d1dae08140e582e91d093b3e04f8ecb1df611347674efb813e4fbc7654ee7807611fc9294eaf819237f271cc283056537de77586ff1ddd0cbe0ae815f036a017c010409f865e364471c809f1b1738840f481fd03f2390476b8c111d090cbe04f8e2102be056c1978e651b160164058826b1bed362e1978e6502b6362c72ec271016d362e6c58eb6865f027c1978d69094e0dd41b28285048e157c0ac854d02be027404b803b090d027e72e8e41065e35a4253809f047207bc7324e5d9cba015c02f8e391b21027e01c855f02b215340af809f2582121a72ec32f1ad2057c01c84a70a9a157c0ae91fb090e494a6c5c4931dcd0cbe03c8d8b1b2211041978eaf1c810cbe02581cf004a03346c58d9103e6357c7428e5d00b2015475b8ddb00d61d8491c832f0e063bba72ece5d260236ec2fe8025019a05740af91fb1d4211a46fe816300d61d8c401876921b60224775821727b539767108e5d1d9f07f476b4eaf80ae010c6a1c26b1a8539766c58d9100f2397472087d900ae01ea72ec1e91c4137de0f48e409b1701e46c58df700f6017c71c4c119f0a18942aa855b00be30426fbcd8b1bee09b463a8e39892a3ada6fbc4971dcd37d697681cb05d213f26c5ce4103e6357c0f48e851c424c042fe8d8b1b7537be214806a9b17009424b84951dce3adc31486391fba10a4750846909ca16a49504d778b3e061a6afce4103ea3b5a6a1c15f02b6015c05d4d0d9cd207bc7224ca59cc210d472c4c7580be481a618c5550ab6285e02f86311c3630424f7ce2303fa3b6a2d7c15902b627bc6f585af142d286e0f78d7b1c8a125c71c45af9bd616bc72e4a1793ee069c0cc8a0c93df056c0ac8a0313da289c52e819b015635da4f3c9e71c52080c71e49e783de07d4730498398f233b41478e2912ff0744667486d83fe38b23a7c013002a187c53646158c7e18ac1b683730bee37d492286f50655114e22980cf01923542229d2a31bd510be0ac815b10ca21a40cc887a843f01fc0538d428277189486040c194c6) (ReplayFast.packedGroup 6 0x15bc9e244978ae6125a375c6dd09f91ba61cf93628d570a9440d466f876646b2336c45b0ad6150a31dc5450a9e1b749b34327824e0f0c19346158dae1ca2309c3970c1f0efc9ab45bf8aea05a22d7c4bf01a9149606a876f0ee21e343f4853d030d136632f8110892f01fc0b444538072090c0e640ed89ce0b540764401806e05b48fa86ee865f037435a431b807e431a17fc2ff040607d47c442ff9f2a07bc7c64253800a47a210dc3fd08b106c68c78a28835f328c0d5c735194105fe02b924c810f0054924407b889a0bfa030c9d101d22722021c447004711f470e4003805a000c01189e700c2045403d805f00460184301811500f600140e482170086072c17582e913ce015c022845302fe080c6db8d651b1a009c0368eb30c060d942a6849b092a3b6c763863f0e561984231847d010e4fa43b48fc082ff008c4f38061022a01ec02b8603000a072410b804303960bac174804508a60d942a68ca51cb235f46d38d5100da126c0138e6900d618fc3b187690e564ad4043406180c239840fe8e0e80c3080c0fb8e1e8087010c10282031ca1010e1298e608047010c31091df00c2008c73481ff1d11008e011811500c201ec0a0805f0356015c24d817e8357371472c417f9afe07fc6be40618e06010e0308023022a01ec00285f70396010c73881ff03de3a3c726874f0c4a0d040d540618046045403d805b00ba01540a0874f1a1a018424d8e5903de38d2030cd7d03de35ea021c023022a01ec0218dcb03fe07bc6e78dc90e9e017c02b8d688087010c1b9836d0c4a0cc401185f7022a01ec00281cb0c4a050417593010c3e34341ba836d04f6188c2a6855b0c6a0d2c27e936927d21cc44c140438046045403d8005259a17dc0e58015036615542a683730ab6147c0bf93010e9e0bac27e86bd0bc6195c86092f306820d341a581ab1a1a1cc40308059008607bc1848e590a1e3372030c37506da09ec229807b0aaa1534030844b0b62286c2d741ab86ea0db402b827f03b905fe2fb8023022a01ec00281cb002a06cc1ba836d06e6156c195814100ae077413f863f0bc61b4435e4141828221b4714414183de07cc72841158072235a011c0230c4a157c2aa854d0ab6045470793f31f0a371c02487050e06389471390c108520504225844d1c32237470a41418d56013a08ac1f903ee39440a0811506ea0db486884d9106504562aa81411cd23e146e581ab0c4a06d42fb83730ab639c460887050c261cc472c85251cda1af41f2850f0d6217d408a41418c4a06d43758a6c822b05044dc863b0bc5008e4668e2903d2383a001c02d000605fc0118e090e0a05fc0118e09035e16b408a41af8a9a0d943958555035e0d3c2da921c835f15341b2872b0aaa16d490d41159bca07a46f34023822a008c336817f0476027c002837506da46e471c411582fe1c0c70486ff013e00f408a4023a7e205fc2fb8e450efe3bdc0f481f3013e08ec0a98e890436008c0e38ea527b60b2c21d8ef30dd210020bfc55f0a9a04ec0bf8497035e06c41f6805f0892112c1978c111d1207e47118039091239020d7c49702fe1b9438186ff035e027c11d800527b906c60bf84971d7604ec337855f1a8615342aa855b1b2a10a40d893df0635125e312884304da005402d861503b90c6e0238d6b1dee02f4920929e836304ec2148d430abe15542a6855b013e00f40a98005253a365475d8ef71b7e3a9402393e282ff05fc2fb8625027610a46a181b1013e08ec01e803902a6001401181c70d8e39041a08463246e4f7422586ff1ab60c6c6ce8d871b0635cc30985070b7d0c6e02380bd093601ac6d88e930ec613948bc41b18c4a350c0d887030636017c3e0877a8637157c2aa854d0ab6183a0d8c13b1a86157c2aa854d0ab606c46bc831b1af2112c24b804e83631554312813b1a86156c0ad81f903620fb402f877b08964734197851f025e24746bf84971cf906c60fc8d430de23e140d846f18ab6155428d81f902fe350c0d886f11d863754285873119ba0d1c59046f19a8604ec21481f903621c140bf849b1b3a35d46cd87310d621bc2337c159047e364404e803b090211420bfc6251a860bf43bd86c703ba0014136809f02fe06bc3378d9d09363b0a337c62505fa077413686c7000a027c0bf81af0aaa156c3bd8d430abe1534381860f836207e46bc831b893638620d8cd7f093639e20d7ce231dee07e43818e8882ff350c2af855505fa1dec31281dd04da1b1c002809f008a04ec214854d0ab605fc6ca8e231d760c8401487e50ece01ac05e8d911ad505fe31282fd0d8e016c022877b0e6215542ad851d03620c040bf8e790e0a19bc0d7417f86020d942a6817f0e56126c3828d7e836335d424d8dd4835f15341b2872b0c2605fc75f8e170a161ac40d585f5136e05020bfc50f1a7e1d048d041538082027a08ac36506e6382417b805184764bf2001c02d0efa0144301809f047600f401c93db004601040e382cb000604546db8d651dbe3a7427285f322c21f5c3bc8df901dd04560fa84451a9a36947248e31255613943eb877901de058c6f34003805a0144301823b038e0b2c3be93db013e010401e8023000a00e40dd82850aaa156c18d8d431066147c0a980031b1a35cc6cd8d83088a045495541539bae374c6cf8de30ec23782001c0030a163b8c7558dc30bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2946ed4d879b0e1cb472c4d879d8e31b46618eaf1b0d3b1e153829118d939e61a58e789d53103c979803b04893a4e2ea85db0cf13a06315867a8dbf0e6436f865b0e5139e61ef81cf07320f6c1b48e709ba707446e94e7187321b5c30a823b05e936360e88da4839f36340e783bd243539760ff820303de43aa0e7c1cf243536be1c79192839f0d2c0e74d8389b61bcc3688dae839f0f7c6c683bf077639c47498d83039e0774188939d23fa189402d8e792442029474e4d839ce236341dd83bf1d263a0472e8d829d0339c46c683bf1d02360e9108e9d014a360a740ce711b1a0eec0518735191207446e990390d0e40dc11d8e8e9cdb18943874d8da4360d2c84e92191d023aa41a58d8d1d523b1c1a08e6c9b1b31b45ec80a51b1a0cfc57e4ec7a4323b1c6368ea91d020d046c38cc29d8f0d2c7544ec3832201548c14ebfa05a3dc412c90489d77497c0c64eb79e0203347c94e539ca608147314eab9ca607cc7154ea9a4323a041ebcea907320f5c6368291207a3abc15f8eab065618bc9058057026a3dc40528bd89d5740f402d8eab24153abe0ee8eab8c4a08148224ea987320f5c6368291207a07cc8164e819d0248641a5834d15f939e673c8dd306023dfa752c6870e413a86372870a9d3b1cd46444e938e6a3382747c1f903e6406a742c1f3040a40d2740c2b707320f6a73ec2e306f539e67b182051ed139c690c8d070696486468383991ce20eec1ed4e71a432341c1ef8e7117fe337c1d892191a0e0a141578c8701de35046d2c0a5049e19cc6d287929ceb016c4214e71a432341c1cc92689cdb47f49ce805b031939a61e291949cc319dc7304e65862220dc8fe805b0a41398605482629b5b0afc0e185bd0e3236b2720c0e51c81396619c8aee81df03bc66f4e518ce64e32726c39d2645390603c81649c2f0da46ba4e098c5a178a6d6c2bf0b7a0f0438d8c109a6f1b7408082f88e9f01f40aa874f044206ec17982f905761b7418c8d370f021bc23a7c1550f3e1e9c18c878905761bc417b86dd1a6d1cb639e872d0e9e4ecc6d64dcb8c8e1ca26d6c6d718a62e5c03e839d0c2a1cac32385630b0a38246978d7d9b5a1e1a3a7c72d073a1b5c1a6874f01f216249e1817904861cba3a7c74f0e5a1b5c4208d2f069a37543a18e17172e01fc6be8ce10b7a494c6a34d7d8dae21041ce872b0a9a0ab419c87828e9f0d343a18d7d057e350436b839d0e9e260c17b82f501ca2e5c6448d3907060a542b781670f0e1e9430a872b0c8e1614697807f2776314c121823b1e3135f66be80f927621cb26becd7d0e5a1b5c1ce8ce1172e32247208c5300fa185439586471b963822724c647044d390614a8b9707061b5c4208d2f092e1dd43e68e3d86720f4271cc4b71c6138d625f8d269c6335640538de09c5b1fa46a84525897e15ac2924e29a562125a6a1c1bb05e91e0e1c18d2f1a861e0a713c4cd096e41423c1c783092d335660e86f119a938262c285811c11389603f91749c4312dc06a4e1f814e3bfa70cc36b0499385e38b8d409c2b0f441c08383168938261c18d79092e1bc461f4df98706125a077c1d1190d03ae3e5878d1ab10006077800101d537de2a38557091d379e25b90429af71c6c107837a83870e640e186db05e906060ab878d0f52060418c424f8b3e35ea092c125049d37963258209044536963d68262812b02546d24de3966e02945a74de1a33a1e4a3aec0d50eba1e9a6edc0b71ee1375e1da8186858305741609194815f18cc35640ad815e02b26eac1c101fa0be26a5c0a5076a352a6e9cf73273a40ba6e7c1d1205d372e9dd8dc98f4a1e1a6e3d21f000a44726bad18300de35d26e2c05b2415370e269866c9b83006c0594dbf8d8e0a0a6ddc3a907562eca21fc2f705ea10fc1bd4375855a40f2109c37106c60dd41094db781660a0a056c0ad004136c622b847d08a936be16186bc8c9f0bd417b803d03910c0e85c83b52719096e1458209071a15c4327808114521e9c3e48d508303096c18181809b5b1fb46a84da78fd21dc26d2c58702f1364613d8d9104fd368e8b8913302ed084e8d2821306f5367e14a82a11811367601c92cc9b3700e493a4d7d875235f26ccc0571065364602b86c69b1b31b41488f7118da330c9ce8d8783a20a448164d8383a23dba6bec3a718cd35ee05281869af32e2424b8d229aeb06448c18055016935c68bf83d09adf0e6417092dc9ad300ec2074d65890213326adc4b719e6133403f9043047e3c7a6acc0a70b3a061a6aac2e106f53546256937a9453193c5144d4d841e0c4a6a5c599030d351610786449a870ea41d38c890b7a3382686c039257d040e1cd810299bb045c2cc8184994b040427f4c318aea4f12608c5e314da075c1944bbb8492093410582b694db1bd437c85e2945302041134a1b87624caa076c3b5245100c601880ec942f10ec8f749ef87164c2211bc631046d26ce0d493be93070e6c9a9491f87424d5248ec5fb1de124161c5877e8c2b0e7430a45bf871e16fa470c43b255523761c693848207160c08148d7877e45b2229c39502e90cbe301845285cb0b94197431b8c0a0c6a466c041258121b61cb91869057017c41547e3877e08a23e0cbbb04411dfe2b993d28efb15cc3c193d28ec3168c2da475782ee4f5c04d474f873a040437082f687030e0415083d08de3) (ReplayFast.packedGroup 6 0x55411383050f4e14dc3c493c4a3df191c326811119590ebe1cb83da85a30e2c0aa87750f421d440b282d104410c661d786730b2e1f1a166c7810f0e0c643d2835b059a088240bc209102d02be0578710a3cf0ee46ac51cb8bfa072a718c3b9020632ec62881bd0556472c112869f1c61472e1dc859f020632ec1c3879f0f4e1e343c4818502ca30c608980e5028d098e3258c3084bf098c1ab825ea38f0e1c2b780e902cd3cf665d8f3d18a21cb40de91bb9e7649fc84b4cdd8762337235bc6b7235b188437e4c3180fa17d4618519d80824b0a8b5d16b0591464e3c287b505ad463e3da8790a30f2bbc19b8ae286730ce4648833b19850ce619b8339193d460e8dd82daa2ff056c9ce91fd00b60654008855325ed45e639a8cbca2671b642f15101990e35041db82ab190e03bc6a08da517fd436e2cf8184a18f0064005809883770fc41f584f8820706ec86391b7020639342c28d5b099a12dc78f50d1985601f45b64d7d9afa2412863c1bb1db606ec0818ee3013941463438f24a0970e749a24ff585ee00f417a417f84fe05fc13d4fdd801e001404d4fc18b3e0ee40c24d77877235da075c0eb07a106ee90d834b03753e5604e8d5b1e3506ee90d81bb072248ba7c8c3a707a13e26153829d18553da63258d9e9ec70ff48e84f3d853a3142780d35f06153bee30186628db71b9c39946d1857e1b6c3688c109def1c6c9574ef38afe0ff427c4ef1814e12dc6f08eea9ddf17443314ee79dce016c13c4eeb8762356217cc03700720be2773c27f04f218ac3634ee38b0a3932242c2b307b90ac62bf91f8848f001405a41bb9dc63b9c1ce8103048e0ac436b81bb236e3c646ad85850e5506ee08181bb1dce1b5c1ce81cf0c2a1cac242809c9ab7356c5a2807f187d073e0e793c69dcf486c771c34b03753ade75b80bd018e3cf26adc07d24cd06ee0dd8edb1ab53b7e1db80a90cee166c256845b2615367e1c6822724fa1c826c3cd9f1b0e31b2742cd411d0a34ba76dc6d7278d3b5e10483029ca302947284ecb8ae219243904e59a4422ffa728ce51049d193e17a86030c9d389e03c91c09a87260c1b4939e9713354461f4b8184123a120ddc1031d9606ec1ce8d4317122d3c5a2828b0e56161404e8b8101023b5a5c4cd4303763b2c1ce872b0b0a2e040818b4501021ca432387f917122d3c1458b97076e149459b83bf1cb1361e14a828b1855350e6c38e2703760e7476581030ff21ca439586470b0a02746a18c2b187e367c03f8ed7856a3c62713c1031b0e0a640dd839d1d961fe4394872b0c8e16146a18c3f1c4e314a72cc2b307b1389e03f81030ff2311c1db85251746184c5624525814a14926f5c09d1e45361e0818c0900fa06ec1ce8ecb0ff21ca43958c7f0c8e158c2c286f11afa31ea6a1c38b00fa0a2c1048e59105f372411341bba4f6486408181bb1dad1d3e02a8138837720bc1c88ecb02060a643a782bf05ea0bdc0dd80e51bd63144396838b1b0d1d3e417829907223b2c76d82091c4e337c1d7874f0e2a35023a7c07d071605543a780e502ca1e043c383190f4a0aec6a182209db7040c4178deb18a1361e1048d8702c93b5e6838c6d1c4e30aa767c7150e263502765c6d71ab53b1e90f800524e9356e6ad921a9d5f0edc9d54e9d877e460a713c07d04120a647134e85871a237493e8a289cf30ebc1db8ce0860719d41814e5987161bc46bc4deb9bd60a6472c8735172d3966104807d1c4f30c43c387a5102d37ae628873518a5361e6e482209ab7040c45cc2b307bd20be74e8c868f333e440fc8f828f070ed41db8c008e5b314403e8b948d972e5c03e8c528cbf15642a584fa8beb1e1c3d282248b7b0edc232c78d049d0f5e10487a504410bb6742902f03ea414a123c291053a30220dfc4ad037d073e17693b083871e1c3b981bf81520352081c1cf1cf2040c0e181bf0b7a191c32f8003050a0ccc1a683d6837f0e649d882ed0e59040e0e181cf0e3a0e6416582470b124ec48bd8103236e0bb4155872f2096196c0df424788ca070c1998e79039e091c323865f00060aac1ebc3d715f9091e2fa820b0386073c1cc824705d61ca22fac1c31cf2073c38e839905963b1c2de865b0cbe17d49d88103236e0bb40df904a8beb39e42328ec7039e16f432f8afd1bd6070c19983d78e7a0f5a0dfc217046a090c754901d207e17d401a81bf0f3220bc27186ca87af073c38b83d68b7b18540e74465869a070a21fc43f26b6427a21fc1f503fa421a0e1c1cf1cf2070c23285bd087e073c36b88411c4d1cb62c491b7047e1cba21fc43f1cb22bf221fc6d704161c5c1cc82bf07820bd421f823b244516f60e181cf0dae210473c93b30e5a2db414283991ab61ca2232c1c31cf20ada1ebc783172d0dd611c82f28387073c38b839903860dd42de854d0006191c36b872e86eb0dd473c872d039e0f5c4208cf3055612fc266904287af1b5c0e7437587ae39641ba43d79cf22bf2119c12b08c9070e73c81cf0e2e0e647638eaf07ae40f46f5872d1172361c8d282bf0dae0dec6bd81c305ea0bdc1198a6d038208c4911832b236e48b2119c39906f608cc17a4eaf9cf23b1c0e7836906da40f46c38eaf0dbe1fe438b83990dae18549e382f505ee19540d981c1021248b400f801114da1c24963832c9d5f39e4763903d1b0e0f0c3968c6d17b2)) (q (ReplayFast.packedGroup 6 0x3eec9ae8fb2953747e454d4b89855605941c9873518124cec66f833717121cb2604c73502ca0e4c15793312202301e1df83db069e48725d1d1e123f52e261a7903c968b0cdc6e741658e7a05924a4cc0707b5251e8a493870e51081e03c91b682cb059408182070a6e251c3dbc3bd0f6d251e15992a924f91ede9a18ae2840f05941558103040e0ae4615921b037a0ebe9e391492039081e39a82ab075e0ef49979343158a4d0c1ca815902060e1439687170b124f1c9c186bf0c8e06f48c3894700f205e407282e505be0dec3db82070f4a088a4a3c103230e06f41c282250f461ed416c82bd15dd1cb639a8b22875f0e54155810305664aa499d8e7922024f1c8a482cf181230746c68ba2859f06f480e42278d7e372a0b2c1650556040c39a82cf0a6e32ec113810319222d64609807d05563c2418fc61315c5089e081873519760e5c60991ef16b201f49068cb30de21e1c3d2822503f20d1408187351976304c1cb91ef16b20e2c03e920d19661bc43c387a5044e0d5c103822510521e043c680030e2e251c4a483af022638c404e8cad097e07f40f486ad1e6e1cc418f8f4c875f040c571861321b62efa167c1650e6a0aac08182cf0e5a0ebc5b68339057230ac8688cc3037a0af45a28cfb0daa16043938647270e49cc79480e5013a120c27f4b45870e03a48c986f0875f0e5c90683af168a307462382bd066e15bc8e38fd10f0e1afc3f687290e56191c2c28d5b17110ebe1de8cd5075e0d3c54d4cd5870a06f41cb920d0556040c03e8e0d0c8e08943d187a70f6a1e240b48cd50ac60af419b872b0d7e0b62396c10318a2341c3968cdf037a0cdc591834f1e3649fc80f42cf8556040c1679333057230ac8688ec7037a0e040e3901c9c630e5c1a286f905a2075c1964e0d872e0444394809d22923cbc34f82d3899a013a167c1650e6a2e54683872d068a4cc41ef836116460b347188e58859b0c9c13593ca82cb0acc15581030e6a059429b8c5f18262d6465d839706ba19cc1db91ef23ea32420b2c2ab0e6a0acc38a816505a60b341cb835d241a39e4706834f1e1e0cdc60e8b6318ce0b3c5e54f0f872e040c7ca81110b0a4e1c39590970d7e06f479f4e0da41a040c8c3810b1c1a40f2166cc2b059a31b21aec39726750b4e15582b30e6a059438a82d31cf23c3c5b68c2b18da330c0aa83870ce608241ae4f0f82060efc1cb861307b248348c3810b1c1b3cf49c38e0d0e5616146ad809d1e1e3ca416a8f449c1b1afc3828f3f037a3efc84f91f90d1a2d3c1c28e0c9e7f2d1460e8c47057a3f42706c1bd041238347df835d23f22d8a79ec1110e52356c04e87051e821a6479f42d387863cf461582d3068e2bf279ec3972671059638a8103172a31446838c8702aa0e1c1048673076e05941ae8f3d068a337a971c37f05b54b769eb80aca58308fc15a52bfa36e4f5c3ab911d27a94aee37984db0a354ad6104828b1dbd4ace1d883b919c11d4610483850ea14aa61ca92a8a55f19dc8fd52ab87121c82951c0e505b54a861ad82bd17963944633527d8206304c5df927d18bd4a769d893d7021949f61048e509bcf13346f34e299c523562622c3a1188935c619a8d70a4f746941d089baa45f26f4917927787420dea933c6030cc13f461c38fd1238d495e00c80130161492600b8011016914fe1c9933084c3098498587ab0a7e1d42921cc7b076a2fb235dc6bb09ba0b22920c2c70651349e5ec917d1a012e3e693807f171d48de5ac807f195948d62eb85dd0cf148be2ef801f059148a639e8d5119e5489600b80988b5f0a642d74e5185323942910c6bf05b935e61c391c71af11b6e2cb86daa43f19cc8be5219874213626e1c5971b85070e0818b6d193e33cc1c3807f092e12fc0e1520d8b024c82903c3bf268d47ee22d84ad0945460e338867519113f46074918289e313c40854f3b874e0eb46704f0982063bc45df43818b0a0e020b2c07d02aa0592763c09d1f123c62724c0e91e1137b671c86ab01aa0d5c29c876f0ee21fcc3d084a30d0e089a6f4c0a717b1378e36a870a8a771afc29d46f98df20b426ddc7a11c91361e2b98d508cb30e5c39543818cb21b4c39342cd9b0e0ad41668de31bb50b462c281110e56194c32c92ba859b361c6f68de90412040c03e8f191d8e3dc40528bbf17b236ec16887cd070205961668164859f029403e820905a21dc4167869301a939461da8e509d4301f471c4da9877238e26a9c6230bc51bbe36a8726859f082416792248a77191c39342cf80fa1dd4168853b2789059603e838b02aa4f140b2853b059d14de64f873d19790b4e1698b970e7a2db2169c2d318da1cf464442d380fa055415a8d870412482c9068585240e0b4c3778d53059a3cea169d20b041201f40aa83850de24f140b285370a760b4442b87cd23f636a4167c2d3059e4acc1104da9a4160e0468486730e661b5475046ef80fa05541c281030f0e1dd43d287cd044e088432387270daa186437780e905a60e0467d46ef9fa236a41664619806e1864377520da416082403e8155070a02746a98f3b059a125c679873d1a5d0b361c282cca4170ea41db8d08a40f082403e83851b0e1614088872b0c8e089c3d387890de21b548fdcd390e7a33ea8fcc0e9163112161df84848eff4e246e4877e9cf339e463383b3191147d6104807d0716) (ReplayFast.packedGroup 6 0x31b415a920b0412093c6618305061e0d7c1148d01073a060464f4305841219cc18293890b2e1e7c68087a92792028c9d5430f8c8e19340888cf2849f31b4339920b024e4f2c9e8881d014634042c593ab0cfe1ebc80084b710721fbc28784a482df03bc07584850efa13649bb931f049e19cc1cb92e706320d3c65383df06d239c418781d1066e05bc3c1823f01923cdc9ae8f4a8f0744bc9ae90ec82df0d3c653836907be39c41b58397241a486438b864718e61ca42a385450a92054497a824d02de00dc912477d81de121499e84850b7b0d3c45c44d981de184c242c0ef072e03ac2de8485263e13649e39383123e46dc0e7824307ba2b541dd8299241a1c1494e80110b7747f421f44d981d6121498f80ef243216f41cb87170e3a16ec56a815b077e19cc93d83dd09b22bbc0e8834b241a2b8c0858a9b0efa1e0c32a865b045e08fc1bd922f0f6e1cac2a28ec3032247f4070916b1f991ede0ad871706f61b34380917f0d6a178c7e78fcd1e1a038437386290a422e3a3c1cfcb26ba3f6a3bec3bf072e191c34c8c730e5215143828ec323fa3f2226cc0eb0efa03ba242c2ab01d603bc2de8333090a4f1c9c193b1236e073c35f864701ca01e45628ae3037a1362396c2b32551121607580ef0b7a0e5c2dd8ac5077e0f74242872d0efa2bbc1a5920d15c6251c0858a9b037a49cc05f8f5f0ce209c47e2477d868a16f2396c6470c9a0444588448581d603bc1cb84850b7516f61cb871507be0f6c14283a5077e0eec1de8ad50b762bbc9e39383123e46dc3238ac500f216f436b8ae28b7b082415e838522d2055c5584525870a0af48b444d9870a1ff2077c0ef243505960b281a3033a2cda0b2cb6d032e2f62077c0ef0e6a0d3c59140ef81d6059498f839307be0f6c14283a5077e0eec39a8bff19be321c07781970b3e02943398b9522fa097c8bd8d3d0f5e1eb4696879510b612fc73281890e66044c37283010a421c3c7c582fb21d10dd607c837527310c7e36e934a82cb1cb41a7816501d60f7c39a8bff032e2e541ca894886332d8c0cb8bca861f2efc0cb8b58849f2ecc0cb8b4e82cb1cb41a781650e5a0efc9cf87e307b60df439a8c511976337c69e83b3057a165c37381bd066e19c4399885710b21ecc3de82d718620c3a0c0c20906310596396834325ce0f7c1b082cd056503ae0818165197a0aac1278c01030234241bf83ab067603aa04ac39f012906060b2824f18020aac26c839503020c7c9c192190c8e34bc5928453263e46dc9738d39191201e49598524863f060426c839502ca093c60082ab020632f46a08389063e114c8bd931f25ce34e46978c8919c24acc36186490a4a0af419b8ecb00f2212c0b887b52545060626c839502ca0aac0818cbd18a606049c18647164a4ec48db92e701ca01e429dd27319c1060626c8181077a4d0c18f418182ca040c65e8c531a823b3c0de838509b20e541278c010556322415982090f063794052933b0f3e060467044d982ca093c60082ab020632f45cb838709b214ec90c8d2f097e125c03f87870ee6029c06a453b82ca2e5c08184d9072e32f462981bd0d960aac9068e0d1a72191c2fa86f089b305945cb824f1802040c65e8d4104c6314c18f834f0726040c65e931f25ce322467083af814a0cdc6e9431f82ca2c92131c2ab037a098a127c2ab049e0ebc26c831f24350ebe0818165197a0c7c684833b06fe093c0ad82ab172e486c38b9219074234bc25f849700fe1dd43e683d1074a3cec592920d024e0d1c266814d220e30247a3431f82ca0efc127839307b60d3c592424f82ca0aac0818cbd18a606f4127831f05720ebc90d431f849e040c0b28cbd18a606f41ca84b7063e4e0c4a38537a36e3594027431f849e0e54603424f8206059465e8c53037a0aac3658b9704c635041278d0905720cec592831f1e760d1c8dd431f972e1b2c0818cbd18a60e1470a877d0f9a34bc3d087b30b0a089429d87c0849f0aac6298103197a06f45cb82631a82184c59241c3a2f632b20b2c1030386059429b91791976486465684bf063e2efc2de93830c8e093c3db8c5e849f0ee41558673049e36943c9882903ea1ab22dec103177e32b491b853f263e317a29fc3b9049e02945f6431f82060c7a113c91f2551070e39e8165044e0aac90d81c309b3486448f8de68387059490c8cf3097e0e849068cfb05562db40aa8387092e01fc3c3878b0ee6035457e80a3038637a438a83c50142370c680446587661b6a0e1c2ab038631b2113c22702ca11949a4931f02ca0e4c99d92a91cf20aac5778ad51b1a2ac2232c22702ca0e4c39a82af08ca0d3c934891f26624402232c165044e247c396422782ca2e241138393241a4d24155810302162a6c7da422782ca0abc1c98b8909b20aac906853f069e184c63d8e79254233541c38d790b7a1e043c387850f5220a43da8465066e07e40f98205044e319a232c4d9241a16f42328c7e99ab0aac5a78b631b1a2cda63fc3871af231fc3c286bf0f6a1ca416b823f03d21c449868f3698f70e4c973853e844f19cc1db825d04be0d6c06382dd044e1ab25f6d2d90b5d11966bc807f0f02490c63d846517d916f66bc80e90b7931fe6bc8fd10b7b1e0463f85bd17e930761db824e98134a6c01b82c5021d14fe1c9920d055e040c0858a9b0a7e2bbc56a867303a2))) (q (q (ReplayFast.packedGroup 6 0x212e1458c2e90730a541508c0a905333b42968cfe8ffb0da41af82f48fd7005c004809a8fc3162439747c9887e1be473181f51c551ef63de8e5285f30be492a47c78722492a03ac07506f51f0682281f520591ef60ff82031d051b6e72e86da8f73159c2b28cee8007191c00147b78b1246dc03787568f4f17ec20647a396e233dc03f8a608f0701fc594477f8efe21c4144886a8eff0a8414a89168163001c00280b08efb1804203474f8c0235a2384c08100fa2cc237cc2e71aa91bbe377870903fa1be2384c2050ddd1be60fa90888ddf1bbc0fc81e921d51bbe85681f321211b7e2d389b307c2275236dc6db21ba081487146db83ea07cc88446cb825214720d0d35126c2069c0d089e48d73079c80e429180fe2cf2147c28f0522301414e8a26851f0a9c14746b780aa0532147c28f0536284a2d5c38d0b550a461488287142917d68e392b119b9160e0088005021d16062cc8117031114ee36791328a1f160437744d9810619342fa8904890b42c439890b488e7020c326877e876719349394375a03e4bf48294339a78e2f849c14331a3a60542196c54d274a000a12ec6730b3e055c15e83b30e2a0a343a8820910ae1e3c3d58733030a0c2412e43198cea3e62187c1bd193d0b5e9bf82d6861b17dc2ff87088617160c0bb43058d1a3df2112d257044a178a178c24f0e9d0b7e34686871f4d03de04880f702e10b6e1058d9085b34b4c0e586030e51091e003824684e7001c00280b2849f005c00880b0844b021c00d80b083b3267c3039292831b196c369872882df45249c3872681d73c640de80ea81df1ae416440eba4fe4072057c0eb015e27044df816f031a0e8c2c493c727064f5c9d891b70d7e17fc32380e500f203bc90c8655011634bc59293b302ea03c465e8d39004215ac0ec8d0906fe35441e687eb02561ed48cd8ce083b306340b780af01de4ddc59240ef82de03ac0c693b127ae4f1c1d181590e2e02bc4df89c1164a03c40ec8d09033a30040778d0918a64ecc65e838527624f1c8db807901ca4e0c32386bf19124e243d187b5079a06f416f41d9815e314c0b7818d054a2c949d98cbd236e01e49d880e52706191c1d192e70a7506360b780af01d62e5c0cb81a318022c943098d0882df486c0578d4102de08940c6931f19120e549738ce11cf207648bd8d2f0c9215c41a7934326920da41ba8cbd03a20e2415e92ab066e211442587b90f6a0c2c61882da844b05bc0578d4118a60a94325818d08a634e42b681d9044a08249d08c8883b30d3c0ec42259a823a147138d9e83b3114c69c86bf0d86350c65e418d815e2c920b7c0af01d62e5c0cb8c01164a0efc9ac80af01d62e5c592819718020efc9cf8cbd0fc635042ba838f18a61b2c152864b0b7a0d3c1ef83db06c20b340de8ce1044a0af493983370f461e9c07280e90f6a1f2469c82d91aa21afc697870b0e221adc41e41318b3602a495740af8e7a02ba077c273078a4b74172818d06f6084409240af826203bc0579383236e08d40ac83a10e2e4f1c9d881d905ca0dec0b78cc3011625bc4b893d7049e03c401086550bfe162462285e3060a0f143388de91a4e04b4178430582de25c40778131015e4e0c32a93c70bfe25bc2c48c450bc646dc11a815907421c5c9d881d905ca0dec12793b3193e330c15e808b27ae03c40108c6d078e19cc092833904ea3404178c41d0dee148213ac3b30dce1b6c930830c83b304c405780ef236e022c0b7896f12e24f5c9d8824f01e200849c18655278e17fc2c4812b82560d1c6228a6d0bc6076419640af82de03bc098921919e612fc1d0871501d60f840b28b6d02aa01fc2b9827519860ecc05783c50452166c338845b1a021b6c42b87e90f8611cc2698647244633ea057c16f01d603bc09883e102ca2db463682990ce60e8490c8cf300fe15cc13a8cc3076612fc4b78971241a33ec17882dd193e1b7c1a686d70c2a1cac32386550a8e151405786db1a0204a46c1851d1c12147a057c85b105202ba16ec38705b90bc61d9878110a61ea436d8d012792028c12fc1d104bd09d69e5881d014615142c591c30c8e19c410ccd5124de47ea098c16f01de30ac10c83a3061e46dc03c8f89276203940988cc3049e4ecc9398c9e849f05bc57e413181de08648db8079278e4ec4178816f18560e8c18793d712de25c409893b3193e0e141278273270630ac7c482b9037a37a47c184b7223a12040274273a76203c496e93ca849f30ac7c48c6d056a482c1049389049e1e7c5ec87a9014a4eaa098c0ef01d608640b7896f12e249741e191b7278e16241d181590e2e483436b929d002e004409882c50eae3aec0c6837b0df209cc198421982de30ac7c480ef01d60f840b28b6d21a205541c58305078a08a42cd8671096e340413a8cc307661b6c42b87a10f660c641ce8c9f0f8e0af410c8327837a089216ec56f262908661c586470c9a086467985850e4e1afc36a82dd01d233ea18cc16f01d605941f08305078a08a468080ef1f12434433884b704ea330c1d986db10ae1fa43ba8c2b16da0e2c187920d19f615bc0b5922901d216149918c9e84eb30ac9e5831906c20e7464f82b9037a0d1c19382751e86366c8514319903a151461591c30e560ae436b8c9f270e06f479487e1009d0c160b78c2b16da0e2c0aa90d101d605941f08f8901de) (ReplayFast.packedGroup 6 0x3a8c27284e31b7a4bd477640cf819e1b7c2fe883503420ddc1b78717204609ec2ae867314d60aac7558e2b16160d1c4bf40cf8bfa20d40d081b31c02033c73586df8912132a067c71b0e32033c43f81ef0bc61894723455d98f21cd463b42e98e361c5c33041a18dbe068461f8625233a10a48a982e90dd64c042198e3703e639ea0d0c2e9034112262ae854b18f60c3c24744878aba152c2448115090d1bae2a585590dd51b7e22282e908663ad2044cdfb0192058c04480010ef21db21f0c3e10dbe277a672cce11c39010e66a8043119933862ae854b02a60ebc24642e9888a335421d8e9f036618243a78e3f0852454c70e919d19c20ba47704ce185d63382174c5590d7e20f41748ce183e63a0a66ac1b30bfa32ca661c6791dd1317e3548e5a8e9f1c6c38c83ed0e9d0d9e354868f1cd5010e61f8e630c523b740218d670486317a021cc3f0c523b74731837706ce01e412580430d2e3b2265dc6871db932ce38d871907da354a656c2710cfd32a63388c7899131a147454c8788d648ea63dc71b0e2e31ea63fc71b27e931ee11d8efa834310ec2198e9482cb06840b28a0d14ba06644fb4c6d8d223b4262fc68b1db1014e73d80531c5d311e71d80531d6130fe38d871903660fac30485e2986b454c26392f2984f181459b4c2382124e7c0874c078c9a192c5384171872a05c25f6c1fd03ea406a5d9c1a3092d13260558ed6880310042644727873a15ec99145f78b460efc0c845c38ea614242e185310d92493c40345178a2e4cb228cc0290993188431c44c188ba12321d7c2391199009601280c900d50dd62848530861f08e46ce4029880217ec2fb85fd0e061bfc014830f08762eca187c6ff0e0617dc2fd8029080210ec1d7402989820c3c20080290bf617f431b870306ea2bfa260c7030c6e17f42fd8401061e301c39e8519029e2c9a1fad01f03d240ba187c401005217ec2fb85fd0c6e1c0c37f93830c2a143c0c683810e4e15ec18782a9098213243a383f5067631b21faccad07ea193415c9112899313243a38cb289930cec0de90af0c9a1d1c69144c189821d1c62344c189821d1c61f44c189820cec3a38c1289830fd425c84c922490c3e1878c270a5a30aa187c29f061e326c67d8cef16d206f42d684d8861f0c3c3268c9919e606f4260937c861f0c3c1fa852d19e50c3e85e852d061d100601485f70bfa18dc37f8bed186a33ac9c186150a1e0634394838116ca325c6738c2319ca03a40de80830c9a3f0c2008f2e986b1bfc38186370bfa17dc2fd8bed18be1d1c19d93a90a1e0634393857b1a2630d4636c1bd18cd317e39e8c5e98cf42cc27190a898bf348430a8caa97db00a431b874326d52ece62f81f921792e5e2bc931a875f44a438f912686eb319c6034029875e1bfc2fb8029169e0dd44f04a798aee13e21bac3af0c66188437f87030b9618dc2fe85f70bf600a41ba8b4f176629fc5438a790e762a0a53ccb97075e18cc31086ff0e06172c31b85fd0bee17ec0148375169e2d645b1931b14f215e453883f521ce07a48544bb38a5614a45418b5914f12e5e1d786330c421bfc38185cb0c6e17f42fb85fb00520dd45a78b9715062d645c78a79148214a419b8a7f0df629425cbc52d0a5629e453f89e115361bec520833714a12e26541873b150d2d8e08e814e875f18cc31086ff0e06172c31b85fd0bee17ec014806906eb2d3c53482ab06ea2e5c5d98c37195206f4850864d1a1e2c245c48d1d0e7634821bacb4f16122d3c5c78ca914d20dd461b8393055e2fb4934933118ee2f9c1d78ccc86eb2d3c534821705660ef49a18b79169e2e3c65481bd042e2d8c0a7864d023a343c5c48d1d034a3a3c1ba4c678a32053a62fc71f217e07e48944c07887610cc89181f9216d2f2e93483df07260aca5d9c3910ffa0f625b1c14f023a2af655e81f903e6424a55ed0af03d243b2014c5fb0bee17f438186ff00522f2c2fd85f70bfa18dc2e587030dfe188455e8bb316c6301c618c74118131cd45424c078c421c0c2e58bcb0dfe18dc2fe85f70bf62af45d98c0516c70e4c2bc8b6326ad30163a080ae97db49a41834bb38c962e243a080af143d2af63258bb3157a01a44e64abd8c962af25d9cbb30e822f8605789de979718dc5e586490f7e1d045f04a63898213145314be1815e29ba5e5c6ff0e0617f42fb85fb005300a485e90d90e8210ec01587d2805307e40149127226210ec3a087d2972b20ac37d877a8fa7138c3e94b898af24d241598b5917124c6c2da83bd172a15449a1848f0c3205425d9c57907262d8c1ed4b9787264c925b1c3bb16c52e5699886fc971f0e443fe83da97131ff49cf4b6d8aee4c9a5acc57716b12d8e98d86fc96b313e42a785b4969f0e5c3944b378aee4602198c007000a0cc2594cdaf16474ac40c24b11857e0cfc9a54afd8c46107a181c0ab0605059e1c3816695df015c9024ae38772062256ac1dd23fa171c97c418d874206322c0c3b10b0114361ca9268837715dc3b040e787c6039a082c3b90a19037e36e81bb020a4a9c06f84fe958b0e2c0b44ab1874a0dea54dc34d1a6d077e0da81de936707a4870458d8b22164c2c68bfc92e316442c98a1092df016c9384917814a375a45cc0c51d6d21c61e3837a884b0174212486b801e001404b474f8c62178a241c4830e9d21660fe81e921f5)) (q (ReplayFast.packedGroup 6 0x38fc3178ee506421f943b380251bf50226043919d0dba008a029c087233a008c1758c3f034202247418cd50c421894226855d1d22014c8a984df02310226043919d00460bac0448e7b088e1b748a940898046021c8ce82eb0c120fac0d0871b0e3201340448e910232137c97981f508fa38bc06f9245191102260118087233a0bac61f862f03ea38ba011c087233a233410b80230c1209ec2a5855909fa30d48a9844d25e6118c04a847f08fa02241f5871b0e320c7477681f51c964914375431d86960d341f08da109ce1b7a044c2cb1b723b846b384e7004e0222011c08700460c748a94023810e008c18ec44d0e21008e38880870046137c61f860b0342335430f86210c4a0c7473d8e871d163a4471783e50c7a0c840d687df1d1a17bc35885c4863b1894310855d03e6013408c8e4e85d33af42838ef883b31ac494f92510d91010e244808703b20ba418e8cd50086054c76c431d810e30fc75c8eb502a618942438e5a85d3021c0ec848905d23ae40a98c5e85d30ba42538087063a33841bc92f285d30ba40ec8087187e0d9c0218eb51cb6187c34b8ebc86cf0ba40ec8c5f063b021c61f862906cd0ba60ec8489010e054c75c8e8719aa081476c41d98912129c0438c3f0822076467281530cbe187c22b41d98e36021c1f587190c1207649228c3f0c4a0d9c18e41d983b21aa434b84e9010e30fc30f82e883b3021c61f919d03b20dbc73141d98c3e0762274ce6b03de391a244c087187e1a6c24486a30d12398c30f8e6a8913129c0438c3f19ca338497983790d1213a422b8629091113a630f862509273a2c0f98e4686f3021c30480410a9615646fa436f86ee0de41b787bd04061f22244c69b0d123b7218ec4931db907662498e6a810f13cc0ec808703421c6c38c854b0e2e15640d985131d2a3ad41f185f10bfa1224980831d1b66140476091a909d21f442e185e30e3e269a2e1c60b0c3e18843128ebd1d8a38dc31e86b1035a1d22244c0870b8618d40438e7b03b206cc38c871b0bfa178c0438e9503fe07cc72d8e3709121f646868d891aba11ac05e88828b87483c2aece7b0c4a07cc71b451383b233542798c7f197513ce34c81d8863b1c6438b89a283b3021c0ec8eb9063a3ad463d8e5b0e361a4475e8513090f07bc71b431d98f6396c08a8d5d0c061c6c38c81b3019607bc71b86250bc63a4c44d86711d7907660d98cd503b23b643018c7b0e9e398c174c1ef1c7d076638d93f505d231ec7518ee90c1a31ec01581a10e361c640d980df03ea390c318877b09e6076417e831d1bba3bb40be850b10250ba60d98c870e9e180c4bf4087810e121c2e182e91d921c6c1018e5f0cd23b343428ed10aba07d471d42e9810e121c2fe82e90bfa170c4d580870822068438d871903663b343b685e30c42189476a8e3b188e1eec6b18d9d047207bc72f47bb8be21eec3e89239253d1db62e180871d9a1db476889ab0bfa121c41f8d0d1ac611ac338899c907f170c0438ecd0eda3b443458e5e8edb1c6c9f645c38e362c649f68b19010e121c3b685c31db220fc3518e62907f32b463b45c3963220fc2e18087090e1db434d81f51c8520fe58c883f0e360ddc1b786790cfe18ac13c483f907e321e0fa82031c5531de24a8d8e9633124c04389ab090e1db47748b191dba31dc3518e6a98ef17f43b68ee90be206846868d6d005e1eec3ed8767009a03340354b198926021c243876d0d363ba24d5c087090e1c6c38b8b191d3e17f44d58b191d3e021c74d871b0d124fb475346698e361c5c301823b0cd12c660438e9b092612547538d85107e07d471949ab8cc23a8a3ddc02f190d1db638d871724cd197e2498ee8810f021c20881a10e321c5c22a876d1d3e01343dd860725ea197c6dc86e3142e1394175814d02323a0c77281f3023a38fa3ddc0870eda3a7c20884550342152c38b855909f23b8427188e11a2a1f443eb923923d60c841ba8ee51bb2047471f81ef1cc631ec38f8ed88edb1db40fa82031c66395c2e18c7b1d4e1a14751476d840a021c38c87170eda1eec4d1c60725ea0bac32f86e28f77021c20884550342152c2ac84f90f7631ec38b82031cde138c68a87351a2d1eee2ac854b09f2021c208845503421eec4d182031cdd268e4bf871709c61c7c68a497f8406399a3ddc5590a9613e4043841108aa068434c8eed09c607d468b8e430b8619c4774476d8f7a31ec0fa80df1c5e1a142e18e8a8dd71a1477a46df8e2e2c7458d87371631170e38d855d84da3a0213dc03d2199037e1028e86819f1a1c0be4087819e09ec2ae855308221564372851b0bfa1c6c38c854b036618d42f18087003600348e580df0b86395c28389a309ca138c6d592f51cdd170e2a984110ab21b9428d8507055622222aec27b019e17f40d0871b0e3206cc31a85e3010e00348e5855d1cae3ab438181ff1ced1576165855d0dfe1c0c2e1811d1d5607fc0f78e2e8b871b7c0ff8e6f0b86373236fce8d1ba2170e2f984e30b851576739855d0d8e0d040ff8e908abb39cc0f78e4e84f7122463d80cf0bfa1c6c38c854b0e2e06cc31a85e3010e006c00681c9239608e406f827b0ce2157436f86eb0e6a265a375c01b0e2e192445f834d0dd635b46ab884303e6353a375c46b017a3a9c3dd8d848dbf225432488828abb1c6c661427b8e2e26744e389ab0c92) (q (ReplayFast.packedGroup 6 0x5fa006c6690912003415782da801b000c0bf83ef001a000c0bf8501000605fc30680150e76245200ac299000605fc2628489076a02940c387930ee6035424386c90e7648641b3400d801a18ac001817f0e7617a2006c489069e3a4c0ef86cb0726005400d83bf240e184c0c9848922f6176c2e686610fc60efc74981df0d9605641c985d507da007c00a800d0bbe46448df81cb1d7608b409386fd05922af41bd837905d21b7c33985aa8dbf267432489c68c573a4c244801b002a02cc001817f09660fb48bd84cd1eee41c424d9064847b0eec11e433d867a47fa0efc4891d2617540ef83bd055e082c3158d9083bf007c00a800d0036077a365c3bd055e46d216dc48907264cec74985d5077a0b6a244c00302fe122427946c98e7623b211ec33d047919a6309866889130d3c0018489072e1ab64a483de8d13329c1a78c8e8cf3000c0bf873b113519a600184888cbf013c0fb89b287970f2c82a4659a11207bc84b462b86864272313c0a707e111ce1c584728c1b16442c989148bdf37840c345ed8c9a27ba2f4c89b033e2452280c50110ca067c4654501833614022d5c92d0c9224ca280c1a510d111d625d8a62885f0e848e143f18ad2069440d43ef8e7624da1b7c6dd19490a6e0de829b212d0d96255937a86430a4c21f421f8722087a0bcc3a302f10bde1ce82f6860b0efc9cf42358b4a1b2a10fc3bf2689076e001817f815e223a04dd1fb0fe61e02031ce8f07e9000e031857b01360d9400191c28137026c19085b90bd2006c00a806302fe02cc2bd87170bb617541f783f10ac219e444d85a103b61cf443d41db9112226c338817f10d20c142ed85cd07da21b401286650dfe11d443980ab1f42141c7d7417f8af61c5c1f783f10a01026e03187170b720dbc263857b060a0054006801b02fe16d42d180b303b6026c04c891f27064f1c121821f0e0a08d439e842e846b23e405382ab0f31087e03193c7060a1c141ef41db8036005405985db0baa19e42bd87170b9a03242f686710cca21b421740c98192030c783417f80c616e41b784c70af6176c2ea801507de0fc40ed867902fe087c2aa91b90ce2365405e8d6a843f176c2ea86790e2e15ec00a83ef07e2006c2b085a3016619c479280bd1ef905fe38b857b060a00341f783f10036494c04d80990ac2247c9c193c70b42168c11a86ff02fe4124398904c82ff006c00a80b3055a0a640bf88ef0ce2029c7be417f87da007c00a817f263e0f044b681430085076e2dc836f098e018c2bd87170bb6175400a800d07de0fc400d81db24a6026c2d58561055a0a6433c85a312fa24dc059847483b700540ed91b902b2056c4ce8915043e23b20edc57b0e2e00541f783f1003615848db899d0b4623b405981db122916ae2bd8717060a0fb400683ef07e2006c929809b0132158448f93c70b4241044dc86ff0a0e41321b7c36f06090fae3b08306820b116c25681048433032478241db80fe387a032c0c901860862031c5b90bb6175433c8305064217341f6800d00c626344e384c70e8619844ce889b12fa1924155806520fa41a48238675093624dc7bd88c5263e1f641a781c9157901962dc8321131a226c18282ab098e267422d85710c92129c31985cd001a0fac00d80650cea24dc98f81c9013624a404085ab1e923d4435f84e3069e076c45a40658d5a0324716882680c7176c2ea86790e6a1cf43388977112a018c2dc83211312225418282ab098e265c338859b094e18cc06188bf23f64d241a787fb0fe6053c3cb882502261ab4571864d121e248c1578bca80c70c142d3832107da0fac830906b00ca018c3e991a121021bfc84145ed8ce219d42178475126d0c1619083050bda17bc4af450182b61402217c89b12fa0fbc1f8842f033a15842d189148bdf1cf44c6455d8dc61c42182c5ef0bda0c84182898d0aba168c2da857b0e6a2622182c32111ae23f418380a71ef23a4c18245ef864217b443f45e9898e21fa2e2c3bf25fd170e1a487c68abb00546e045138b4646aa280c5a30ac113ce39d88c487c31d1c1f044e98866111421d91368913121c4de87351381121e39d8741138d0f8639d897c86f3264c32489b0864310cc190436f8b9a175431c436780fe2672190c3eb07da10a42ea85cd088a10ec31c9136863b0f140c8431780fe4c5a100c0e51b5d07b61c883dc83b70fac1f88a7883b31e2c33641a1862e076a08cc63f0c8209fa06fc5c710dd0226312879c810f120c18d817880a716a47bb404380863f8c285906c808714242838fe8804b15ec32c4023810e010c01180251cfe014c26f92f319c2397c04482011d9102260118043010e014c26f92f319c2397c0128e7f187e18940f68e3a80a7008c0218087187e06840298ec919aa1884312808880a7008c0218087187e06840298ed10c5218ac31380899d62311c08c8ed480a7010c01180251cfe014c1008e5e80a7010c011808702a61a1476640258086008c043919d059630fc30481a10a961564175827b1da613f46da92f309ce338472f80251d9217a463686290c56189c7588c4703b23b52012c087233a0bac304827b0a96156427e91530c6a30fa011c023040a014a011c053010e467401182eb187e18240d98025011233543a781f31c7d02262ae8eb4804b014c0438c3f034202248a992f3089a11fc6b3804d03e6) (ReplayFast.packedGroup 6 0x3dca00ec77f00f6004c00e857d0ec216d498d855307ea178c1a787990921178e2f1819d03c90fd62be88250852004c2eb931b239a1d842d381b5003a06cc3ef8e8f07ea0d1c3818143252a209c0f49021234240aa413d031234240ea412c5d70b9e06d40d986390fbd204e2bc91988fbf2fb481a81e920491f261d5819d1ab11e76472873511d1086606182188eff01ec3b6c8910e6a225a3abc00b003a15dc2be810e8d07029c71043238e7a270a0f2c9730e6a25e203dc57b0026006403d83a327064c140f287610b7205dc24080b30eae247c9a4882506462214341896486470e8c2bd931b036a004c00c80b30eae48d448f827d26920c8c341873d112d1a0e0da923504fa0674341873d12691a0e14a8ebe864721dc4b4897912c21ef449541e580f64c1400e929c8177055c2ce87de80f701ec005801d0176041c34181e5064622c40f580e902f61c5c009801910c2065c8e387810f1a02cc3bf80a707421db477e477f836e06e40538d591ae62ac20f2c57b0daa13f40f285b2864702ec44e41e586460792341c0bb0af616d42d188a08647143c36a847d09fd07ae0058019012e486486341e58bba173c906850f0742199205dc57b0ec21e7438b81b7037216d42aa81eb0f920d1c9d1832301760f04413837b10ee0e840f240bb92f217742eb8013003224ac34180bb0cee02ac7ce432383d6204c0f583ab00f60dfc2bd87610f3a1f241a393a3105e004c98d85d70b6a47342c585550e2e06dc0dc8019209e14242838fe1030a41643c683230f960dec1e880b307420a14964877e905f15ec98d883e8f9315ec98d8761105e0d3c3e4883f92d21cf44da47c98af64c6c3b0882f069e175c2f086fd003a004c0a181eb002615ec98d85d7239a1f24021483d9e5a3fba0f5c57b0ec201ec98d883d118e002c00e835f241a1cac480810f01d207ac1a3815083d7244448385d7036a17840d988f3105e1bf437387051f8e3f640f58fce8f3b0ccc03d879d107a20fc19d88f4907f15ec1dd931b105d20f6653882591ea1cf4488479d904a209c3ce482f8bae002c009801d0bc2050c37e814b1bc6043a413cca70f912096199800b003a0d7c906810f02a11f263e488138332067443147c991a6065c43b47bd8ad60412281c12f0a0501ee3de83330af6002c98d85b912961f2428786d516b201ec38847c98af616d42d188f102ae1c542dc84a70b1625144a184d30f920e8c9c181770c8e01e424089410ad61f7e22d92e08f93229c0058013003a043c0a5814327461f223dec7bd114d1f762bd87608f7b15ec3de876111e11ef62bd85d7002600742f0817b263625143de894b068e0d3c49c86fd028624ec37381171fd2067443a47bd8f7a48344a1815702f616e438b85d7036e004c0dc8019128a134c2cc8529127a131c8e680b310ea2504053856b08b636046bf8f9b0f860dec284878f074a06223e4c73d12751ef61cb893b0e7a252a3ddc8c10e6a22ea35cc4c70b710d0e0ac8717074646920f2c3430d7207941a28919054e1eea0f2c00b00321f0404b879d1be2079415c879982b21e6235cc7bd068606d400581b300320a743e0809702b21ae415c83bb072a46947478df08d731ae40f247c1836a06cc78a8f1703ce3c6a3dec345053a1eee15c87ba86871e741a1479987760e548d243438f7a0a743dd87bd0f321f041a182b88f83020415c80790eda470445643d587aa46923dec1b503660fd41a388a48f7706d481681b303d240720f2c1b50366407c81781e520791e760da81b31d1d1ae60da81b30d7240b23ccc1b503660fd23b6c89d00fa22923a7c5490c891cbe255934c8e3f3adc45c80d301963c0a375c08100fe2d22374cc0714321924510443184fe10c413c4099801e001404c46dfa6261b8a368c7130ada1f0a365c3c522d9026e04d84968963165425884a588261292001c3c5000504160ab81048d930e542be92f10cd245c233cc4dd0266147a334c5f70bb6235a315c07d105e4f32306c4fd1caa13e22f4c0791fe1000e2d1916d000606422f1c90b0e8623d22efc0af1115176e0378037000517562bd85a3074645c497893d722da064403780028b9b0e84622818d238619541f045b780b210822d5c63f0c520f822abd075018e3dfa29dc5a10fb914064249312807700ec241840f0c0a1cba001c00323090cc6001833089e7000c29d412b800604aa092c00302490b4600182d08913000c36840ad800602b2109c0030425121e0018dac8863000c218447980061ba2221c00318210fbe0018a6c87db000c8e943e18006178a010c003004106c68f485d108c104062ab8e1d22a646740d8918b02020bac41e41b183620f8470e84791e3a11dc83280cd0882275a0d8ce1d08ee11e42af8551008223348ce860907da09ec0d8855f00464b1417643eda2a638742ab919d0dba20f20d8c02320ca3c748338203040a03340fa84432082413c818822b1ade015c02d8269031e06c47ba43e18006387422e919d0c1206cc31185e31b06107a1bcc03d258d0d9e23e917685d30ba43258649181d0ba6657864d18290b6e3388cb4845b013421991a083bf008c71581e91c21076e33a86711909064e33a8ca882ff010446691a32585007e004928a80371f0410181ef2069005619f92d08007076c00183e0801b152c2a985b6800719e4006800309e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c000806b00ab01f496d8ac0806b015403a82f080670ffc018c033205600c40fc9058806300cc81580351f7a3e1413487051fd21f5c84280d90ef200c2019c0331c0a021482680cb018a3c9c7bf803900ae19e2042c0330fb20c3c7bf80bd1e4d00ce042810120c600d47de80330c4a034c3ec8f7f008e039c3b18765100647ac134905903f240ac9078429089641b4272837509363fa473a908281cf0404084906281a7040483180351f7a00cc82680e71efe011c06987db0ece042621d806a81a7034c82640e7810a040483180351f7a00cc17d906d085a013403587631006034e13481ff20b1021683a80d30212416424a80351f7a04048319075086e034c084905903f240ac01987d9061e3dfc793804700da11a4035876310061da491d80850b82039a069d07501a6155c3ec904c82133e147f480490202418c21b80351f7a00cc0358763100646a41154035831641d408090631c0a00ac21b81091fd2012401a902b06f24bd402b90850aae17cc0358763100648ec233846902fa04547934035831641d40fc803520b104267c290590c4a04246e2418b83ba1894171844b03150b8e0ee8505105618940c5c0431f0a062c6e241dd83ba040483182690fae47ac38290850876138c29842698202418c38288e1210908ae3829084806b04048318437006a1c142d487d32109077682c81dd20da042463a41dd8c4a10440c58aef240a37140ee8f7f026a053c2908ad301562aba0c5d0590213381470381f903fe40ac826803d259a472c13482e3232904060c5810920f608ac815930120b2381401f81011fd221d41ff41018316042483d822b20564c0482c8e050226053c0f9903b06f2015c080849583fe41321ffc1f3207508ae084907b0456246c836422b821241ec0fb81e9209a40ec3ec86251efe2474445410987fe042441881f52076139c836861108521a6c979805b09be1d4c7f44109821241d40fa903b09ce41b424a8f7f00ae08ac43b410982120ffe0fe902a821311ec23f883107fe0ff40fa903b031600fc34d827b0022016c0a7881f02111a6e1158203209908ae0c5803f1c0a08140fe9059045640aa273c831088e41d434d84e690ef1aa4826469b9062111c83a86a9209a384c34d483183161a0431987068d1f182413d44e78d1e420a0c5c83120f638140c5906d09ce40ac43f81f52075139e41881fd20f5062e418907b0316081482c418b906241ec3088fbd088a21dc8268e0503fa40ac020899f210a139c3a981f51fd240ec02d822a80eb02d40c5807490ef20c4353907a906320c4826887720da41fc447487790ee225c7bf483190ee22447bf85fb1062113441a891b2106126c83648319efe41d424a8830912321dc7bf88911fd201748368897911617ec22688350936420a448c87702260524080902b112207a481d48919efe189402f891d20da222e24a9074820300147bf830f1e4e02f4080852100862772080c30f013e10443118449241224748a98101240521de43b800500ae40ec0f4902b03de225a43bce05111640ac43b903b0082224444bd04d259a472c44ace0503e6416495e88269123222c8158e0510ee223e0f7903a911707a481d87d903ee4132418c83120d91a6e34d817c911315442a792271c823d8a442c57108b6150a441c64901751f861d187e0827f0024002813e8c330364180811a82db05b430c448986821222431c4b510c521fe01192c486f3008c1bc487b82b639a2264c28d099103b62c980ec90ef008c972487580464b7a33cc023258d140e1a385028bab169433c43438686175219ec3bb067921ce1c18bb290df167c571421386d6084a434c6571a9921960118e0a90c3008c708412b802604aa221c3c10885039e01980e683030e140c04489878212221c6c38d1451209e0118d6e8df30edc73044878682121a076c19f01d908ae011822a86ef008c37c431f869a0c7a109c37704250dbe54d88cd06dd1e6638b92768cb301ec0f2865900f60efc1de8773104e242c92b87991121209e39a891124ae225c3ccc0a51ef91dce4988735126919662ef85dd0bae496a2efc07b03c909560fb865883d70eac6b88cdc80f701ec0f58827111507ae03d873b112d01ee0f5807b10c107ae41385de80f7209c0f583430bbe0ef44348865104e01ec0f583430bbe0ef492b85dd0bae19ec8db8079036a1e642f180a50f263dbc7be877304aa0354253805290cb209c03d85df033e1e620f5c1eb0e2e0e5c1de832d234907ae41385df00f607ac3ccc73b122107ae03d88690bba175c33d886524ae178c052878f1efa1dd43cc93cd03d63bfc03f873b1332486449248698e7624d2432c1a5033e231a431c28b01520fc2430c7470e7625e2424c387092d20fe25f882f9c4a37e2413c72700391eee488819711d101ee0ad871700f51e762f180a51bc11e66467867311d11dfe055867509563e920dbc1b7037237fc700837a82f316240bc4757803a1cd43a089be8cc319dc055917c8bc7164c0cf891687eb066c8e343238cb207a486e407b877e0e5c8d2401d803a01ec3dd424d8bba173c0db81b3218e1984126401d803a0d3c03d81e583ca1d0c191401d803a1dfc03d83f50eae05421fac01300321d8405992350f3a0fd439a890b014e19c4248c1971ef90fd60098019016606d40d98911014e065c7b68f6f03ce) (ReplayFast.packedGroup 6 0x226421b87dd07fe119e39a8892886f0ffc1f6886687ff16e41f684a7098e0ffc2bd846710da191c3ee88ff12261c542cd843702aa13fa21bc46b0b360f8c1f283e7237e01e4338843708e111ae1f687611191119e1f683e507ce25ec4b188f70e2a166c338849d0fea119c2b9851311a9119e3f483e307ce0cc4237815500f246dc46a43ff87c60f941f383ff12ea25ec233896287ff0fa41f283e707fe23fc4ca899b03721c4c2cd867111b612740aa857504810ffe1f183e507ce11ac46b83ff014615cc03f846f0fce1fcc24f85950b3626dc3f188c288d70f8c1f283e7121a244c233c5710c9219c42cd846d086f49bc24e43ff83720ffc33888ea87ff0f8c1f283e70372235c47380a30ae21924250926f08d90fb62dc84c7094e0ffc1f68467113215ec0ab83e3086e25ec4cd859d06b221b423586470fea13fc3f488eb08e201e48df431787c60f9c4398573062d110e1f283e70b3a478c0c34437886e0fb41f283e7094e16742214467875610dc1f683e507ce16742dc84a70887226405391e31ab110de1f6843712f6067444c443787fe15ec1f6859d0e3a1ae42dc85b51336129c2d0846b11321fd43fd8197014e1fa43cb846687db0fb42cf83ff0af61c741f283e70b72129c2638881014e127c3fd87971aee4c6c21b43ed8b720ffc221859f0e3a0f8c1f384a709ce21b423583ed0c8e1fd42b587e908d9139e39e88788887118c2cf871507fe15ec0ab83e507ce139c053849f0fea1fec3f483310f2e15cc2b58d77033a155c98d84428aaf22a44b3938111a914c6965846e89ff0fa41f3857300fe4b8227ac3e907ca1b9c28844f387de1272244c73511d50ffe1ff848889cf12ac25b888087ff16e435c84a70b3a0ffc389815709370f8c1f483e70ae2203c3f39364892b15e48eb4489917a271424485b9098e26542b9856b11ce2694249c4530e7a25d2244c7150b3a055c1f483e507ce20443ad85b9094e127c0538892890f158c2da447987d20f9c408875b08d70f941f3849d093e029c338889888d34c0c4084467888626bc47388bd0b020e54973895888870f8c43683970c8e11c403c92fb11c6227c2c092e711a110de4ca8991110216040ce8953115e4e8c4b143ff8e6a266a1f7c4a70b710fb6449938b110d0f861c8924687ab02b40ca438d82062a0a1bcc07f122e029414c8de085ef0afc17b437588ee13d4404433187ce0fa43e1430b8746162495f42fb96de1cd45b842f388fa1df2178c5910b262fe2175c08104120a2c3ae838c85cf0e8c3db42e3a26a07cc88142e186964e2c08542db8a16141c80242d58042041c086808b06150b4601e91ca84d30e7c0bb424d86d2469a115c50720d50896405883a842b4014283900680a30b543aa400b801601420f5c00b0bb5079600585aa83c3002c2e640038016000a0eec00b0cd106e600586c8836f002c19841b5801632ca0d9c00b09e5049600581248343002c24440ad801602b20c5c00b090d042600584428203002c1f740e780160fb2069c00b08f1031600583e08043002c010407b8082267a009ca5713e20664503400b80f6004c2ef80c500160f7c2ef40cb8e0a429204bc57d2509021686981fd03d243f203ad0b103d243ba00ec0ab04123aba00cc37f03d5004e00989bf0e6a26ea009c7410025002e03d81e5003a01ec00589bb00271cec4e1400b8026007403a807b0bae002c2f08019010a23940cb88bb12161f8c1df88d7266e26b44ab80cb055e09c4490809700fa270c37e86e70ce23d72065d3590565021600e807b00ea17742eb85cf036a17841ca89c3019624c433d8673010a0eec1df8957044a242c0e880a51f1d021603d89311386031404240cb872a15f42eb85cf036a06cc00c82af1b461ae431c80c50ddd004e00e807b0032004c1ca857d01960abc6d186b91049032e4e185dd0bae24c433d86730cb206da009c01d00f6239403a800b003220940098921012e0acc03e83bd1a8e35241ea87c08027007403a807b0bba175c009801907260abc1268931098e19f405a926a803b177c00e83910ead007603a807b0bba175c2e781b50bc206e40d987350e8202bc06283db07760efc1de895b12221dcc11280a5003a0bcc0e88f6f0f7603e446040c586960072042c5dd0bae06d40d9867b0ce6124c8d28e891c8a079c711407580f61db2035c3c50f31015639f8a8680a30e5c168403388921a02018c7eb253900067038e05000241ec101904d040a41640fa903b03fa40ac018869902f900c6301823b013e071c003800505ce0b840f082650ba208540d091fc80030404831843b00664164018903b00960404831802b00a201547de81e9205607bc8268705061e421427f8f2723521f5c3ed87790ece01ac00080bd2396405c7bf40558066416401880552075014603a8051209901d6018888e80a300c481d803320b2014402ad30103d240aa028c03320b208ac018903b0202418c028817d0be23ef48b087d103d240ac1878f270fb61d9c23587d70ef21f5441090830c7a185c1f181ad0e92139435f84ff00024bf410b86510d820b6a000c30f1e4e00c481d804b0202418c015806b017a3dfc272803320b20b2c44a8055000101460199059006240ec025810120c600ac0f481ef20564134980811500a208ec7de8f2705960bac272908509fe46a43eb87db0ef2)) (q (ReplayFast.packedGroup 6 0x55c1f482850e4e28f415e87510f56007219ec3ff14fd08f611e896f06790ffe39a8a8087cf296c39e8a8086b30f143658191023f047c05642818b3a0d62111c3e715021cd453f857b04460e848e1873d14b60ffc4fa92fb047e0a021ffca8104461cf452d83e907fe0abc51743ff95021cd453f83e704461cf452d87dd14164e2c53a8727147a471c3c0878d1f82214c2cf83b90af60e8439586bf0ce61ccc1ff8a4d057a0c047e843ff95021cd453f873d14b64e8c4ee43e995021cf41408a5a84472a0450e82230e7a296a111ca810e6a29fc1f3857b0e4e28f41f489f5053e088a1f4c73514fe0f9c3938a3d0fba282c4368647072e4bec98e807901ca4cc4526825d145e0ef41ee828524e50f9e1a08a8086b319d405590b923c21cba1a0c73b14f90cc620d845485034d244ee4223872e0e1c9c58c730e5629d432386bf01d2471c0de87870f0a1e943da82810445089e157834b0f8d069e1d09219080e1df4302872881270d0439d80930682089c0d3819b12f6244c461861306b1089e1a0873b06820d641ff8093068215a41cb938b044e1e1c3c2878b0fda1ffc1f389a907d2266c2c28e4d0e56253435f833087d3024c1a084bb08d222621f3c093068215a40aa83e907ce1c542c88542844f0ffc9c58341044e0ffc0498341238e119c4a686150696393436b858513362414493818d0caa149c38583ed136d119e39d834087ff119c1ff8340858f0b1c70144678e8e0d0220cc6f70e150fb637b86f301890f8e33a83b527350cc604983e307d203a42754317869a1c2a049c31701260cc21f2c50b2279024e1f6873b08da1d044e289a90a5a149c461898b136e024c20c84b30b1e26a42b2831707c60fa41f393b1236e03c403c808d08ce00ec26687e71d323a5c4074093a7060f8c1f291b7090616b482d408d811a024c010446d8e8211b498289c488db1d049828493117911ae2d285c5077e46dc9d881eb0321119e1f187cf13350ffe39d897a87db1cec47542278e7626a206ed2a9077e0e540ac9383044e099c159837b01ba02b21acc741138900ee1d18589007605e401f831b081e18043f04341862e0cc217bc34105ed0cc6057888c862f0c5c1ff83ed06620c5c23543318a52262a18bc3ff08ce0d640aa856f08da14a42cb87150662200418b83ed11f617dc08984f512a24cdc455446d88ce165c38a83ff06b215bc0aa83310f1e11c43c0831707da05ec2368307115633748e3895117ca24fa236c4670a520ffa1acc4670936119c18b83ff07da06e427f846f0af211b423383ef07fe0fb40ab852907d60d6443e446f88da119c1f783ff07da11e423784870a522602243c467062e0ffc1f6848702ae126c0dc84ff8a5223ea24dc3ff07da14a446c448788ce165c38a83ef093511be18b83e307ce265447392fb037201e4486846f02ae11c43f3447988ce165c38a83ef062e0ffc26f83ed07c60fa41f3857b10da191c3be852907d626046f9931888db119c1ff856d0ad60fb429485b9130e23649d6898088cf1c5418b83ff08da121c471846708f215ac2b68991135e12269d685b888f311b418b81b91212055c1f78478890f1c541f783ff07ca0f9c0aa856f0b360cc43fa8486862f0ffc236831707da2574294896a88e30fa41f387150b2e203a1ffc471062e0ffc4bd447187fe11c424488eb0b72129c0aa857707d20f941f3931327161d842c589c512261c4c2ba88110eb6127c053889889130ffc4d4447187fe26a422988c288d711b44db43ff87fe0c5c235896711aa0c5c982853088d70ffc23585a303724c4c46f446b87fe11ac48188c908a6228a235c3ed08e216e425384890afa0e542299343266211ac4c2448987fe237c9c58488890f19c424e44718e6a22cc9c588bc88cf11b42cb859f11c606e448443ff88e2155c2dc84a7090e0fb4233898512060ffc2bd8ca7274611ae1de846a87ff121c1ff85b888cf4e2c1ffc3ff0e6a24321ffc3b9094e119c0cb83fe890f168c38a846d0b724c4c3b084a7134215e4443859709fe263a238c55708da0fb424384711309121e9c584868aaf0c5c4b3846d062e25ac2cb83ed12ba0f941f381bb11ee0ee439a89750daa19c4257849d0eb6216c23287331152253c37283470e1514c639a897488d30f8c1f3807f0ae611ba1acc3e907ca0f9c1ff80a70b3a0d6423444ff8ae613fa244c48911cd13fe1f183e907ce055403f853089e71a6483444b988ba0312243c8c30e6a22f2236c5a123560c5c279897b0b422e5c2798487133623ac2368437138911b60aa83ed131612e41f183e907ce1c4c324838f08da1f9c3f68be3101e21344d4859d1d96244c361821f129913ce2d0848709e6055439a85b50af6239a279c6710b361c541f283e706621fd427940e781ce008420284fa88871b84420431788860c5c39e899b098715e43b0444387da130c43e84b70885130e261873d1131130e26184438e7a110c0ce891289cf107c21085c7000a102a250c40b16d911c64598529116d110e48983ab07fd000e1cf8ff1011645c4048800287ff029c22143178e7a1d0c4e283ff062e15f498289a90a524c6c4db446b87ce255449780ab14364c6c4d043ff87da262a18bc73d07da23ac4c584b9062e22621f6c3ed0b460ffc21bc57b0b690ffe1ff873d07fe1d0c4e243ed87da244c39e83ff87fe) (ReplayFast.packedGroup 6 0x3dc9e481290a42175494180590a8e008403782688b1b1cec5b845578e762982241c4830a871cec4f145258e7627ea241c1a508731cec54f43b3810e4c7c00e816b021210e42e6858d044648642d3854309220de41d944398212021c30983e682d705ac0848087067b4d2448f868882d704242c48087237e05ac1cb801d27163b6c63993c7253a120c29287eb09021ab438285b908b202bc262833d20de417421c8b048a4b021c0848397266216248df8c731db60cbc9d8938b09fe4f1c00e931f047e0f7c38282ab0b7513fe008800502190ece39d8c8482d7021c08486130212021c06ed3d70b1247dc38b938b1db6037494e80db23b1021e00e816b0b22021c1d98b6b032e2f5a043c16b0b220074043819d09fd021e00e8525021216442ab8bd715f64e0467c91b700f24f5c1d1857b278e1b4c9c185b91a0a122432392b9010e129c88e871519e215ac0538671017613847cf452582d604242c88557003a45ec292819d09ee2aba292c10922f6155c57d84f7a702034c01d857b03c21efc198c635066113d63ba82dc84bf029c2f742078a1e378c329810082d7081c0b5810904be164490c84f5003a0ab427b852500fa1cf471c8bfc8b2304243ee85568a4b1cf462744eb898e0ff4228425f8b22081e682820716d605ac2ab8109003a486412f8c2900fa1f746d48bd6840f05ac2ab8109003a3414289921917ae097c1dc820682d704242ab816b003a16a427585250fba13d2292c7270a4a1cf45c98e290fba2ff22d4c16b0b2304242ab851309ea0074156873d17fa081e1038e3886ab0e849064343878a0d0a0b5c01d19e205ac5eb8d05037f029c2ce91e70ce22e8a0b5c16b003a33c42ab8109078a0d0c5b5857300fe15ec3938c9d10921e1c3f68d510c8e19348e183a1185105ae635801d02d633c42ab8d050ce6166c95a80a902623b7c61487fb06aa1ddc04d81bf0bd22daa2abc01d07fe02ba298c091004114961c1837f16ad13de39e8b9289d71cf4695449b8cea49e2248c73b1a55121e32d865501890ffe3a383fe88d319d4397411f91ae047c2fb44678c5e1bf212fc2a504bd0ece0d1819d1669042608482ab0039097e1568c2882d70a641568c6a821305ac084825f189a126c00e8467172201f42348d031a7e0ecc5fd81971b510ece2438c8300fa4cdc66d85a3077a1d84989939f0af234cc65b8d2901d20eca243c38b02aa08242438bfb032e3942243c673076e082438a83bf11ae4cdc0518cdb22ca0af49cf8cb688d304242924467821205ac12f8c4d093600749da8cb708ce06e41ca8d3f17f611a45d68c8288d30ee40ab8715070a082433980a522ca0af49738cda84bf126c2338393175a042400e849b08ce34fc1c98c830ce611a45c8847117f6065c0528c1d0f264b9c3d6825f19b511c61c9860e88d3042400e849b02d6119c69f8c830ce60e4c0dc917b17f634a4052859f0e5e1fec3d892e70df2074466d4467821214c21a0c38702d105ae08483411a7904262438467092211c42ab846909d604220b0c5cb219504262bc83bd02c2126c2dc834f26924d5c2da84c7273e0d841b1854f0aa214f48a4816b10d612040a7815101b605b40a186d90d9e04242e883130c7209b4377416b8d7e0e3c2ba849b003a164427b84fb091e03943238721109e1e246d7816b032e16a227bc4f702a116469e0848f0acb1a040a8453d8e16146438844eb88ce12441de9359093511a62438467092211c40b0849b003a0d3c84e809d0aca199c29e8f23032e11a2243c49b08ce155c24884710b460e3c2ba8161003a0d3c3b0821f262642742bc856502a203940b5878b10a20e3c2c88486892311c427584908b5301f45d04491803a19fc05b85bf03b6124423444eb8aae130c23385570b72129c238801d0b521cd42ba8c851a562ff432484ea8b5316a424d45918e6a175c765447188ce16441de849b268611c22c8c49b08ce16441a78471072a45ec35645918aae126c233801d0b2211c400e8453276a46ac2c585bf090e076c39a85d719720e248fd91dd1d9516462d181b9077e2d345bf935726264e7c1c98b8716ae16445a145dd832e38a2233c74308cd176e25f841a8baf32e43618d3481ef0e7c07b45c3855e170a2e7c34f2139173639d8b928a8315048b245c1a33a123a2dfc0a701522ec22d5d2b1279916a61a78bca8b231b0c5c045658aca020403f8b428acb30f403e8b7e8aaf301400e4543898a38d229ec6490c9630f2298cd030a4b1cf469f449b89362c7a27fc73d17f913d61d683ab17f9000e2be80028127024c3a544eb80fe065c20d449b8e6a2c82249c6491aa1121e39a8d2a88f315b436192aa88e31cd45c9446fa2ea16fa236cde11aed11a639a8bfc88cf1cd4682441b814a03543b787710f1a1fa429e891687ff1cec68243e98e76313a1f3c73b16410d0639d8d3e867b067c55743118e761d0469f42238e762ff200eca81068200743ee833c803b0f9c19e8a0b07d2088c00e831114fa066c9b989f486230fa400e82af145e277419e93a3149a07445408673243215ec1a7872703c228f43df8635066e19fc387831121dd007650e833d072e2774505815707d20a141118ca726620e941de8a4d150228bc00e8715041229f40cd89f5276646dc9c18a3d00f2191c292401d867a27745408715194e0ef45178a0b0762))) (q (q (ReplayFast.packedGroup 6 0x9a43a38b01077a0e5c825894715ce06f4169471f853a0c9a243c3a30b1246dc9eb93b1241a121a37cc73b0e8e30ba113c73b044d1bce2d3873b0de51bd639d8a2280634e2c82580308d670f0492345d593ca020c4fe45a593d6020459d45918e8e175226cc73b1731120e0de84d8841f1374241820f08d609a2107c20f0e761642241c483041d16464f1819f1569083e10784a98e762b62175c73b0e82322a107c73b162a0bac39d84dd041e164407684730951164600b8ac8841f1cec175801709ba1a44235820e89532ad42358a9e85d71cec37580170e7613742d384a905aa1acc2c885a50de611cc175872d17311bce6028c548d6703b43a08c5485d71acc17546eb8e8234c2370c07d037a3c2a36cc0810f051b3e324864d158d1b26324864d1749193e1b4864e8d832c2c2968b1c826704cc28d44a9897a12a2359c0a31d391a8e2398ba68d3b1bac4fd808314451a464fd8473144518ae338867515b1185e3388bb68c0f02a44e542e1834e0b8206ec61301b917de0d1883e8b8b1c4c442415d8d460572177c2ef0bed0f861dd83e08767005c1d942c78dea0b1a095c18d025516b60cf879c8a0315dc2804523871618aa1d6c3a9075a0eac5db44dd8e8e446a26dcab7120a2a32268c73b18e112d639d8cfe890f39343f5810c88eb1cec67b41cd8c92315201cc84b18e100d60e6803d007205e2018c031236d005e00b931f00690b8651a80ab1421018623a8a34806b005c03087e3006a16b4107921905a901860308035002e4e2c16a4061806a0b5400b8035072616b42d39219099a12cc107865b077e11ac10f806107b60b847db4475a1722842107c2c90e76083a164c73b1469083e508828114e5078e39d81a68267078c28e405188fe092201ac017263e005c01a805107bd02c65bd852d1719014600b839300a202c401a820f0e0a1cac39485470a8a185c32a851b1eb604cc2f9420f80a2005c1c992190b4e133425a8035267639942d682c881631bcc05841a7814e02a45db413389b60da41ee4051802e00d402883de80a7169c9a04051802e0e4c01a933b0b5a169c73281330cfe1334267886907ba0da400d87030e0a136c2f94035802e0e4c2d685a7006a069c90c867f016e133425a805300a2083c31a81e108ea1ca426e870a88eb152436687231a8a17ca107c67f00a24864266818d2716423c31c862320e24174832842b0325014e25a867f068a0d3c732903300a641c412c85e881631bdc38080b0834f005c33f83930b5a169c0d388690266133c1078475266239940314475847608e416c85fd0be6112c22683ed2576148c2a2848e85b31c3c3038710841f005c1a78268826700d405b85ad0265069e01a86c8826712d436040ef81de07e40f9909509c6422a077cc6703d243c427190e68163121c3944035802e0efc1c9803507b501460c6870f0d661bdc1f6848703c2083c3a74035802e1f8c1df85a502b602c41c985ad0b4e0d141a585c5032204cc0d3842908ea1c5c9c59219031a0b840778001048e00d426684b505b2103c35a805088eb005c3f1826880a341747db804f00a241ca0d3c0170fc602c42d682690b4e4e2c90c82e1034e134423a905d142e3eda345c5450aa2123a32fc5cb0ab3174c31c417182e2217a164d06f206607c4821417182ba4564348915e82bb1a2c34e915a81c305748f640b1802e05c49c59219278e162401d93830d9a078432a80b10be6105c22a40b1802e05c41c986cf26764f1c366863d2706063490c8edb08d60564058820b077a10c43cc855905921d34070851e816311d42d384d11cca02c45a5865e8d9f05c49b980168abb1acc2ae4171a2f605c2113c74119c505c600b81710696143411386c98b5a169c25a84cd016e1b020b8d17b02e1181e30383ec82e3005c2d685a7096a133498f86c1016e49242d287e302e11b067bb87410e7602a464546bb87da1c3a2acc5590d760dea2f4cad9154206fc56740ef87da03bc6bd40b1812202c438f458f99ea1cdc67b4017802e0c5e3a38556802f005c90c80f78e8e1b0200bc747002e0d5436040178e8e1b0400b8d830dae1a6c37b83172235005e25a85a7099a1d1c3dc85ad002e1cec67b87a30cd2163c22d87810f0e1fcc3f68d510f9e1a1c1f98829093a104422840178e8e12d42d384cd0d8216b431e858903c2005c39d8cff17ba029c07b81230a42105c2f440f7a76246dc7bb84ff2499005e36093830caa162431e81590e2e169407b80168d831cec3a08d0a8d7b029c0548baa8d37121c30a467d8c5a188422b467b89aa146c02e92908cf31cec5f8466999fe328c8e38b708cbb339c5b291c7192d01ae105806a8cb71cec53d4659807e0522328c06113b5048e09681230ca1005e00b929c8ca314c48db463d8b121bdc0f046178a8e4b3a307c65d0cae03122e0cb4b0b81180e8e5919d08a917de0118e7c8be718d431b80c487ab0f141ea44dd8de6121a26dc4db0d79005e00b84dd260d005609780148bd314b467645bb825a16ea298c08b0a61178616287988bbf1cec50843498692412c36b8615269208ec3fe45d78e762ce22eac73b17b916fe39e8a108b77048c01045a98e7616463a08c02895312a453942d58e761d0454342698e761d045934171877e3b0c1cf80b51aea001c16a817080ab09a43a2805484d3298439b8a5e81ef) (ReplayFast.packedGroup 6 0x2a7457284d302aa01fc0ecc1d905b9120e12283330906121e39a824e89070914199873508db0e54998810913c22acc57883d38ce2029c8be4333848a0ccc0dc821f164e15c432489e3163a2a7c1e98ae68667042419984fe87a701fc1b5c6c3255646bc16e4333a5f60de403c89e3164e2c7425f8713065f15c432484fc857716547d6424f93c22acc0cb8a9c848b1f7412289d91556065c54a938b263a4f5c3ee8aab161e276401283970dae121c998929d24ca247c98f8aeb049e2b3c08b80a505323d82122d38b10da191c3ee8025072e0cbc27f86d72662042c2f0931f0bd210dc25580b70cfe19c415d91c907be0dac1998705090611b403c824515aa03244e582fe857715542bd81e110da195498f8397266200943ee84ff0e2e08fc11d82bb0bfe1efa15dc33307a61c9415d80c9003a274c13a89ce8bff18d4387862f0ddd17a655689db032e2a5a2f0c7dd072e4cc409e832f004a1b5c08586cd09fe21b42ff80df0cca027436786fd0c8218fc21b85550bc20acc3388f131eba142c24145e1877a3bdc35a8011247e36fa27fc9e3153e065c55a432f90da191c3ee8025072e4bec98e816b00f21b5c2439331065e13fc48f931f07be0ccc38285b923fa129c2f0846d155a2b443308aec88db1c542b584d308da02ec550446d8cee134c2b58715017611b22f0c9e315b20a6421f45afa69e16ba236caa1154a11b4551448395322b4c5708483162d16be39a8b1289fb134c05d41c18382008226dcbe1006213f42d784da8bb716549b744db9abe3fc403c85db15ee2a9c4ea8b010b3e029c39a867109b61cbc98293830fea2be432387e90ad60d922edc6a7033a1cf44f144fd97c213f42d7c5af0fba2bfc39e8b2689fb13f42d7c71d0e9913f601884db090e357a26dcaff156606744f04483852603a47e9446d857a09d21bcc1b915690c0e1538e3c842715dc27e41cf8d6633720bcc7970b8904360bc841e81c315cc326875480632f841bc80e1021a00c498f87272716073c5678b15152a276456f8b0d238e1e043c68c1d0fba2aaa0e7d38b0e4e0434018931f10da191c1cb857b26624c6c3ee82130606073c54f4303821a1c9c9c58397266215ec98d87dd042600c498f80b70bd219cc054867f1ef9084e09e810b0ca248cc7d841cf956a15cc03f846c821b21b401892fb047e0f7c0e791c90776090c98e931f004a4e2c38284ff23fa1f7a018c86d004a17fc332863f0e4e4e2c0188487021604345678b15152a2b7c586867301d23eea086c7272716042c04e86cf021a2adc5648a8b15722b0433980e91e21043626d828d08e6082418185ae80634e2c393802510da17fc0e38031021602740868abf152a2b7c58689d901d21b82086c86d01be00942ff86650c7e1904109828500620274393938b0bb6043454f848315cd176e367810b15162ae47248ac084270ef41ae8d90821b00c4367886d0c8e043410985af8fba2a22086c647021a084e2b985ae821b06fc4e440e186f20434070821315762bdc56584731522144c2ed42138bc2084c39e8ac889b71934546860709b5084e10980e10e9e11cc39e8a9e84270384289874f05021a9a070c0e115ee2aec32689d501021b4c1098a908da703844ea8af706862a9c0df8b0081c31784070873d1592193439e86cf153e278c109c5731af903869c180df278e1b4c366821307464c141a187270af61c5c9d8931b253a03841e0873d0d4e2b245738b2115e60a8c00c46078f0e15cc0418750821b043457b85e18e7a2c52117c43b227d05e62db8752821b0de41d0857b2386195430381590e4e48340f08513188a00ec3df85f30d4e1cac11f822f02f21d5c1d0920d0e2e1154314862d0e1e0d442f092d504e60432395c72b0f7d1d5e140874e8e570e84906803b0af631141d091c30caa17cc0f091e500351a9e553873d1569178610583c10bc1181e1bc857b0d4e16d433f85a3016e1d3c33a86071ef91a9e1bc83a1241a1c9c085857b188a07848e186550e5617fc10587bf0be61a9c11d87df2502075c1a846a79d521d5c3ae87630d4e13947dc476389ca3ed23aed03f0d4e417a3abcaf90e7a2c723a9c62923b609f23a7cacb0e7a2b622edc281154d0de61bc8be08b5f1d4c48243798e9a0de42ed874d0b5e199c1bc86490e6a1d5c2be839503722ad498d9331164204f43a78af28eaf027479186cf8d9e020403f8a8a8d9f272404189cc8b5f16bc1bc85db8e6a2c522d7c3790ae2192439a85af25f606e403c931f08da2ad22d7c5af263e2ad456c89e3153e235c14c84bf00fe028c23745af8c9215c498f846d13c601fc54f446d95b2278c14c85da86f32c9c58989e106f2199c56386cf010211b40df8ab288db06e46f5437993c22c9c589931f15ae0de455981b911ae087c54e80a315ca01fc2d7917310910de614c84bf0b3e02941bc846d153a01e497d4755920a020c3a9c7870ea31fb41b2474f822e3f9a3a6c74b16021d0c593474b8e6a1cf457f47499706192c5a04745898a28aa39fca4900fa306a394c39126610f5e14383d68c9f193c30a46b38f2a2174232435386a6125a108c2110d650bde36b82f680630ef40184327853e0c9a391c20f0e762c52167c29f059d1c8639d8ac8897b12f4617874518a912f639f873718590b4e14f81bd2141083e10785a7002e1cec4f18ac9097a)) (q (ReplayFast.packedGroup 6 0x4f341a091c70c7e0394379807909920ecc295805307fa3d8c32784d70cae183c2f9870f0c5a1152148c29118491b6677587c9198d1b4e38a81688d670cd435943d78ad24f1403e83d70f0d1b3e1a381010e1d1b063308a488d7702ac51946b5856a0a3c7b845a5814e035496c81828acf45d41a04541945a07445254491854a067c2b380811aa2369c341431f814e0c7a1e8c4910b490986054820905161504130433b86fe0cec15383d08d670dfc7c84173a4fe07140b9466d8e762c721e3c73b0d8105a61c58567010605a43c387ed0f1605541e344e18c8e27bc37c43c789c219b207ac3c701e91a9e3a0873b197d17de29384b483a30cdc1da81d083e33fb47f581f11fe516be2d7859a8abb471c69245598aba156437144e189c21f3a2f0c5e1176d16ae089930e84eb0af413a447b833616aa079c33f01e50f2e2ca83ca807320e401c415b855a17da090c3ab024101ae0ad806a84470b2c111420d811e08321bac47b06e91a8e33a8b528d37462401046918c9a0204193467d872e002c1c081110ca618d435d45a58b4a2d82108c59303362c8c1fa405780ae084233cc34f029d19ae3bd843e8ccb029c53946518c9634c227dc47f09f5185e33a861682430ee41da8c7081c70484071429b86760a6a327cdf723a1190634e8a7284eb0cdc13a45e198e21f8c64241a9834a06a45b843e19c9a153477186150dae1c5c38587110052037c33285d90c820f8437e45ab8b56352a0e6c1cd188516b61a6839d0e2e03cc17b40158df6005227fc6d90e122e7a108c77b0d8e189422b40f3857e08cc079815f82be084225dc6c704f9126e9cc92990fd63f740a1411982321992248c07f0e7d11c61dc83b115e5119e154829f1429105e77b81a086d3119c3874333882e36c20bcc17909f9027e26e82690c2a1b5c1a5839120960f7c1b487fd1fea027a188c5cb0b8e1bf2122c3331395088e1078055044609140cf801c848b0ecc0f18055041e088c122847106224ecc39d8c4f0e7611cc5c94471958603b400e4245841e0c447718490841f015423882450936067c0cd8463041e14949d9819f05a9126e24d85df0e76069459c449b88c6126c107424588e2078c122801709760b5407686f28977118c10793b30e7612ec26c869d053216b226cc73b0d21091623881e300aa16a4231820f0936091439d86a31671126e9d985a888e311c424d84d9033e066c30692991dc6134226cc49b08e2078c00b84d90c1a193c2f084fe8c9f4ecc31fc73b0dd5183639d8a728bc3164c48b878f0eea4f3439d8c4289ff1cec5c244d9802e164c94c8ee305aa245c379878f0eea4f34268c74109b1126e24d847089931d0439d8d3a8937126c0f144a9851649e224dc49b033e150a24dc01709360b5426486f289373b8c391447180aa19e477185a8826720dc099430580de00820f1c47100aa078c1758edb0609078e25480550936134439d81e30692322a0f1c1e309a31c7417542c989761d120f1c4d1059213140f185690e761aac60544d189a21cec5a944d19db61cec645449b8e8e1342182c3050336067c4f44305965606944ff40558e8e015424d830518b2184c27f4305860a134227fc74118c1126e02a874708e2087c56544718e76318a146c28d093503763a3859a80ab037427f80550e8e11c42cd431f8ad2069418f44ff80aa181a06ec74700aa166c2f080dd0bfe1cec27f46078e762b9a2ffc73b1485178602a85e100aa1d1c396859a8bc30b542f088630bd31cec5ad413580ae04d22f0cc150e6e305a2cdc73b19450c7e26286aa80ab166c182859b0e8e015439d8a61034a0a6407b87f90c2a33fc323831f185e163e29383b2897b19f437e4055860a16341a693b32532024402a858f097a178412d8d0a8bc34ecc25e9299256a163a2d7c0f70b0a148a2cdc21f09b915fe2328cc48aab0a2c18f41478732051a291ce4d01ed0836106918c863f08242914147869a1b7418f8b110e221c2c16191ac812303e49cc8091011604940a344ff982e218c5ad44fd876a4cfa073c57f01cd136e0f782031e7113560fa8f8083a30af40e88cdd022e3c0225cc3271b9205a2245c48b2406100c25c44af86c24842004c009000a050a252c4a5040a07cc87e422f8882111411744a5a25a07d487642c5807e102a09fc13f0cd503d617292b681c70b1407a80e289470d2c1cb904b0dae193a241c3b9022e1b9c931846488db02ac8b24419868e053a1e7c4d50c190f2e25784a4840f0d1c1c0820686f302ac33a8581266a49e201ac3a30b122f7c01a437186d20dc4161843086cb116c2ed424f849e0f3c1e5424fa08e0f3488540fd838a0542079c0f301fa0082122cd830dae0d3420c869a806300c45f084db048a093c2d78b14849f093c1228365269e0dac25b873511ae028c0dc8a9d0ce2116c2cd807f09461fd45f1821f0eea2c6c16e8ae486d71cd44f0436583724d3c4f18be32636087c54f8b27163a158c573807f0c920daa127c365048a0de42d08735086e093a1bcc4ff06cb4edc12243338152029c5504245848a0ccc5898735162a0cce199824502120d941bc87350376093a1bcc24502120ccc1b28735037211b21b2c365037613fa1b2d2fb072a0de403c89e3164e15c4324933115e6029c1b293a70b010cce122833309061cd410f81b90212165c38a89e11636) (q (ReplayFast.packedGroup 6 0x33343f783ca81ef022c1ca8039067a03dc0888125976a4b9c1e98c68822300e4045833d072a044433992e704ea2f32088c0f70072022c19e8453072a029497381110cee45f43de8cd08223487c66b40f78072022c19e8395146619cc973827514a103ce0458039002a0e540578015146228349738661149d022e01c808b01db45ec14782b501d702dc33f86711f321af4501867f144e19c49c9408b807202c40458bdb14be31bc67a80a5053203ac8ea85e50cce0ad46e38c2d0c9a3e5a075ccf50f7a33f2045d1b727064b040458a03175619cc14c867f016e03a635e8f98811746dc9c093b101e24e0c03892c10c8e4f1c03c93d707461c5c165815901d21b3433f80a1016e1af41a3869b01160a3c3388f9881d31c5452c8a5709a615ac2dc84a70175028691e88708073028401c839522f603a45438c551806322c1da828b25ce0de467140e98912027a06eca23142228d41bc8a52807302848bd8a6100722f7463880a5056a02b605b867f0631028605680a1067a02b2058c015015e2972050c453016e16546018c8b1a62028469d40ad9a164e0405b859517ba31c467f8cf701430b8433f81570cea134c2b5845b08d2365c120409f802a02bc542407788b61272035c127232d01868e38cee80ab0e6419f815f01e60afc95682330381014e50780a9176900d605386ba802b00d400a80f700a63b6c06e40538e8e00d402980150b2201541e280f70e2e166c29186d70c2a13742a28549069a01840c6806b04160b046ea82c307aa02b42188125047e01da030c0150b1a00d42d7847500c2069407b859b09c21852030c0150aad014e3a3803500a600542cd85a701ee13143fc84b500c216bc23a8edb0b1a01fc0cf809f069a185436b839d099a17b478f86f905f208fc0c6824306e20bd2030c5270445014e00a8316802f055c0bc401580a6005c00a821f24d9005600a8053069200542518052802f12cc00a80530c2a3b8c00b809f00c2170c1a585ad07220ef41ec82851db6191c39d80a1169212445c240a1814201fc0cf80e11de23082050cc430cca0fc2030c053013e005401a820f06920d2c1f0401780a6005c00a809f0b86128a00bc053002a3b6c292819b013e3b8c306803503c60d2476d84d8802b014c00a821f0b510056029801505aa067c04f8017028e02841d9401580a60b540cf809f0de601841de836f2686132426886f10f021e340588109002a0c7a058c053013e0dbc050c5270991018602982d5013e00d411181e308f603b426892990c7d014e02980610142184c01a8606814300d439d8bc280c301840cf80a10766149c029938b006a1cec65a40a1806a181c029839701420ef40308035069e4d0c1ec82850bd21cec2628627182d028601a85bd0c0d018601a85fe80a71a9c01ac05301ee00d437c801706aa0ffc3a385f6806b014c26e80530e8e1cec53084c5042e03dc2d382cb037a01849c180350a6d01860de80530e8e1cec53084c500c216441c280f70b1a06a42b4807d0d5612e41eb80a30c8e31c428783c50bee0284043406180a61d1c39d8a610596085c07b8061006a0ae40cf82ce80c3014c3a3873b14c2067c2c6807d14c20a9410b82cb057203aa029c05302220184391852707cd018608880b100c24e0c005852702d603a431a833281d3014c030938b078d02c607480b100a610e40d281110b1e1c82088c0612716014c33640e9870a02c4030938b00a610e403e93cd0f0e1e143d287b5053a0444074866c8163014c2a1406184d2014e029833d00c2014c058819f034a184c2eb40b180a64cf40584111837a1c7c110864706b648845a740b180c2014c088938b0c26059c058873b16a62ce45c280ed0a4e0ecc5a440b182221cec029938b02ce0d3c05885270cfa17320b3c73b17190446030805307924e2c309811102d2059c39d81a70b1e2e9a0d3d1c70f021e342f1858f1815059e1788167034e21243c0878d122e1cec5fc41a78e7634920b4c169034e149c39d85e108e62fc20d3d3cd0f021e342f1873b059215a40d386aa82d34f343c0878d05e2059c48b85550c9a2faa088c0530c264e2c1a783972432002c08883810ca605a40e8852707d20fb438782b30c460f6429083a50226084439d8ba683a31cec625416980a60e5c088864727160d3c030855502ce149c296873b18f219f464241678e763202030c053072e0d3c30985df00c2066c9a483db02ce1492030c053067a01820b3c3bd123e0aca030c0532716196c3098971069e1494030909d0dea059c306809d0106169c25984cd1ac205a20b3c053072e184c2ef85252716196c1fa87810f1a0d3c00581110a4e007433e86f70e1e04ec31185030a42044c1088fc10762294a030c0530a4a4e2c32d80610b1e1bd2030c0532666014c30985df2716196c1fa87810f1a25c40b380610da618320b3c0530c260e5c10b85df27160d3c16585a7128e059c00e867d099e12cc0de804e82cf149c2a0405385aa0d3c029839526864d2428692e7077a16a411382eb033e4a5c37981d10765014e1a782d5059613440d2934900a60ef498f83db0de60d840de8167059a089c19b80fd203d059e0b384d080a7134416a834f05d6014c934839310c61bca18fceeb044d059e16a834f00a64274379831f0b51014e2d485930ad20b540d282eb122e1e3c3ba884902ce) (ReplayFast.packedGroup 6 0x62001d1d5002e000c6858bdd19fe0494530406b868e01ac07d815080d700d48d585510b720d1c2be8017011a45ec9d686b9057201ac0a8814f03d614f434093c1091d0246543819d1805023601a83470afa0294038866702e60ae4046824f05361cf40e6408d8572199c0458735185e33dc32482d280e3005c1e0833905720c2a035c34700d60234038836325e102361a383c104f209fc8d991b122421b8c3868325029d022e3338c2d05a630b43268cf480e30234078815080d70f040ea8427046501963259272806b00d49d08016806b027c39e80b0802f00d403293b5002e289403881b9072a114c5d48c5d18c6055c2cc84d300d631849ab83bb18ae045c37380a710de04ac8be407180ca4ed401a801718b21cf4631406b80ca1f7401a8065276a005c9c08c5d09a646dc03c8c630e2a2ea42dc93830912129c32380bb18b5005e035873500ca01c49a482852356162c1ca935707764bec03c8453037201ac9da8035178632d464a82e109a6045c2c080170f1e32c43d0917b102e305a038c0650afa1d84038806b00ca4ed401a808b0142024439c86611919022e045807100d6019401a8739276a303412d80ed193102861a380a500c9024639c8bb8811701c40358065276a00d439c8a3680e301942be93b5006a328c3b08065006a4ed452180b9178501ae03293b5006a01ac0dc839526ae0eec19e8cbf17821984649406b80ca15f43b0808b00ca15f49da803501220e7c7f880a922e201c45e0806b194101c61cf857d02b21c5c622938300e20282048c091051e0ad439e80ea81530d1c052d18901a502460458065276a00d45e180b91945022e03293b5006a290452193810fba46dc38a8a3b14024e0c24485b900f2134c32380f7147101ae0328ff100f20a541d48599014a06741f785ee80cb0054045803500d601941a7850d01523b6c0488c051861024600a8bff19be2a0c0488d408153005451f8c91177e32f4048c0a5243d019605480dd069a4a649cc80912322151407c814700ca02b435f8e17130502b614a87390159019600a929900ca342207cc01525324ecc5418d2d18a24ad46a040dd806a0372054c039002a00d403580dd015214145068a5d149e045c07c8a1f0512005450f871d056a192c94c849b0cce3ffa07cc015141a045c2cc839b22f629bc0ba8a7709a6005a054d3b3026901ae9978015006a03e440e806b0a8a1b948c88c9f075202a207cc015006a037407c82f7026a051c0818105033a1ce46004105802a00d406e80f905ee04d40a391910ac64a645ec8d09020a33ca0a3c01514ba1ce45424135802a2ffc1c68135028d02a600a8a3f197a165c05486770e66216c3d6875b095204c40e18c12828f005468393b3193d04d60ce8a8281bb00540578a3e80a7192c3248c3a806b00d42898052815b00546978b8118a501ae40e8545068e4f2c09383c300d60cac09a836124be05da029c01500a602bc6184053806a144c01c805280cb33cc95a8c2a80a7014c2be87610069014e00a803515062a14309873d14b900d601a8743006a01940298735176d014e032805301ba02b2095c78f0f221b443ac84990a21037697d807908a600d42dc84a70e6a320406e86b90a5231e206ec71319020cbc63e40ad80ca00d439a8c7080cb037402980ad025601941ca803507121c4c2dc935725ce129c1d286750e6a2e9c5e782bd04c101968bd8453072a00d48d5834f0b164b9c33a814f159a1cd45fc8bf1179e15b43248065168904ae05680350e6a2f72056c0dd00a600d405280ad072a114c97d931d00f203949a4834f050a19fc97380b7028e0ed439a812b18960de466c412b8d8615b40958c210b02057c3c74147872a4b9c97d807908a60ed4052859922f6053c08981890f1e1fa4423814682bf0af43d983890d864de20a3c735028e34942b88492828f0e2436184791d961a1c9ca8cd2825708247b440ad81ba014c01a812b056a0a3c05280ac8257475439a8cff024b15b42698ff100f245ec3898cf7097e220a06ec03501ba1cd450840dd806a037439a8a3481bb00d41da8125072a4d241a7828525ce04ac39a80dc82570e5497384530b3245ec09584d3029e044c0a380170d81051e00b8a7282571cd453d4125806a044639a8a6080a700540578015181200d601a805302221cf46454111806a1cf40298c03022200d405cc19d014a19fc05b80b8822300d402980f38e7a2a1a029c03500a602ac39e80f281ef129c05d40f5894e191c05dc56b017503ce1d683a325e201e451a8bb7055a067471c40ab802a022e0578a3080a700d439e803500a6022c1d192f10792284414a9383258219fc05b82e10c2e3e62045c0ab0e7a022a055c3a325e20f240528295033a4e0c9608dda81174ec41d192f10e2e0f240ac808b278e03d49c1408b87464bc403c837f052e4e0c323808b14464e243cf87a907c5022e9c1858901a619540954053802a00d402980af1419014e00a803900a6293c08b82bd066a4ec49e380e50d7e13f48c792e280a70a5c1e491b727064b0405b8d65015619d47c98f991ee21a941a392a5079a442201cc015015d00d60458395007203dc0798489006a049451940358072022c07b80f3091245ec1ca92e7016e19fc33b8035174a014c5e68d93030100d633b867f076e00d48be8a51183e49ac14684c70f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4a076c0f716be4ebc660810501da33344368647148e03ec90c931f19921f74632857300fe12fc12d8bc681f7291c07b8b5f183201f408280ed199a333c15287dd178e19bc71c40f7a75e33040828ccf148e060497d8bc70cde01e407b8c19054a38e207bc105275e330497d807903022f1c0768ccd199e291c90c931f199214fc63240ed8e6a333a06fc40b184e102206ec17102ba1a9434f911e817300e405c40d38e26116c3e288dc8157062400a408981fa0c1c04440178072005600a819f077e066c1cb81e307b5005600a80d302ca02ac00b40d3802a04d407d828104cd02ae12880aa802b037c07d80dd028e05940cd80d307721c540aa8ee32692329c9999219015603dc14283bd02ce03b400a8387057a0824236414781a603ec6188b891dc603dc134815f0e7a051c999921902ce0974076426984a2099e055819f833e051a12dc2990835093e3268748842f21940f78860835f085c0d786408183085c12780c100fa2dca088c25b094103ce088874301e50986040829100fa2d9a12dcb6d007e2cda127c081018104460888a5e810301fc040805a8487090c7c681e91f0d090e0fe84d48483090487b81e9218509060fe81f5211908fe42c804e846711042228433229508b633a8c8a8453151c2d9422785b644aa111c5070a124052108c35f1c31083e2e391cc84031cf43a18c0283af16840e8c51b0383151c98d416d8ce219d463e414b8ce219d4638412f874e0c0a08fc57d0006074207ec0fd086a10b48a240fda29e10f489d40e7832e352c3c7877504020542071c26706f5016e071805b1679038e5458b490e6a1a245a3405b8e7a2d2201dc2af077a4d5c9a185b901fa047c136826b11ae083c01d85790d724c6c2da80e301ce016c3178e6c81cf05840dc90c106d1038e2a7836306c208cc0eb805b27821204071918d01cd016e1b183130366156430285f90d161c3c0b6811d029500ee135826d0f7e0274333805b025e06a410881a70e6a00ea097c12f04460704346912e84473e9c05f8f54838307ec34690d6825f409c82a81fb20ed016e04e86670c6a112c37f814f00b61b1c0978109044608640e08f48844706a4108800104431cc4115420f96c61c2a08fc2af01fa0ef49ab836104421b2c0dd87610452047c16682710af2042433381510dde2af401f81a904461bfc10742238d0e1cd417186e7183d088615780fd077a4d5c1b19343044215e435c85b50a7a089c1418223037243043774227a2421bba111c27324ea0544340868a84430abc3338abd00c608460d38197168e19245a0420f81de014c62440ab807202ac0cd933d01b905d61de8391057e105c17a402f805e05d20f1c039069e03720eac003276e04220e8d31b0039073603e8da88387086479181c1817a3dea0dcc5c71ddd06be34e807d170906a60e6864d0ca1069e3648b9f0c962fba0d2c6e910da04d432680ec833f00e439e80d2831330c45c480f702ce06240af83bd236e01e49d880e50b1231cc8e48647263e0a1493980ec831330c45c491b700f24ec4072816701ee0af419b818901da00d406e4189870a082414381bd05ae08820c0c18903720604235819b98622e220c4c1b9007106060b58003037200e406e417380fe15cc25f856682bb05740b886970d52458a09dc2c3069a4f82044d0490112080c83c4089827641f482481f703fe0224814905720c217f413d843b0be205cc7dd41798a12419a00ac015230500c600a803082ef00541164175802a1f4a0b9c01507f505a600a91a082cf0054527415f802a28c20a3c01514b904d600a8a6e825700542974125802a14ca091c0150a69041600a8cca820700545fa40fb802a283207cc01519d103de00a8a3e81eb005459240f1802a2c1a076c015143d03ae00a8b7681bf00544fb40dd802a277a069c015150902ee00a8d1e8173005453340b194222ce40d18bdc815f297c0cb8aff00d62dba056c73517b502a638c871b018902962bd81e081430d7c3b5409f8e06429a046ccab1a2e17d4667408b8e861cf45cc406b800605ac9db8038807731540df8c40806b000c0b593b7002a00d42e7800302d645ec3f180af002f02dc00b4035800605ac9db8015000605ac01a863d243500d600a800302d6486c09193b1236e148407880350a61005e33f84cd002d00d62c4841d03c1005e00a8a3114de1dfc506400380060d349ba4003802e4e8400180350076122404581ae8077000c035803b01171d0c038c73d197d01ae01a84f700e202a201dc003002e00d464c81af19461c541a19381236e2ee464d93830b7201e426980f48007005c9d080350afa01ac3b091ab0b72153c001917b275a0234045803a811b15f407d84fb0bc900ee01d8735198a297c1e98bda8077331c5308c2f17ba33fc685864b014e028423c4003806a01ac01d80a9000615f43b0808b8e7a1d0c04f403b800600d42be87bf0ec201ac06991d500761cf43a1808d150d000e01a806b000602a42be8761014a05cc15c8735011502a600b91b727060ce41738fdd01be0ae425d40a599ee331c5308c2f17ba020432680a70b021e3c3d08326800700d42be87bf0ec201ac06991d50076000c39a8cc517b60af419b8671090500ee2be81e100760cc2050c8450f1a1602046c2ad0119027e5438c5505420232048c5a306b102366718c030122) (ReplayFast.packedGroup 6 0x16e40128703023a0274017821f179607743f182d1213a1bf40ae86af01222af4174803b01de06f407e80531e561b14799402f8dfe047438184a7013a044c0318391273e2e3c35683bd04760c3c33f80b700ea04cc06980a522ce3d64017914681a702a453940a58c92283c9948a3280eb19fc0e180750192185c0b681970c9208b433b8b5080eb01d47b981f31edd01d605e905080c71c0c08e86ff01b60b44087803704e6018c84e867f02ca19fc09980ef00ea292c19b8a3a813b4b9c093872907260b44031c66700c602463748abc80c7199c03180ef157a069c02981971715020635c803080f306049db932f02790116022834f068a0d2c382805b03024edc03c405b821604fc2bb83ce808b1ae431b870b25ea01141de909d2402027402d85a3043e1f7446b81bb07be1b7c33392ef04e2042c9208107157a06a4174803b037a121419b83d11e6a1cc4798405b8d7201141de9201213a027438592f50d7e18d406d80a50b724d249ab8ca708960d8433381d7012204240028273001206dc194884301021ba47a4864100b602a42b885730ad62e2a02dc641020a167c0ab80a901c627cc02d80d313f1038e0418735144102a639a8a708103427433383bd273e480401d808102be0862040c00104420202052c6b9008a0ef49008079015248b435c8045213a0ef490080790152042c393866703da1c2c2d092f5000a09cc94680a5034205d4421855b0a9a157c40c40a9a50e112c29d40a58c6a18dc054924123fe0ca42f9810b09e20dcc1268643245501e600f8078808b18d46e2870b25ea036c21485b907be112c33f82b30726029499883db077e02dc0eb810902860114071816702660b8c03a8169218a079c87c40e3806e038c001809882cf4bc40b2c0630192185c0cb81618ce21a8a048c09126924bd41de909d2686329c9ab939f0cce308c1b1931303661544322826d020e00ec0318abd02bf069c0cb824e820f069455e409181222f2a071c0790b461254018407981b604f4997823d020d019697d80310b721204436806502be06042be867100f21cd4559931b014e45f40b5407980ca4bec01885b9090221b41b5406580ca12dc4f1406582be0bf40c08ab508e200c48bd8ac913c615f41ca931d02b2019438b886d004a4eb494282e502d604f415280a7022e0de47fe8f6715b209bc0714065964e00c48bd8ac925f6278c0af8079263a039414e816100ca2b9a0b0c03122f60e541a586ac82bf057c9978af282bf4cbc39a803109122bc20a3c4b10119020633381a91e46020409a40d389a6034a09ac1af188504ce3388675146904b60a8803081f308bc22c808c81ef15ec05540f1804638748a98477056100a601485f90e1503b6209808c81d7115c119808c81cf13a404640ab807200560cd80151db6067c00a932f015502ee16080548173134c15d408d8176023467680bb011a1cd467580bb011a03e407d80e7011a02ec05c8bd10fba03e2073c0bb011a4ef205cc08d017603dc0758a55032e05ec07c873519d61c9c32e87810f1a051a046c08d01e202e404680310af20faa05cc0b9011a2b74585808d01ee03ac07391c71606023439a938b161102e60768727017103b60768735011a2c2a076c08d1611039e3c0878d01da05ec07340ed8172023401884c31551039e0468aa91616479c4eb40c180fe361a046c08d017216e453283ea811b0d3c046870b08021c42046c0b90f7e023498f80c10bf218e431180b9106a1bfc000857924324c6c0c9822b0211023606085f90c72189437f800101724d241a787bf0af24c6c15986ad011a0ef41b08397065204d408440c1825a0d3c07b80e7213a452407680c1013a3c8478d81fb1e2903b605c80e7077a0d3c84e8ca726920a142bc87612636023407b80eb0e6a2f9c61b81cd14d1039e05c934901ce15e43b0931b0566064c046921907260424998815f01d904b61a7853d0e5203b49cf83bd01721c9c10f812d011a04cc0c9815f839e2812099c7351a3104b69cf8729077a02e42dc834f0b424c6c2a3813302be074428f870f025a47ca0afc6ff05d903de05c80f70b7105760dc81610df903de07b932f01ce161c98d8181060e0234076816b0dce0004188839522f64bec98e93ad09024a240ae8193077a0f74900840104f60d2c9c891ab01ee0604183839502b2154c13287de82bb0c1c0e7907d173a192c5f3414781760c1c8f38bd081ef02ec52a806b15e9039e3df80b881771cf49dc80b90af61cf498d808d961602340738ced01761f749dc40e7811a33b468d8be9060e000c53580eb07560ab407b8e390e8601f469092191871023668d80bb028e0c1c5f4834f000603ac53580e71a424e8c9c587270119039e0738c79077a42749cf8c3904c632aa0a3c0bb0b7229943b040f781ee344209ac6e701d9041627f85d5140d03f60408b7d00fa30ea060c0c1167d03de0ce83ab02f61d0c018806b01d60e0c43987750e7a1f3401c80f70af6393419d8caa81ef343c5f385dd14d103ae07580f716f215ec07e8761165d03f607580f716f215ec98d8b7502f62a4c1838b7b0e7a19c45b281cf274603b207dc6d50a1e14045ac83670b7103de39a8b7a81db0414076830709864ebc66080ed060e2ba41df9359275e330408280ed060e291c0c08b5f0fba33346648649097e01fc333809d0996)) (q (ReplayFast.packedGroup 6 0x19c47be405f808a00c490c874a80bb11dc277402581da0092022c00b164e01143a18b00808b011455a805f00ba2b2202fc0f500624c7c56c867f008a278c05b926b098e01a202ec9e301ea019454f838b032e12dc053807d054a11bc71c8683164e0d5c3b88dbb10d9011607a84c3006100962799066801700c4071800b050a02ac90c8025157201743ee806515462b9c4e88a8f077201f40cb8e38804b02ac07180310b0a48640b7800b0e2e0174436938b004a0e5c3ee8065065a042c0c484c7105a11f435683450e0a1c049a7813d00be08dc0838127008a06f4561405f8fbe041c046806902c6272202ec0310016012690c82b8801702ac01880e324320e040e3805d0b7200c402f80250e0a1c04436838101c648640e384c708fa00c43ee835d001647249a783bd027a19fc12280b7048618c4044804903b5017e1ef80310702038c90c81c700bb0174018838101c648640e382a9004e1cf456481bd15cd017655d8adb009f0a7c0de8026809b1c0c02140498092142c2838f6480933e8c2848f6a808f191c0604003800605aa01fc16d032500de177810e80672cdc055402b8a0202aa013c033212e009c102909e804f00cc84b80271fda012401f90a7242a05dc180909b008e0494224844b100a203484c804f07f21d9c01581f30c32046c6f790871f7e035c06680c700be3ca47c180370609011e01f90a702ee426c046891b213100fe019909703e6421c01f8135172a426a01fc6210dfe42940d99099089a013c349869f2146477c85040338066041c84f808d2132011c48d909a8067011c84d805d008e426c0138fed0066013490a403380663efc023909b004e3fb4092880507f200fc12b4033808e426c0138fed0066427c0838063088e426401585eb03ea421c02f8631013e48540928807100605742318d8b0061027e019909f008e426c0838063088e42640d981c080c700cc90b909e807f0bf43354033808e426c0138fed10c2383c031813f011a036c02790990bf600cc01f8477214a41fc206908709be13bc28b90a7242a1ac430d8309025608943764063808e426c02ec449213206cc0654047804e3fb402481350a1205dc09290a7100a48e40a186110385009e023909b004e027c84c808d08a200c401cc4c70072018a023c09f213202340dc909f0896013c0238f29019a06da023c09f213202340dc909f0896013c015805d0206048c403880302be118c0c2802b011a37bc023804b1f06421c0f58f850259040e015808d09ca3efc0f58f830206011c6f7405d813e426404681b9213e112c02e876523d6049428293ce813f06e484f809f026a3d6c84d409f8372427c224909b023a421c0f9909702ee027a08ec1b9213e112484d811d035d06e6319843f040a047484b90a71c3605dc84d41b78b720052068c5a1056101363fb843e804f04d40d780270a123fb408e9087087e07cc3819096804f01340dd81af036e4264026844d009e073408e908703e6187484b814303721f947df901d0ece009c0688dee839b053c0a481b9835e01340a28fed0a1206e40e1c703213d070638090a48377427c0dcc611024a4a3c0a141b7835e10441f984550dfe42940d9c4e311c246f409141af82ee429a0c2c0d12039036e083808d213e036c84c4169842a1424113407582d201d2081c0d1018e3db205dc0bb17aa1cf45fc40bb820602ec5569349055e06bc5d78bc917f219cc39a8bf701c64d3c5de827517e502ee556834f0d5a0e5c5fb873517f102961e080ba810703cc00a80a514b2020c2a2854f0daa143c27c847d0b71020e52b84ab01e6029452c8185002a15142a786d5260a48349b8850f09f2084c4f6837d142a191c1f980e501064c420c2c5710ae6297c98289ec814b00542d0801d13aa000c4f6856f09a6168c5018a6107721c540ab858b0ce206140528a5708b612ac3e188570fea1ccc283849c830b00542d0801d13aa000c4f681850eea471c51b80e301e5061600a85a1003a298433885a314060ee42c588570f1e1ccc2858184835f0e4c97341a987322eea0d3c50b1fc9069639e8a5283430d4c6ac40bd82da02f4504416d832e05b20cfc013034602420b1cfd502c63d3a0cdc091033a2cc20c9cb69166606744f9417b8b4205ea093d0c3024e42ea0c4c5b9015505ee0e0851c82f30e641254175986602aa0b8c73d165905b60d18bd482d314242839018823f02ac035811e82cf0aac1498a2682cb05e47f24125885204920afc42907ed0576214923a824710a4091414388521052046c43b011901a6034808c80cf019c046413f8882023209cc529011904d6219808c824f10ac0464107888a0232082c59d0b4903f68f386d8808b088c02240ef8d3a04d2071c7270155036e2fd82c481a7021c6398108814b005405286b9011902f64f9819914b1029600a800308520274079873d01f614a452c409d93f60664530409197a6065c5b340798a12141c8014075a2ae403c290850b010e00940844063898e005202dcffb0a16445a022d00d0a16454201dc03b008a1a1c16f80bd1ea901167d480bd1ead00ee34686991f5602f47ac402f805e00ec022805388aa03ac263831a808b036c909805d0e1e0d3c1a2834b00f204e40dd810a80771c441a78345069601e402d402f885218d435c80450dfe009404085b9089a075437f8b592692) (ReplayFast.packedGroup 6 0x216c3ad8597003610443bd803c803b00a4253821b003900f611f849d0072116c054403b88ca1cf4057401b802600a4067809d010e053c1a3814900a6049400d87071b3220cc944819f0132032401ac73d0105006e014809d0482142400d843f057206e4049401b850a01e2009c14f069a052401480630b06006c01a803b007a03ac073805300721964207810f0b8e180491f8d8b03aa021412180c3002500f6014808700c6134c2088595013a033c38a8189094e00e4054845b0ad612743fa87c302aa055c0b8403b84f600f41078602806b00a4043814f0e061c1431a8189239a113403a84e303ad006e01480630272021a000c029029e052400080e9020e1a3c00d8087006a1c0c48d8042806b1f7c41581648037053c1a38175021605ea000c01b000206bc0a783470052021c01a804d031100d63ef877b1fbe07f40b24001829203fc0a78347069a00a498092f5233a09ec5a58603038646c418890cf010e02ac00081f5034d006e0a78347069a0524014811103be05d40bd877b0fbe006c0e2827b007a2d2c11c80352362043c079923f007504460a78347069a052401480870006160c0c48039009a04443ef92f525e61c1c8e780e6822320cc3bd8042809b112c02640e9829e0d340a4812b01961c140ba8823023e06f42c140af948a2f140cb8b5c812700a4057402f816e19fc01482b702ce03a40414029869e00bc014813d012500be1a78110805305bc1a79349005205440a7802f009218e20b7c16f089606220b7c623027a109433c413d869e07dc0c484cb02230544017814e81f3041c09a906681bf05b431d816281b3357c095406581f20194075404f8286300c071921902de2f0c15c804f174d027e69d874319fd025e32380c081271c3c388932d0aca039a03dc097000501160678003008901b604f89d480cf4eb43a6404b831e06441e282468043117422f80c5083a0082016cb5b0e7a2d52007c00b0e99001e08391db001e001c87e81ad009607bc0338085094a447c8a9807b0d1e0ebc0198fd71eaa107c97585b721924cb430590131f4e07ec0be830901b201b40494007801e001c08381b5005a2bf48f88005027a1e9a007c1072286188c8ed90f50c7217f40f490bc800f041c0da802d000e132c09f9140800f139c0c0800f01be001c00291e90362171c20384ed022106d676c8ea30bf606d20bac14f0e0605d209ec0d108ee04f205ec14308ee02f2007c00f2155082609a810722a1081609f810722b9046e09a811a8257041c095412382461a5404042018c9233da0ffc107011a44420ebc1d70a0e142480541d787ca4022095c08d20bd0196032813d09cd019684784070812171c12980ea8093062426581430092019431082b7057200d40eb8163039e021c2a7812b0086032c0ff8201028a1c140f5412b813a02be05687350e7a02ba024c18900ca01242654065869e1884102861f0ba20194104909d077a329c0954209810201a4099406580ca1a1c040c08d010108161a782018aca14f20ffc20b25d2189430f82f30f4e454c0038005042236da067c671013902c6058861f0c42023409a9155227a07fc23e80ce83ff132c058c13f0c4204d48a6409d813a02c40ce819716e107ee87e8fa704b2458a0fbc18103a7050c0b140aba06e40d43429038811f2334979808f0155024e049879b03a507c60c0854902bd040e08187430e6a33da0d0d10503e6437a060c0c10fce1fc43c6878b0341049e25584b70029007609384ad0039027604e8a10819b04d48a740ab819a02aa0bdc17b015501d603a80aa81a30344055402f805e02aa029c053015507b68e280aa83d7084c05541d783ae02aa06fc0df0155025e04b80aa8223044405540fb81f602aa0f1c2290155077e9a780aa83bb1f7405541db886e02aa0ead2310155074640980aa839f1d8405541cd8d7202aa0e3c6cb0155070e5b680aa838330d405541bd96b202aa0ddd285015506e69b680aa836f4bc405541b3a63602aa0d7cbe30155067e98980aa83371efc0554199a66e02aa0c9c8550155061692c80aa83031684055416d8aee02aa0b5c5a30155058e2da80aa82bf16c4055415d8afa02aa0a1c579015504f694380aa808b19c4022412d8156154c2a585b4801b0034055412b861a198a056c2010159039e22a80e6824f12ac00a412589d602aa091c08d026a443a013c123004e07e4191412383fe095208ed19d05a203e208dc1072229042e3bd87de807f01ac01f41098e6a33f2081ccf50e7a34c207ac13f223102a600a801d833e066a00ac0a9140e00540818a7101ea0e5c539810914924d3c00e803126ae0ef43308a2a8213040c538933301eb03d452b41038e6a29ca054ca73002a1f7405440f58e7a29ca06dc74319c501e60fb81f080b701e402d40d78552059a066c5790629004e009864913f2283c0cc8a5e8197023409a905a817b108c9964063817a064a007c2c509de171c031800f23d1031e3388bdc815b02b45ee409f8e7a0112044cff303d23fe2040c1352275019604681352271018e2e4840308c1005e076849e8017005c005810880bf085c0fb81de802f02ac04085950062017c0c084c3002d017e09f80ab00ca017c022800b00c61cd42438a9d158e2acc152807d0772097a031c04500160daa02fc031243245ec022805f263e19fc05b8245090e))) (q (q (ReplayFast.packedGroup 6 0x1c0018011013a0ab43e4878d0f9638e43a180ef003e009602280e3067600b200fc7c90f1a1f2c3c78775055a0eac00f8c5501c6305c35991c71842081c62540218302001c0018b71010605ac04e8545243210bc04b8cf6803f0a947504011802200d200dc0391111004e31a86ce80230044005c0a7077235643c9875b0026001c0df873d039a002a009c181010e19c40a34011877206040038003010e05ac2a780cf006a029c0ce819722fa2d7404982c7033a0604003800302d6029c067858b000a02440cd872f0b56004a006c113083100260a58f7c800f05ac01880071abe019c0c440078062062401c8009019606240c0816b006200e4004800708fa003437f81d50e990036018818908fa06040b580390012001c2fd80870086007c206850f0e99002600481810a2e2bf4387400b802a01ac026800b16ce0aac0068bd319ee0ee48f38e390f1e09843ba80e306aa018464c400d83ba0132005c1dd015100260c480090cfe006c0128009004218ac08380cc8013132c00684cb0012006c01280e70016006c01280e700220704265847f00c5004600d802501ce132c23f847702861014008834d0b82018a008c4cb0012006c01280e7001703e409681c70022357a004c4cb00360094073847f08fa002c0048041233a18240e4817f04de209a004c01b004a039c23f847d00c6001400485cb0bb2009c5dd826b00760e7c0198241020212bc10481370a0e021a022c08b05f500ee01d8350802301140088181000d01160b580108043006c01280290041009e23e805080430adc06b811a8037009c010841f0036132a010c025004e0084975932d027e08142858107202100de0d28a44804f060401281d3004d00ae04f873d0211009e2658064803b00a400e40258cbe062400284ca8047074c018401b8ba60012008c15908fe06dc0c9839b00ba0dd2005c1070015001e04380e7033611f40038d5f0049001e9c1800e800b0734002800700d201b2005c1351d65002615c80530235001e0058005800a00240138039000e113c00885f2800f009c01c800501d6002430488cd004e001c01c86350035001e011802700720014004860901d6010433f80068047002446682310c123434015919d0286009c01c80230052001405280491dce00dc022404980121824686802700720014075836d0012008c8ce88cd014a00ac10680410286009c01c8029000a00dc02288750b7609f4944834d034205dc88681f321c901160dd8087097a016a01bc14305560aa4041815e8057009c1fe8009119a46740208609028600e40c28023000a48fc05b8055041603ac02b802b011e02cc8cf8045061e00dc13b80078c6a001a01bc07b069a05340a08036808b082c0a1848d02f2157c13782ef06ee1ada015c02700720024466800501d618d430740278012001401380e70bfa448431c81230092039a013d19d01be454a004c1890052050c00481b3010d00260028073004e002401c80ed011a42dc0fc81e922463e1487940278072448400480810a3200a40a18521039e011406540098072146401485fb0c7218940048521010e20f401381690162142c28381e71fed009e01c802908fa1c140ea806901e5002601c8143004e0d1c38281450366073c01580090f4d009e01c85fb0c721894024802680e7001403980eb08fe039a039c00500c700a4075803901ce11f403182b917760e84034802901e5018e014811b0492014e15584668067357c3ef401b8286031430784c08023050c22e916f022a07b2002c1cd000a0036014800b83ee002a003c0c510d20722002c01b001a001c02991db0db6050c01982b9047608e4247868b08ba0b64210932d083e4bac00880050e1a171c0e583d525ea053c96b80d880a7006c0068007028600cc0d9802323b610842db90c9083e0434002824d0b8e0ae40e5827b10f602541a680d880670adc06b81fe803700348ed81f7265a4bac00d802180be021a006c1f715f9001e48d8007004218a403b803300a600340a1848d03e24322006c00d00e6476c6fe90c90302050c0f1856080a718248a98d0d091500ce2f38005219206048ed8053038203c46ef899f0d1e00ca029cc7f08ee179c00290c923b637f406891b1081900868ed8143004211f402981f7265a4bac069801b820e006a029c02108ee008c0e08609008246740e48869018a18b4029818101a219ec350405380a6017e014800a80a7110c06f874c8043001c02980210c1234340e84021a3b60082029d1db02a6008609f823e800f476c003847d00a6018c09f8074800f008406e807923b61b6c40a8007038201040e4899f0d1e05fc05081eb0066153c2db92eb05fe06540a48244800f01e440a847707e6001c8ed805f028637f421f824909b60874042810d04fa06041588561081a145418e8272810b10fc1558321142501e68ed805f0c1218146fe80dd017a1c1a010c0210b924fd2010c5e7000a0044864818123b6017c206802113ce0ac203bc60103c901d60f790fa80c7080c029c10701e901360818029006100f62538188807706a415c401d8126027200dc0890a1643fc0f490d48027004c0a7801b0e0a062422681bc803700a40a78347010e004c04e80cf0076216c3ad8597029203fc1a6801d003604743018039082201dc054401b80260074014814f068e021c04e80cf0076) (ReplayFast.packedGroup 5 0xd542ed80ba800b05ac0048bdd0ce206040038003165a004425b80ad010e00142b7800d01761d6c103885b08ca2f12002c01100120604003800302d62cb40569219173601f45ee8671010e153c562878110a611940028bc4801b00240c0808702d6162c2a785390ade127405d80ed0daa3bca005c011001205ac00680c70022003434986950016001c0b58009015a060400180870b161cf459c815b07062fc490c8ba700fa206c06a85390ade1dbc3b880bb0fe61dd400d8016802300240b585bf01050036005800702d6002405680e30302000c2c5800d0e7a0ab459c8bc302e612dc5f892190ebe2e9a006c0e300120604003800302d6162c25b8b2d17720e1c04d8bd324322e6c152875e8017001c0b58009015a038c0c08003010e162c04e80cf03121c5439e84a701062cb45dc8155001602442b9845b23f602e43fa803f0f421a441aa8b9a8017038c5dc81cd2432051c07d8b9b0fea02ec03e84f480130604003800302d600340088009019e067401740098022002c0044011806a0026008816b0302001c001809d001a04842c582e1030e1e4c3ad800902661cbc0799219002900260b5800d05c206040038003013a19fc05b800902c23df2004c00d002605ac1708181000e000c04e867f016e0022009c013002205ac0c080070006027400681210b160b840c387930eb61e3c3ba8873004e05ac170867f016e06040438743045a322c0a3803924d5004e008816b0302001c001809d001a04842c582e1030e1e3c3ba8021243221cc013401182d606040038003013a003417080b70d6900360c080070006021c0b5854f00220274006808313f603cc0718a430026288c15180e10032005401b8005858e0012009c00d0022001c07980e31486060400189fb02d602740438545085e07840c683550caa29ec2fa8037002604e2006c16b0302001c0018011013a162c05384b7003e2dc40068c2f054a01f41c58dec801b060400380030022007c5b8816b013a15140068cf70182191c324842f1a15003600f80a702d606040038003002202742c592191a1600940168183001a03f2016c181000e000c5b88575071e05ac04e80870a9e1e3c3c98775108e1d6c6d7866901ca006c0f581470d7e3a92012c01f0022486468580070302000c5b8816b013a021c2c58553014a0e64663811707622ca4072813b0009007e053816b0302001c0018011013a154c1d587c90e861e3c3c687750f96007c012838302b6009c90c802d014a04bc671402d82d606040038003013a00940ad802724321d0c19d8070804f013407183550aba32c2012c16b0302001c001809d0049007e1d5816b0302)) (q (ReplayFast.packedGroup 4 0x165426987810f160d942e287151a15000e07b8005000e0134093815d008a0004282801900460e0c00f877500161f3400a8027001e02b40cc801280030024002874d000a021c0d981430052047c022804d003600f400180ad0022000408980248007001404381cf0252151c0014011800a021c0d981430a8e00c400e8129000700440018234803b047c004801c805b31c439a8c6e80271cf406d400b8016004a014c2ab0025009e0978012804b0414009402390e6004a010c1310025007e1538012803701fc00940198346004a00bc2011a15000e001819106be063c02c831d016a01bc0db9249009605241a6819f021d00560538013800a002407940118252053a006c00302c5002e0d1882e8013000c0ed40078006074a002c0030052008a001c18100be001c0b58009015a060400185450022001439e809d1672002c5f8887301c21e1c5d387ed008e10ba005c16b0012001439e80ad0e3a013a002c16b001202b40c08087000a073407d813901750016008800b000a02fc0b5800917ba1c5400380ad01c62ee40c08003165a1af405180870b1615142a78091001a00fc1aa920d0a1e0ae41af93d9023100360aa84d303b100160048181000e000c0b58b2d015a038c5dc838702aa2f7438a8011010e00145e9857308b6038424b8b9b0f02) (q (ReplayFast.packedGroup 1 0x134022802b02aa006c269859508b6000c00482dd00161c540d587c325c2215c3fa864d004200b439a8c2d0ce2062c2bf400b9a16005c38992e08013) (ReplayFast.packedGroup 0 0xd000e049c002800101ee05742a6856302da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30853 : (runProg 6 (evenMask 217) (s30853,get4 s30853 0) p30853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h39 h44 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,Z7339,(R u1 Z5 1)⟩,⟨(R u20 Z1007 20),(R Z4771 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1751,(R Z5306 u127 127),Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z6336 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,(R Z4015 u72 72),(R Z7483 u80 80),Z263⟩,⟨Z1199,(R (R Z4893 u72 72) u127 127),Z1199,Z1199⟩,⟨Z1966,(R Z5571 u127 127),Z1966,Z1966⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6510,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z501,Z4226,Z7625,Z501⟩,⟨Z1370,(R (R Z5011 u12 12) u127 127),Z1370,Z1370⟩,⟨Z2187,Z5738,Z2187,Z2187⟩,⟨(R u124 Z3082 124),Z6889,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z745,Z4555,Z745,Z745⟩,⟨(R u29 Z1502 29),Z5160,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6127,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7402 u80 80),(R u65 Z34 65)⟩,⟨Z1116,(R Z4811 u72 72),Z1116,Z1116⟩,⟨(R Z1813 u103 103),(R Z5453 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4054 u12 12),Z7507,(R Z299 u72 72)⟩,⟨Z1215,(R Z4923 u12 12),Z1215,Z1215⟩,⟨(R u39 Z2000 39),Z5606,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6550,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z541,Z4362,Z7680,Z541⟩,⟨Z1404,(R (R Z5046 u12 12) u127 127),Z1404,Z1404⟩,⟨(R Z2239 u108 108),(R Z5788 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3183,(R Z6940 u80 80),Z3183,Z3183⟩⟩,⟨⟨Z787,Z4651,Z787,Z787⟩,⟨(R u93 Z1535 93),Z5216,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6176 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,Z7141,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z7425 u80 80),(R u65 Z71 65)⟩,⟨Z1138,(R Z4836 u72 72),Z1138,Z1138⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5479,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u113 Z2714 113),Z6430,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,(R (R Z4118 u12 12) u127 127),Z7531,Z356⟩,⟨(R u93 Z1286 93),(R Z4959 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),Z5653,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2953,Z6592,Z2953,Z2953⟩⟩,⟨⟨Z563,Z4434,Z7743,Z563⟩,⟨(R u124 Z1443 124),Z5093,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2310 45),(R Z5868 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6977,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z926,(R Z4708 u127 127),Z926,Z926⟩,⟨(R u93 Z1590 93),Z5245,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6222,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3589,Z7207,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z3974 u12 12) u72 72),(R Z7449 u80 80),(R Z139 u68 68)⟩,⟨Z1172,(R (R Z4858 u72 72) u127 127),Z1172,Z1172⟩,⟨(R Z1920 u103 103),Z5519,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),Z6470,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4165,Z7570,(R u65 Z446 65)⟩,⟨Z1335,(R Z4985 u12 12),Z1335,Z1335⟩,⟨(R u44 Z2138 44),(R Z5701 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2991,Z6664,Z2991,Z2991⟩⟩,⟨⟨Z671,Z4518,Z7810,Z671⟩,⟨(R u93 Z1485 93),Z5129,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6071,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4749 u12 12) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5270,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6282,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R Z7296 u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7353,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4777 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5426,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6350,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z273,(R Z4028 u72 72),Z7490,Z273⟩,⟨Z1203,(R Z4904 u12 12),Z1203,Z1203⟩,⟨Z1972,(R Z5580 u127 127),Z1972,Z1972⟩,⟨(R u56 Z2843 56),Z6518,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z507,Z4231,Z7637,Z507⟩,⟨Z1380,(R Z5019 u12 12),Z1380,Z1380⟩,⟨(R u44 Z2198 44),(R Z5746 u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6902 u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z750,Z4584,Z750,Z750⟩,⟨(R u29 Z1507 29),Z5173,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6136,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,Z7095,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R Z7407 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1121,(R Z4816 u72 72),Z1121,Z1121⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6402,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4079 u12 12),Z7512,(R u39 Z310 39)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z4927 u12 12),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u39 Z2032 39),Z5615,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2859 56),Z6558,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z545,(R Z4368 u127 127),Z7694,Z545⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨(R u44 Z2244 44),Z5805,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3206 u128 128),Z6947,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z797,(R Z4671 u127 127),Z797,Z797⟩,⟨(R u29 Z1555 29),Z5222,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6187,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3536,Z7159,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R Z7430 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1144,(R Z4840 u72 72),Z1144,Z1144⟩,⟨Z1847,Z5492,Z1847,Z1847⟩,⟨(R u56 Z2748 56),Z6438,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u4 Z364 4),Z4123,Z7540,(R u4 Z364 4)⟩,⟨Z1304,(R (R Z4965 u12 12) u127 127),Z1304,Z1304⟩,⟨(R (R Z2077 u103 103) u120 120),Z5663,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z6608,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4452,Z7761,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1451,(R Z5101 u127 127),Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R Z6044 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z6987,Z3318,Z3318⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4733 u12 12) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6242,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z3984 u72 72),(R Z7456 u80 80),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1179,(R Z4866 u72 72),Z1179,Z1179⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨Z2785,Z6478,Z2785,Z2785⟩⟩,⟨⟨Z478,(R Z4186 u127 127),Z7580,Z478⟩,⟨Z1347,(R Z4992 u12 12),Z1347,Z1347⟩,⟨Z2156,Z5712,Z2156,Z2156⟩,⟨(R Z3020 u60 60),Z6676,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z695,Z4530,Z7844,Z695⟩,⟨(R u93 Z1489 93),Z5141,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3373,Z7062,Z3373,Z3373⟩⟩,⟨⟨(R u20 (R u4 Z992 4) 20),(R Z4754 u72 72),(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5276 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6301 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,(R Z7305 u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7371,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z4783 u72 72) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6356,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,(R Z4042 u72 72),Z7495,Z290⟩,⟨(R u20 Z1207 20),(R Z4910 u12 12),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1976,Z5593,Z1976,Z1976⟩,⟨(R u56 Z2847 56),Z6528,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z511,(R Z4250 u127 127),Z7646,Z511⟩,⟨Z1384,(R Z5024 u12 12),Z1384,Z1384⟩,⟨Z2215,(R Z5760 u127 127),Z2215,Z2215⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6913,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4599,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5181,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3463,Z7107,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R Z7414 u80 80),(R u1 Z43 1)⟩,⟨Z1127,(R Z4821 u72 72),Z1127,Z1127⟩,⟨(R u44 Z1826 44),Z5464,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6410,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4094 u12 12),Z7518,(R Z347 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4932 u12 12),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2037 39),(R Z5624 u127 127),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2895 49),Z6572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4414,Z7724,Z550⟩,⟨Z1412,Z5064,Z1412,Z1412⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z5816 u127 127),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u64 Z3216 64),Z6955,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5229,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6198,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3543,(R Z7173 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R Z7436 u80 80),(R u1 Z103 1)⟩,⟨Z1148,(R Z4847 u72 72),Z1148,Z1148⟩,⟨(R (R Z1866 u68 68) u108 108),Z5501,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2759,Z6450,Z2759,Z2759⟩⟩,⟨⟨(R u4 Z371 4),Z4143,Z7544,(R u4 Z371 4)⟩,⟨Z1315,(R Z4972 u12 12),Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u120 120),Z5678,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2976 124),Z6616,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4475,Z7785,(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R Z1460 u84 84),Z5113,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z6054,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z6996,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4738 u12 12) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1627,Z5258,Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z6252,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,Z7227,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3994 u72 72),(R Z7464 u80 80),(R u65 Z226 65)⟩,⟨Z1184,(R Z4874 u72 72),Z1184,Z1184⟩,⟨Z1947,(R Z5541 u127 127),Z1947,Z1947⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6486,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z486,Z4202,Z7585,Z486⟩,⟨Z1353,(R Z5000 u12 12),Z1353,Z1353⟩,⟨Z2172,Z5719,Z2172,Z2172⟩,⟨Z3025,Z6684,Z3025,Z3025⟩⟩,⟨⟨(R Z718 u80 80),Z4536,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5147 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3393,(R Z7070 u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z996 20),(R Z4759 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5284 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6308 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3679,Z7312,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7395,(R u65 Z29 65)⟩,⟨Z1102,(R Z4804 u72 72),Z1102,Z1102⟩,⟨Z1800,Z5444,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4047 u72 72) u127 127),Z7502,(R Z295 u72 72)⟩,⟨(R u56 Z1211 56),(R Z4915 u12 12),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u39 Z1989 39),Z5599,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6539,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4326,Z7661,(R Z534 u12 12)⟩,⟨Z1392,(R Z5037 u12 12),Z1392,Z1392⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6934 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z780,(R Z4618 u127 127),Z780,Z780⟩,⟨(R u93 Z1531 93),(R Z5192 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3493,Z7114,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R Z7419 u80 80),(R u65 Z67 65)⟩,⟨Z1133,(R Z4829 u72 72),Z1133,Z1133⟩,⟨(R u44 Z1832 44),(R Z5472 u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6418,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4104 u12 12),Z7523,(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4953 u12 12),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2042 56),(R Z5642 u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2934 113),Z6584,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,Z4422,Z7736,Z559⟩,⟨(R u20 Z1418 20),(R Z5072 u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2299 45),(R Z5846 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3268 64),Z6965,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4692 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5236,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6212,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3572,(R Z7196 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7442 u80 80),(R u65 Z127 65)⟩,⟨Z1167,(R Z4852 u72 72),Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u108 108),Z5510,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2777,Z6458,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),Z4151,Z7558,(R u1 Z408 1)⟩,⟨Z1329,(R (R Z4978 u12 12) u127 127),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R Z5692 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),Z6656,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4507,Z7803,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),Z5122,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7027,Z3333,Z3333⟩⟩,⟨⟨Z982,(R (R Z4742 u12 12) u72 72),Z982,Z982⟩,⟨(R Z1654 u128 128),Z5263,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,Z7281,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,(R Z4007 u72 72),(R Z7475 u80 80),Z247⟩,⟨Z1195,(R Z4887 u72 72),Z1195,Z1195⟩,⟨Z1957,(R Z5550 u127 127),Z1957,Z1957⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6498,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z497,Z4212,Z7601,Z497⟩,⟨Z1357,(R Z5005 u12 12),Z1357,Z1357⟩,⟨(R Z2183 u108 108),Z5732,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3034 124),Z6696,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z722,(R Z4550 u127 127),Z722,Z722⟩,⟨(R u93 Z1498 93),Z5155,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,(R Z7076 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),(R Z4766 u72 72),(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,⟨Z1735,(R Z5297 u127 127),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6326 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3686,Z7326,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7341,(R u1 Z18 1)⟩,⟨(R u20 (R u4 Z1008 4) 20),(R Z4773 u72 72),(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨Z1755,(R Z5312 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6338 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,(R Z4016 u72 72),(R Z7484 u80 80),Z267⟩,⟨Z1200,(R Z4896 u72 72),Z1200,Z1200⟩,⟨Z1969,Z5575,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z6512,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z504,Z4227,Z7628,Z504⟩,⟨Z1374,(R Z5014 u12 12),Z1374,Z1374⟩,⟨(R Z2188 u108 108),Z5741,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3087 124),Z6893,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z746,Z4556,Z746,Z746⟩,⟨(R u29 Z1503 29),Z5163,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3452,Z7083,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7403 u80 80),Z35⟩,⟨Z1117,(R (R Z4812 u72 72) u127 127),Z1117,Z1117⟩,⟨(R Z1814 u103 103),Z5454,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6386,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,(R Z4055 u12 12),Z7508,Z300⟩,⟨(R u56 Z1216 56),(R Z4924 u12 12),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z2001 39),(R Z5607 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2856 56),Z6552,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z542,Z4364,Z7688,Z542⟩,⟨Z1405,(R Z5049 u12 12),Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z5797,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,(R Z6941 u80 80),Z3201,Z3201⟩⟩,⟨⟨Z791,Z4652,Z791,Z791⟩,⟨(R u93 Z1536 93),Z5217,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z6178,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3530,Z7143,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3868,(R Z7426 u80 80),(R Z87 u68 68)⟩,⟨Z1140,(R (R Z4837 u72 72) u127 127),Z1140,Z1140⟩,⟨(R u4 Z1837 4),(R Z5480 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u4 Z358 4),(R (R Z4119 u12 12) u127 127),Z7533,(R u4 Z358 4)⟩,⟨(R u93 Z1287 93),(R Z4960 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2049 56),Z5658,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2965,Z6594,Z2965,Z2965⟩⟩,⟨⟨Z564,Z4442,Z7754,Z564⟩,⟨Z1445,Z5096,Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6030,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6978,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z927,(R Z4730 u127 127),Z927,Z927⟩,⟨(R u93 Z1591 93),(R Z5246 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z6226,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3591,Z7210,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z147 4) 20),(R Z3978 u72 72),(R Z7451 u80 80),(R u20 (R u4 Z147 4) 20)⟩,⟨Z1173,(R Z4859 u72 72),Z1173,Z1173⟩,⟨Z1924,(R Z5520 u127 127),Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z6472,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z455,Z4167,Z7572,Z455⟩,⟨Z1341,(R Z4986 u12 12),Z1341,Z1341⟩,⟨(R u44 Z2150 44),(R Z5707 u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,Z6666,Z2997,Z2997⟩⟩,⟨⟨Z682,Z4519,Z7833,Z682⟩,⟨(R u93 Z1486 93),Z5133,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6072,Z2329,Z2329⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨Z988,(R (R (R Z4750 u12 12) u72 72) u127 127),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6286,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R Z7298 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7360,(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z4778 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R Z5430 u127 127),Z1761,Z1761⟩,⟨Z2575,Z6352,Z2575,Z2575⟩⟩,⟨⟨Z281,(R Z4030 u72 72),Z7491,Z281⟩,⟨Z1204,(R Z4906 u12 12),Z1204,Z1204⟩,⟨Z1973,(R Z5586 u127 127),Z1973,Z1973⟩,⟨(R u56 Z2844 56),Z6520,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z508,Z4246,Z7638,Z508⟩,⟨Z1381,(R (R Z5020 u12 12) u127 127),Z1381,Z1381⟩,⟨(R u44 Z2199 44),(R Z5752 u127 127),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6903,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z767,(R Z4587 u127 127),Z767,Z767⟩,⟨(R u29 Z1508 29),Z5176,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R Z7409 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1122,(R Z4817 u72 72),Z1122,Z1122⟩,⟨(R u44 Z1820 44),Z5459,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),Z6404,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4083 u12 12),Z7514,(R u39 Z320 39)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z4928 u12 12),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5616 u127 127),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6562,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z546,Z4378,Z7703,Z546⟩,⟨Z1409,Z5059,Z1409,Z1409⟩,⟨(R u44 Z2247 44),(R Z5806 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3207 u128 128),Z6949,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4672 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5224,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 Z2453 44),Z6188,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3538,Z7163,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R Z7431 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1145,(R Z4842 u72 72),Z1145,Z1145⟩,⟨Z1850,(R Z5493 u127 127),Z1850,Z1850⟩,⟨(R u56 Z2749 56),Z6440,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u4 Z365 4),Z4124,Z7541,(R u4 Z365 4)⟩,⟨Z1307,(R Z4968 u12 12),Z1307,Z1307⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5667,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z6610,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4466 u127 127),Z7770,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5105,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4734 u12 12) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u64 Z1624 64),Z5253,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z6246,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,Z7222,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),(R Z3990 u72 72),(R Z7457 u80 80),(R (R u4 Z163 4) u12 12)⟩,⟨Z1180,(R (R Z4867 u72 72) u127 127),Z1180,Z1180⟩,⟨Z1943,Z5536,Z1943,Z1943⟩,⟨(R Z2786 u120 120),Z6480,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4187 u127 127),Z7582,(R Z482 u12 12)⟩,⟨Z1348,(R Z4993 u12 12),Z1348,Z1348⟩,⟨Z2161,Z5715,Z2161,Z2161⟩,⟨(R Z3022 u60 60),Z6678,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z696,Z4531,Z7846,Z696⟩,⟨(R u93 Z1490 93),Z5142,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z993 20),(R Z4756 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5278,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6302 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3674,Z7307,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,Z7383,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z4799 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),Z5438,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z291,(R Z4043 u72 72),Z7496,Z291⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z4911 u12 12),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u39 Z1983 39),Z5596,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6534,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z512,(R Z4251 u127 127),Z7647,Z512⟩,⟨Z1388,(R Z5027 u12 12),Z1388,Z1388⟩,⟨Z2229,Z5769,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6928,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z774 u80 80),Z4600,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5182 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6153,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,Z7110,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3850,(R Z7415 u80 80),(R u1 Z44 1)⟩,⟨Z1128,(R Z4824 u72 72),Z1128,Z1128⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5467,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2628,Z6412,Z2628,Z2628⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4095 u12 12),Z7519,(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4935 u12 12),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5633,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4416,Z7725,Z551⟩,⟨Z1413,Z5066,Z1413,Z1413⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5841,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3237,Z6956,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4689 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5230,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6200,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3564,(R Z7189 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7438 u80 80),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z4848 u72 72) u127 127),Z1154,Z1154⟩,⟨(R Z1867 u68 68),(R Z5502 u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2768,Z6452,Z2768,Z2768⟩⟩,⟨⟨(R u4 Z372 4),Z4146,Z7552,(R u4 Z372 4)⟩,⟨Z1321,(R Z4973 u12 12),Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z5679 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z6620,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z618,Z4479,Z7789,Z618⟩,⟨(R u29 Z1468 29),(R Z5114 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6055,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3324,Z7011,Z3324,Z3324⟩⟩,⟨⟨Z962,(R (R Z4739 u12 12) u72 72),Z962,Z962⟩,⟨Z1637,Z5259,Z1637,Z1637⟩,⟨(R u113 Z2512 113),Z6254,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,Z7234,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3996 u72 72),(R Z7465 u80 80),(R u65 Z227 65)⟩,⟨Z1186,(R (R Z4875 u72 72) u127 127),Z1186,Z1186⟩,⟨Z1948,Z5545,Z1948,Z1948⟩,⟨(R u56 Z2796 56),Z6488,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z488,Z4206,Z7588,Z488⟩,⟨Z1354,(R (R Z5001 u12 12) u127 127),Z1354,Z1354⟩,⟨Z2179,Z5720,Z2179,Z2179⟩,⟨(R u124 Z3028 124),Z6690,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4546,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),Z5148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6102,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,(R Z7071 u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u20 (R u4 Z997 4) 20),(R Z4761 u72 72),(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6309 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3680,Z7314,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7398 u80 80),(R u65 Z30 65)⟩,⟨Z1107,(R Z4806 u72 72),Z1107,Z1107⟩,⟨Z1801,Z5445,Z1801,Z1801⟩,⟨(R u49 Z2590 49),Z6370,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4048 u72 72) u127 127),Z7503,(R Z296 u72 72)⟩,⟨(R u20 Z1212 20),(R Z4916 u12 12),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1996 39),Z5601,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),Z6540,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z536 u12 12),Z4334,Z7662,(R Z536 u12 12)⟩,⟨Z1394,(R Z5040 u12 12),Z1394,Z1394⟩,⟨(R Z2236 u108 108),(R Z5778 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6935 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z781,(R Z4619 u127 127),Z781,Z781⟩,⟨(R u93 Z1532 93),Z5211,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6158,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3500,Z7119,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3856,(R Z7421 u80 80),(R u65 Z68 65)⟩,⟨Z1134,(R Z4831 u72 72),Z1134,Z1134⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5474,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2681,Z6420,Z2681,Z2681⟩⟩,⟨⟨(R Z352 u103 103),(R Z4114 u12 12),Z7525,(R Z352 u103 103)⟩,⟨Z1254,(R Z4955 u12 12),Z1254,Z1254⟩,⟨(R u56 Z2044 56),Z5645,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z4426,Z7737,Z560⟩,⟨(R u20 Z1424 20),Z5090,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2300 45),(R Z5852 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6971,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5237,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6214,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3574,(R Z7198 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R Z7444 u80 80),(R u65 Z128 65)⟩,⟨Z1169,(R Z4853 u72 72),Z1169,Z1169⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5512,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2778,Z6460,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z4155,Z7559,(R u65 Z434 65)⟩,⟨Z1330,(R Z4980 u12 12),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z6658,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4510 u127 127),Z7804,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5126 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6066,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z7029,Z3335,Z3335⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4744 u12 12) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5266,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z6274,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,Z7283,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z255,(R Z4008 u72 72),(R Z7477 u80 80),Z255⟩,⟨Z1196,(R (R Z4888 u72 72) u127 127),Z1196,Z1196⟩,⟨Z1961,Z5554,Z1961,Z1961⟩,⟨(R (R Z2835 u120 120) u127 127),Z6500,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z498,Z4215,Z7606,Z498⟩,⟨Z1359,(R Z5006 u12 12),Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z5733,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3035 124),Z6702,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z724,(R Z4551 u127 127),Z724,Z724⟩,⟨(R u93 Z1499 93),(R Z5156 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z6118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3422,(R Z7077 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4767 u72 72) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R Z6328 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3688,Z7334,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3725,Z7344,(R u65 Z19 65)⟩,⟨(R u20 (R u4 Z1009 4) 20),(R Z4774 u72 72),(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,⟨Z1756,Z5420,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6342 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z269,(R Z4022 u72 72),(R Z7486 u80 80),Z269⟩,⟨Z1201,(R (R Z4897 u72 72) u127 127),Z1201,Z1201⟩,⟨Z1970,(R Z5576 u127 127),Z1970,Z1970⟩,⟨(R u56 Z2841 56),Z6514,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z505,Z4229,Z7634,Z505⟩,⟨Z1375,(R Z5015 u12 12),Z1375,Z1375⟩,⟨Z2189,(R Z5742 u127 127),Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z6896,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z747,Z4563,Z747,Z747⟩,⟨(R u29 Z1505 29),(R Z5164 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,Z7087,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R Z7405 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,(R Z4813 u72 72),Z1118,Z1118⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6390,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,(R Z4062 u12 12),Z7509,Z308⟩,⟨(R u56 Z1217 56),(R Z4925 u12 12),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z2002 39),Z5608,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6554,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z543,(R Z4366 u127 127),Z7689,Z543⟩,⟨Z1406,(R (R Z5050 u12 12) u127 127),Z1406,Z1406⟩,⟨Z2241,(R Z5801 u127 127),Z2241,Z2241⟩,⟨Z3202,(R Z6942 u80 80),Z3202,Z3202⟩⟩,⟨⟨Z792,Z4667,Z792,Z792⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6182,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,Z7148,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7428 u80 80),Z88⟩,⟨Z1142,(R Z4838 u72 72),Z1142,Z1142⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5488,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2731,Z6434,Z2731,Z2731⟩⟩,⟨⟨(R u4 Z359 4),(R (R Z4120 u12 12) u127 127),Z7535,(R u4 Z359 4)⟩,⟨(R u93 Z1292 93),(R Z4961 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2050 56),Z5661,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2967 u60 60),Z6596,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z594,Z4446,Z7755,Z594⟩,⟨(R u124 Z1446 124),Z5097,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6034,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3280 64),Z6979,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4731 u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),Z5247,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z6234 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3594,Z7211,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z153 4) 20),(R Z3980 u72 72),(R Z7453 u80 80),(R u20 (R u4 Z153 4) 20)⟩,⟨Z1175,(R Z4862 u72 72),Z1175,Z1175⟩,⟨Z1931,Z5522,Z1931,Z1931⟩,⟨(R Z2783 u120 120),Z6474,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,Z4182,Z7576,Z459⟩,⟨Z1343,(R Z4989 u12 12),Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z5708,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨Z692,Z4526,Z7835,Z692⟩,⟨(R u93 Z1487 93),Z5138,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3355,Z7059,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z990 20),(R Z4751 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z6294 u80 80),Z2522,Z2522⟩,⟨Z3651,(R Z7301 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7364,(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4779 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6353,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,(R Z4031 u72 72),Z7492,Z282⟩,⟨(R u56 Z1205 56),(R Z4907 u12 12),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1974,Z5587,Z1974,Z1974⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6524,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z509,Z4247,Z7641,Z509⟩,⟨Z1382,(R Z5022 u12 12),Z1382,Z1382⟩,⟨Z2205,Z5754,Z2205,Z2205⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6904,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4588 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5177 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6146,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,Z7101,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R Z7411 u80 80),(R u1 Z40 1)⟩,⟨Z1124,(R Z4819 u72 72),Z1124,Z1124⟩,⟨(R u4 Z1822 4),Z5462,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2615 113),Z6406,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,(R Z4086 u12 12),Z7516,Z340⟩,⟨(R u56 Z1221 56),(R Z4930 u12 12),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z2034 39),Z5620,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 Z2863 56),Z6564,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z547,Z4388,Z7718,Z547⟩,⟨Z1410,Z5062,Z1410,Z1410⟩,⟨(R u44 Z2253 44),Z5809,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3208 u128 128),Z6951,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5225,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z6190,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,⟨Z3540,Z7165,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R Z7432 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1146,(R Z4843 u72 72),Z1146,Z1146⟩,⟨Z1856,Z5497,Z1856,Z1856⟩,⟨(R u56 Z2750 56),Z6442,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u4 Z366 4),Z4132,Z7542,(R u4 Z366 4)⟩,⟨Z1309,(R Z4969 u12 12),Z1309,Z1309⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5670,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2973 124),Z6612,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4467 u127 127),Z7774,(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 Z1455 124),Z5109,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,Z6990,Z3320,Z3320⟩⟩,⟨⟨Z934,(R (R Z4736 u12 12) u72 72),Z934,Z934⟩,⟨(R u64 Z1625 64),Z5256,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2509 113),Z6248,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,Z7223,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3991 u72 72),(R Z7459 u80 80),(R u1 Z195 1)⟩,⟨Z1181,(R Z4869 u72 72),Z1181,Z1181⟩,⟨Z1945,Z5537,Z1945,Z1945⟩,⟨Z2787,Z6482,Z2787,Z2787⟩⟩,⟨⟨(R Z483 u12 12),(R Z4188 u127 127),Z7583,(R Z483 u12 12)⟩,⟨Z1349,(R Z4995 u12 12),Z1349,Z1349⟩,⟨Z2170,(R Z5716 u127 127),Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z6680,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z714,Z4532,Z714,Z714⟩,⟨(R u93 Z1491 93),Z5143,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3376,(R Z7068 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u20 Z994 20),(R Z4757 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6303 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3675,Z7308,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,Z7386,(R u65 Z27 65)⟩,⟨Z1091,(R Z4802 u72 72),Z1091,Z1091⟩,⟨Z1789,Z5441,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6362,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,(R Z4044 u72 72),Z7498,Z293⟩,⟨Z1209,(R Z4912 u12 12),Z1209,Z1209⟩,⟨(R u39 Z1984 39),(R Z5597 u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6536,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z524,(R Z4252 u127 127),Z7654,Z524⟩,⟨Z1389,(R (R Z5028 u12 12) u127 127),Z1389,Z1389⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6932 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4615,Z776,Z776⟩,⟨(R u93 Z1529 93),Z5185,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6154,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3465,Z7112,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R Z7417 u80 80),(R u1 Z45 1)⟩,⟨Z1131,(R (R Z4825 u72 72) u127 127),Z1131,Z1131⟩,⟨(R u4 Z1828 4),Z5468,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2662 124),Z6414,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4096 u12 12),Z7520,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4936 u12 12) u127 127),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z2039 39),(R Z5637 u127 127),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2928 113),Z6580,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,(R Z4418 u127 127),Z7728,Z555⟩,⟨Z1414,Z5067,Z1414,Z1414⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z5842 u127 127),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6957,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4690 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5233,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6204,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3566,(R Z7190 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R Z7439 u80 80),(R u65 Z125 65)⟩,⟨Z1155,(R Z4849 u72 72),Z1155,Z1155⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5508 u127 127),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2769,Z6454,Z2769,Z2769⟩⟩,⟨⟨Z377,Z4147,Z7555,Z377⟩,⟨Z1327,(R Z4974 u12 12),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5688,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),Z6624,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4487,Z7792,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5116,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6058,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7022,Z3326,Z3326⟩⟩,⟨⟨Z979,(R (R Z4740 u12 12) u72 72),Z979,Z979⟩,⟨Z1643,Z5261,Z1643,Z1643⟩,⟨(R u113 Z2513 113),Z6258,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,Z7251,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3998 u72 72),(R Z7466 u80 80),(R u65 Z232 65)⟩,⟨Z1193,(R Z4883 u72 72),Z1193,Z1193⟩,⟨Z1950,Z5546,Z1950,Z1950⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6494,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z489,Z4210,Z7592,Z489⟩,⟨Z1355,(R Z5002 u12 12),Z1355,Z1355⟩,⟨Z2180,Z5723,Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z6692,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4547,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),Z5151,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z6106,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3397,(R Z7073 u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u20 (R u4 Z999 4) 20),(R Z4762 u72 72),(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨Z1723,Z5293,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z6310 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3682,Z7318,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3765,(R Z7399 u80 80),(R u65 Z31 65)⟩,⟨Z1111,(R Z4807 u72 72),Z1111,Z1111⟩,⟨Z1811,Z5449,Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6372,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4050 u12 12),Z7504,(R Z297 u72 72)⟩,⟨(R u20 Z1213 20),(R Z4919 u12 12),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1998 39),Z5602,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2853 56),Z6546,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z537 u12 12),Z4336,Z7663,(R Z537 u12 12)⟩,⟨Z1395,(R (R Z5041 u12 12) u127 127),Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z5781,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,(R Z6937 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z785,(R Z4620 u127 127),Z785,Z785⟩,⟨(R u93 Z1533 93),Z5212,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6162,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3857,(R Z7423 u80 80),(R u65 Z69 65)⟩,⟨Z1135,(R Z4832 u72 72),Z1135,Z1135⟩,⟨(R u4 Z1834 4),Z5475,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2682 49),Z6426,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4115 u12 12),Z7526,(R u4 Z354 4)⟩,⟨(R u29 Z1255 29),(R Z4956 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R Z5646 u127 127),Z2045,Z2045⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨Z561,Z4430,Z7739,Z561⟩,⟨Z1440,Z5091,Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z5855,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6974,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4704,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),Z5240,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6216,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,(R Z7200 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7445 u80 80),(R u65 Z129 65)⟩,⟨Z1170,(R Z4854 u72 72),Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z5514,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z6462,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4156,Z7567,(R u65 Z440 65)⟩,⟨Z1332,(R Z4981 u12 12),Z1332,Z1332⟩,⟨(R u109 Z2122 109),(R Z5697 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),Z6660,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4515,Z7806,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5127,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6068,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z7032,Z3337,Z3337⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4745 u12 12) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5267 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),Z6276,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7285,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z261,(R Z4011 u72 72),(R Z7479 u80 80),Z261⟩,⟨Z1197,(R Z4889 u72 72),Z1197,Z1197⟩,⟨Z1962,(R Z5558 u127 127),Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),Z6502,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z499,Z4216,Z7618,Z499⟩,⟨Z1360,(R Z5007 u12 12),Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z5736,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3051 u127 127),Z6884,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z729,(R Z4552 u127 127),Z729,Z729⟩,⟨Z1500,Z5158,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6122,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,(R Z7078 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),(R Z4769 u72 72),(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨Z1749,(R Z5302 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R Z6330 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3708,Z7335,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7351,(R u65 Z20 65)⟩,⟨Z1042,(R Z4775 u72 72),Z1042,Z1042⟩,⟨Z1759,Z5421,Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R Z6344 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,(R Z4023 u72 72),Z7489,Z270⟩,⟨(R u20 Z1202 20),(R (R Z4903 u72 72) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6516,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z506,Z4230,Z7635,Z506⟩,⟨Z1376,(R Z5016 u12 12),Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z5745,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6897,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z748,Z4583,Z748,Z748⟩,⟨(R u29 Z1506 29),Z5172,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6134,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3455,Z7089,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R Z7406 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,(R Z4815 u72 72),Z1119,Z1119⟩,⟨(R Z1817 u103 103),Z5457,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6394,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4070 u12 12),Z7510,(R u39 Z309 39)⟩,⟨(R u20 Z1218 20),(R Z4926 u12 12),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6556,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z544,(R Z4367 u127 127),Z7692,Z544⟩,⟨Z1407,(R (R Z5056 u12 12) u127 127),Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z5802,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3205 u128 128),(R Z6944 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z793,Z4668,Z793,Z793⟩,⟨(R u29 Z1554 29),(R Z5221 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6186,Z2435,Z2435⟩,⟨Z3533,Z7158,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R Z7429 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1143,(R Z4839 u72 72),Z1143,Z1143⟩,⟨Z1845,Z5489,Z1845,Z1845⟩,⟨Z2734,Z6436,Z2734,Z2734⟩⟩,⟨⟨(R u4 Z360 4),Z4122,Z7537,(R u4 Z360 4)⟩,⟨(R u93 Z1293 93),(R Z4964 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R Z5662 u127 127),Z2067,Z2067⟩,⟨(R Z2968 u60 60),Z6606,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4450,Z7759,(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1449 124),Z5100,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),(R Z6042 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6984,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4732 u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1604 u127 127),Z5248,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3596,Z7213,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),(R Z3983 u72 72),(R Z7455 u80 80),(R u20 (R u4 Z157 4) 20)⟩,⟨Z1177,(R Z4863 u72 72),Z1177,Z1177⟩,⟨Z1936,Z5527,Z1936,Z1936⟩,⟨(R Z2784 u120 120),Z6476,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z466,Z4183,Z7578,Z466⟩,⟨Z1344,(R (R Z4990 u12 12) u127 127),Z1344,Z1344⟩,⟨(R u44 Z2152 44),Z5710,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6674,Z3018,Z3018⟩⟩,⟨⟨Z694,Z4527,Z7843,Z694⟩,⟨(R u93 Z1488 93),Z5139,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z991 20),(R Z4753 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5275,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6298 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3671,(R Z7302 u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7367,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4782 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5434,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6354,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,(R Z4032 u72 72),Z7493,Z283⟩,⟨(R u20 Z1206 20),(R Z4908 u12 12),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,Z5588,Z1975,Z1975⟩,⟨(R u56 Z2846 56),Z6526,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z510,Z4248,Z7643,Z510⟩,⟨Z1383,(R Z5023 u12 12),Z1383,Z1383⟩,⟨Z2209,Z5759,Z2209,Z2209⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6905,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4595,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1510 29),Z5178,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6148,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3462,Z7103,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R Z7412 u80 80),(R u1 Z42 1)⟩,⟨Z1125,(R Z4820 u72 72),Z1125,Z1125⟩,⟨(R u4 Z1825 4),(R Z5463 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2616 113),Z6408,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,(R Z4087 u12 12),Z7517,Z343⟩,⟨Z1229,(R Z4931 u12 12),Z1229,Z1229⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5623,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2893,Z6570,Z2893,Z2893⟩⟩,⟨⟨Z548,Z4395,Z7723,Z548⟩,⟨Z1411,Z5063,Z1411,Z1411⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R Z5810 u127 127),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3209,Z6954,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4687,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5228,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2455 64),Z6194,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3542,Z7168,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R Z7435 u80 80),(R u1 Z99 1)⟩,⟨Z1147,(R Z4844 u72 72),Z1147,Z1147⟩,⟨(R Z1865 u108 108),(R Z5498 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2754,Z6444,Z2754,Z2754⟩⟩,⟨⟨(R u4 Z370 4),Z4134,Z7543,(R u4 Z370 4)⟩,⟨Z1310,(R Z4970 u12 12),Z1310,Z1310⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5671 u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),Z6614,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4471,Z7783,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5110,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3321,Z6995,Z3321,Z3321⟩⟩,⟨⟨Z936,(R (R Z4737 u12 12) u72 72),Z936,Z936⟩,⟨(R u64 Z1626 64),(R Z5257 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2510 113),Z6250,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,Z7225,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3992 u72 72),(R Z7462 u80 80),(R u65 Z221 65)⟩,⟨Z1182,(R Z4871 u72 72),Z1182,Z1182⟩,⟨Z1946,Z5540,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6484,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z485 u12 12),Z4200,Z7584,(R Z485 u12 12)⟩,⟨Z1350,(R Z4997 u12 12),Z1350,Z1350⟩,⟨Z2171,Z5718,Z2171,Z2171⟩,⟨(R Z3024 u60 60),Z6682,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z715,Z4534,Z715,Z715⟩,⟨(R u93 Z1492 93),Z5146,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6090,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3392,(R Z7069 u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u20 (R u4 Z995 4) 20),(R Z4758 u72 72),(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5283,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6306 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3677,Z7311,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7390,(R u65 Z28 65)⟩,⟨Z1095,(R Z4803 u72 72),Z1095,Z1095⟩,⟨Z1799,(R Z5442 u127 127),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4046 u72 72) u127 127),Z7501,(R Z294 u72 72)⟩,⟨(R u56 Z1210 56),(R Z4914 u12 12),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1987 39),Z5598,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2850 56),Z6537,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z531,Z4314,Z7658,Z531⟩,⟨Z1391,(R Z5036 u12 12),Z1391,Z1391⟩,⟨Z2232,(R Z5773 u127 127),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6933 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z779,Z4616,Z779,Z779⟩,⟨(R u93 Z1530 93),(R Z5186 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z6155,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3467,Z7113,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7418 u80 80),(R u65 Z66 65)⟩,⟨Z1132,(R Z4827 u72 72),Z1132,Z1132⟩,⟨(R u4 Z1831 4),Z5471,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2668 124),Z6416,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4099 u12 12),Z7522,(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4952 u12 12),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5641,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2933 113),Z6582,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R Z4420 u127 127),Z7735,Z557⟩,⟨(R u20 Z1415 20),Z5068,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2297 45),Z5845,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3267 64),Z6960,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4691 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5234 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6210,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3568,(R Z7194 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7440 u80 80),(R u65 Z126 65)⟩,⟨Z1158,(R Z4850 u72 72),Z1158,Z1158⟩,⟨(R (R Z1869 u68 68) u108 108),Z5509,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2770,Z6456,Z2770,Z2770⟩⟩,⟨⟨Z406,Z4148,Z7557,Z406⟩,⟨Z1328,(R Z4977 u12 12),Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z5691,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),Z6654,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4506,Z7794,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),Z5121,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6060,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,Z7023,Z3327,Z3327⟩⟩,⟨⟨Z980,(R (R Z4741 u12 12) u72 72),Z980,Z980⟩,⟨(R Z1653 u80 80),Z5262,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3637,Z7278,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z244,(R Z4006 u72 72),(R Z7474 u80 80),Z244⟩,⟨Z1194,(R Z4884 u72 72),Z1194,Z1194⟩,⟨Z1951,Z5549,Z1951,Z1951⟩,⟨(R u39 Z2807 39),Z6496,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z496,Z4211,Z7599,Z496⟩,⟨Z1356,(R Z5003 u12 12),Z1356,Z1356⟩,⟨Z2182,(R Z5724 u127 127),Z2182,Z2182⟩,⟨(R u124 Z3033 124),Z6694,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4548,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),Z5152,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6110 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3399,(R Z7074 u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),(R Z4763 u72 72),(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨(R u113 Z2549 113),(R Z6314 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3684,Z7323,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,(R Z7400 u80 80),(R u65 Z32 65)⟩,⟨Z1114,(R Z4808 u72 72),Z1114,Z1114⟩,⟨(R Z1812 u103 103),Z5452,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,(R Z4051 u12 12),Z7506,Z298⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z4920 u12 12) u127 127),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u39 Z1999 39),Z5603,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6548,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z539,Z4345,Z7673,Z539⟩,⟨Z1401,(R Z5045 u12 12),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z5782 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3169 64),(R Z6938 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z786,Z4649,Z786,Z786⟩,⟨(R u93 Z1534 93),Z5213,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z6170,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3527,Z7133,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7424 u80 80),(R u65 Z70 65)⟩,⟨Z1137,(R Z4833 u72 72),Z1137,Z1137⟩,⟨(R u44 Z1835 44),Z5476,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z355,(R Z4116 u12 12),Z7528,Z355⟩,⟨(R u93 Z1281 93),(R Z4957 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2046 56),(R Z5652 u127 127),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2946,Z6590,Z2946,Z2946⟩⟩,⟨⟨Z562,Z4431,Z7742,Z562⟩,⟨Z1442,Z5092,Z1442,Z1442⟩,⟨(R u45 Z2305 45),(R Z5862 u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 Z3274 64),Z6976,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z908,(R Z4706 u127 127),Z908,Z908⟩,⟨(R u93 Z1582 93),Z5242,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6218,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3577,Z7203,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7447 u80 80),(R u65 Z130 65)⟩,⟨Z1171,(R Z4857 u72 72),Z1171,Z1171⟩,⟨(R u109 Z1906 109),Z5516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6464,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),Z4163,Z7569,(R u65 Z441 65)⟩,⟨Z1333,(R Z4982 u12 12),Z1333,Z1333⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨Z2990,Z6662,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4516,Z7808,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5128,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z7039,Z3339,Z3339⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4746 u12 12) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5268,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6278,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,(R Z7293 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z262,(R Z4012 u72 72),(R Z7481 u80 80),Z262⟩,⟨Z1198,(R Z4892 u72 72),Z1198,Z1198⟩,⟨Z1963,Z5567,Z1963,Z1963⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6504,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z500,Z4219,Z7621,Z500⟩,⟨Z1369,(R Z5010 u12 12),Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R Z5737 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3080 124),(R Z6886 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z741,Z4553,Z741,Z741⟩,⟨(R u29 Z1501 29),Z5159,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6126,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3430,(R Z7080 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u20 (R u4 Z1006 4) 20),(R Z4770 u72 72),(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R Z6334 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3710,Z7338,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30853 ok30853)
